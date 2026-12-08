/*
Copyright (c) 2024 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Markus Himmel, Sofia Rodrigues
 */
#include "runtime/libuv.h"
#include <chrono>
#include <condition_variable>
#include <mutex>
#include <string>
#include <thread>
#include <vector>
#include "runtime/object.h"

#ifndef LEAN_EMSCRIPTEN
#include <uv.h>
#endif

namespace lean {

#ifndef LEAN_EMSCRIPTEN

extern "C" void initialize_libuv() {
    initialize_libuv_timer();
    initialize_libuv_tcp_socket();
    initialize_libuv_udp_socket();
    initialize_libuv_signal();
    initialize_libuv_process();
    global_ev.start();
}

extern "C" LEAN_EXPORT char ** lean_setup_args(int argc, char ** argv) {
    return uv_setup_args(argc, argv);
}

// Takes what a handle's pending operations hold, stopping them as their `stop` or `cancel` would.
// Handle constructors set `data` under the loop lock, since this reads it as the owning object.
static void take_pending(uv_handle_t * handle, void * arg) {
    // A closing handle was closed by `close` or a finalizer, which released what it held.
    if (uv_is_closing(handle) || global_ev.is_own_handle(handle)) return;

    // Its pending operations could not be stopped.
    if (handle->data == nullptr) {
        lean_internal_panic((std::string("libuv finalization found a ") + uv_handle_type_name(handle->type) + " handle without its object").c_str());
    }

    uv_finalize_batch & batch = *static_cast<uv_finalize_batch *>(arg);
    lean_object * obj = static_cast<lean_object *>(handle->data);

    switch (handle->type) {
    case UV_TIMER: timer_take_pending(obj, batch); break;
    case UV_SIGNAL: signal_take_pending(obj, batch); break;
    case UV_TCP: tcp_take_pending(obj, batch); break;
    case UV_UDP: udp_take_pending(obj, batch); break;

    // A woken `Child.wait` runs its caller at once, which must not close a socket during the flush.
    case UV_PROCESS: if (!batch.m_keep_flushable) process_set_cancelled(handle, true); break;

    default: lean_internal_panic((std::string("libuv finalization does not handle ") + uv_handle_type_name(handle->type) + " handles").c_str());
    }
}

// Promises left pending once libuv has stopped for the end of the process: dropping one would run its
// `(sync := true)` continuations, such as `result!`, inline. Kept reachable, so that leak checkers do
// not report what they hold.
static void keep_until_exit(uv_finalize_batch & batch) {
    static std::mutex & mutex = *new std::mutex;
    static std::vector<uv_finalize_batch> & kept = *new std::vector<uv_finalize_batch>;
    std::lock_guard<std::mutex> lock(mutex);
    kept.push_back(std::move(batch));
}

// Keeps queued thread-pool requests (DNS, random) from starting: on POSIX, libuv's exit destructor may
// run queued ones before joining its workers. Called under the loop lock. With `keep`, the promise of each
// request this cancels is moved there, so that its callback wakes nobody.
static void cancel_queued_work(std::vector<owned_ref> * keep = nullptr) {
    for (uv_tracked_req * req = g_uv_requests; req != nullptr; req = req->m_next) {
        uv_req_type type = req->m_uv->type;
        if (type == UV_GETADDRINFO || type == UV_GETNAMEINFO || type == UV_RANDOM) {
            // Fails for a request that a worker is running, which completes as usual.
            if (uv_cancel(req->m_uv) == 0 && keep != nullptr && req->promise.get() != nullptr) {
                keep->push_back(std::move(req->promise));
            }
        }
    }
}

// What `main` returning and the `IO.Process.exit` calls of other threads share, so that none of them
// cuts short the time another gave to pending writes.
struct uv_stop_state {
    std::mutex m_mutex;
    // Pending writes and shutdowns have until then: the latest end that any of them asked for.
    event_loop::deadline m_flush_until = event_loop::deadline::min();
    // Notified when `m_flush_until` moves later.
    std::condition_variable m_extended;
    // `IO.Process.exit` was called, so the process ends without a finalization. Set together with the
    // extension of `m_flush_until` for its grace period.
    bool m_exit_started = false;
};
static uv_stop_state & g_uv_stop = *new uv_stop_state;

// Gives pending writes and shutdowns until `until`, unless they have longer already. Returns the end.
// Called with `g_uv_stop.m_mutex` held.
static event_loop::deadline extend_flush_locked(event_loop::deadline until) {
    if (until > g_uv_stop.m_flush_until) {
        g_uv_stop.m_flush_until = until;
        g_uv_stop.m_extended.notify_all();
    }
    return g_uv_stop.m_flush_until;
}

static event_loop::deadline extend_flush(event_loop::deadline until) {
    std::lock_guard<std::mutex> lock(g_uv_stop.m_mutex);
    return extend_flush_locked(until);
}

// Whether a write, UDP send or TCP shutdown is still pending. A request without its promise was
// cancelled by an earlier finalization. Called under the loop lock.
static bool flush_pending() {
    for (uv_tracked_req * req = g_uv_requests; req != nullptr; req = req->m_next) {
        uv_req_type type = req->m_uv->type;
        if ((type == UV_WRITE || type == UV_UDP_SEND) && req->promise.get() != nullptr) return true;
    }
    bool shutdown = false;
    uv_walk(global_ev.m_loop, [](uv_handle_t * handle, void * arg) {
        *static_cast<bool*>(arg) |= handle->type == UV_TCP && !uv_is_closing(handle)
            && lean_to_uv_tcp_socket((lean_object*)handle->data)->m_promise_shutdown.get() != nullptr;
    }, &shutdown);
    return shutdown;
}

// Serializes the finalizations and restarts of libuv, which share the loop thread and the flush timer.
static std::mutex & g_uv_lifecycle_mutex = *new std::mutex;

// After `stop` joined the loop thread: runs the loop on this thread until no write or shutdown is
// pending, or the latest end that a finalization or an `IO.Process.exit` gave them has passed. Returns
// the end it read last.
static event_loop::deadline flush_writes() {
    while (true) {
        auto until = extend_flush(event_loop::deadline::min());
        auto remaining = until - std::chrono::steady_clock::now();
        if (remaining <= std::chrono::milliseconds(0)) return until;
        global_ev.flush(std::chrono::duration_cast<std::chrono::milliseconds>(remaining).count() + 1, flush_pending);
        event_loop_guard guard;
        if (guard.exiting() || !flush_pending()) return until;
    }
}

// Takes what one pass of `lean_uv_stop` cancels from handles and linked requests, and closes the
// sockets in `m_close`. Returns false if `lean_finalize_for_exit` has stopped libuv for good. Takes
// nothing once an `IO.Process.exit` has started: what is pending carries on until it ends the process.
// That exit sets the flag before it takes the loop lock, so seeing it unset under the lock orders this
// pass first. This thread, which joined the loop thread, then runs the loop for the writes that the
// exits give time to, each time one gives more, until one ends the process.
static bool finalize_pass(uv_finalize_batch & batch) {
    bool exit;
    {
        event_loop_guard guard;
        {
            std::lock_guard<std::mutex> lock(g_uv_stop.m_mutex);
            exit = g_uv_stop.m_exit_started;
        }
        if (!exit && !guard.exiting()) {
            uv_walk(global_ev.m_loop, take_pending, &batch);

            if (batch.m_keep_flushable) {
                cancel_queued_work();
            }
            for (uv_tracked_req * req = g_uv_requests; req != nullptr; req = req->m_next) {
                uv_req_type type = req->m_uv->type;
                if (batch.m_keep_flushable) {
                    if (type == UV_WRITE || type == UV_UDP_SEND) continue;
                } else if (type == UV_WRITE) {
                    batch.m_close.push_back((uv_handle_t*)((uv_write_t*)req->m_uv)->handle);
                } else if (type == UV_CONNECT) {
                    batch.m_close.push_back((uv_handle_t*)((uv_connect_t*)req->m_uv)->handle);
                }
                if (req->promise.get() != nullptr) batch.m_promises.push_back(std::move(req->promise));
            }
            for (uv_handle_t * socket : batch.m_close) {
                if (!uv_is_closing(socket)) tcp_close_cancelled((lean_object*)socket->data);
            }
            return true;
        }
    }
    keep_until_exit(batch);
    if (!exit) return false;
    while (true) {
        auto seen = flush_writes();
        std::unique_lock<std::mutex> lock(g_uv_stop.m_mutex);
        g_uv_stop.m_extended.wait(lock, [&] { return g_uv_stop.m_flush_until > seen; });
    }
}

extern "C" LEAN_EXPORT void lean_uv_stop() {
    // A finalization's flush runs callbacks on this thread as the loop thread does, and holds the
    // lifecycle lock. Neither can join the loop thread.
    if (global_ev.on_loop_thread()) {
        global_ev.mark_stopped();
        return;
    }
    std::unique_lock<std::mutex> lifecycle(g_uv_lifecycle_mutex);
    bool exit;
    {
        // Writes and shutdowns get to finish, but a peer that does not read must not hold up the exit.
        // Given before libuv stops, under the lock that an `IO.Process.exit` takes to set its flag, so
        // that an exit that starts later keeps this time, and may give them longer.
        std::lock_guard<std::mutex> lock(g_uv_stop.m_mutex);
        exit = g_uv_stop.m_exit_started;
        if (!exit) {
            extend_flush_locked(std::chrono::steady_clock::now() + std::chrono::milliseconds(g_exit_grace_period_ms));
        }
    }
    // The loop thread still runs what that exit waits for. Waits for it to end the process: cancelling
    // here would cut short the grace period it gave, and returning from `main` would end the process with
    // `main`'s exit code instead.
    while (exit) std::this_thread::sleep_for(std::chrono::hours(1));

    if (!global_ev.stop()) return;

    // What the passes take is settled only after the flush, since a continuation that closes a socket
    // during it would cut short the writes being flushed. Writes and shutdowns that finish during the
    // flush settle their own promises then.
    uv_finalize_batch batch;

    // Waits (timers, signals, reads, accepts) and work that sends nothing (connects, DNS, random) are
    // cancelled first; child waits only after the flush.
    batch.m_keep_flushable = true;
    if (!finalize_pass(batch)) return;

    // One iteration that does not block: libuv then drops the signals it caught for the handles that
    // were just stopped, which it would otherwise report once a restart starts them again.
    global_ev.flush(0, [] { return true; });

    flush_writes();

    // Then everything still in flight is cancelled, and the TCP sockets it uses are closed, so that a
    // restarted loop does not send what the program was told was cancelled. libuv completes their
    // requests with `UV_ECANCELED` when the loop next runs, at the latest in `lean_uv_free_closed`.
    // A UDP send still queued is only settled: libuv cannot cancel it without closing the socket,
    // so its datagram may still go out.
    batch.m_keep_flushable = false;
    if (!finalize_pass(batch)) return;

    lifecycle.unlock();
    for (owned_ref & promise : batch.m_promises) {
        lean_promise_resolve(mk_except_err(lean_decode_uv_error(UV_ECANCELED, nullptr)), promise.get());
    }
}

// Windows resets a socket that is still open when the process ends, discarding what completed writes
// left in its send buffer, while `closesocket` keeps sending it after the process ends. Sockets closed
// earlier stay as they are: their writes were cancelled. Called with the loop lock held for good.
static void close_sockets_for_exit() {
#ifdef LEAN_WINDOWS
    if (global_ev.m_loop == nullptr) return;
    uv_walk(global_ev.m_loop, [](uv_handle_t * handle, void *) {
        uv_os_fd_t fd;
        if (handle->type == UV_TCP && !uv_is_closing(handle) && uv_fileno(handle, &fd) == 0) {
            closesocket((SOCKET)fd);
        }
    }, nullptr);
#endif
}

// Settles nothing: the loop thread keeps running every callback as before, while this thread waits for
// pending writes and shutdowns. A `(sync := true)` continuation that blocks keeps the loop's lock, so
// each wait for it gives up one second after the end of the flush.
extern "C" LEAN_EXPORT bool lean_uv_stop_for_exit(uint32_t grace_period_ms) {
    // An exit-on-panic panic may come before `start`, when the loop's mutex is not initialized yet.
    if (global_ev.m_loop == nullptr) return true;
    // This thread may already be inside `exit()`, as a panic in an `atexit` handler is, so it must not
    // run it again.
    if (global_ev.exiting_on_this_thread()) return false;
    auto flush_until = std::chrono::steady_clock::now() + std::chrono::milliseconds(grace_period_ms);
    // The loop thread cannot wait for its own callbacks. Otherwise this also waits out a flush that
    // `main` returning or another `IO.Process.exit` started, even one longer than `grace_period_ms`.
    bool flush = !global_ev.on_loop_thread();
    {
        // Together, so that a finalization that sees this exit also runs the loop for its grace period.
        std::lock_guard<std::mutex> lock(g_uv_stop.m_mutex);
        g_uv_stop.m_exit_started = true;
        if (flush) extend_flush_locked(flush_until);
    }
    global_ev.mark_stopped();
    event_loop::deadline until;
    poll_backoff backoff;
    for (bool first = true; ; first = false) {
        if (flush) flush_until = extend_flush(flush_until);
        until = flush_until + std::chrono::seconds(1);
        {
            event_loop_guard guard(until);
            if (!guard.locked()) {
                // Also when another thread's `IO.Process.exit` holds the lock for good. Its `exit()`
                // usually ends the process before `until`; one still running then, such as one waiting
                // for a DNS lookup, is cut short with this thread's exit code.
                std::this_thread::sleep_until(until);
                return false;
            }
            if (first) {
                // No wait for a signal can start any more, so signals get their default action back:
                // the process stays interruptible while it waits for pending writes.
                uv_walk(global_ev.m_loop, [](uv_handle_t * handle, void *) {
                    if (handle->type == UV_SIGNAL && !uv_is_closing(handle)) {
                        uv_signal_stop((uv_signal_t*)handle);
                    }
                }, nullptr);
                uv_finalize_batch cancelled;
                cancel_queued_work(&cancelled.m_promises);
                keep_until_exit(cancelled);
            }
            if (!flush || !flush_pending()) break;
        }
        if (std::chrono::steady_clock::now() >= flush_until) break;
        backoff.wait(flush_until);
    }
    if (!global_ev.stop_for_exit(until)) {
        return false;
    }
    close_sockets_for_exit();
    return true;
}

extern "C" LEAN_EXPORT void lean_uv_close_for_exit() {
    // `lean_finalize_task_manager` has joined the loop thread, so the lock is free unless a thread
    // outside the task manager is blocked inside libuv.
    if (global_ev.stop_for_exit(event_loop::no_deadline)) {
        close_sockets_for_exit();
    }
}

// How long the last pass waits for close callbacks, and the cancelled requests' callbacks that run
// before them. On Unix that takes one loop iteration.
static constexpr uint64_t g_uv_free_timeout_ms = 500;

extern "C" LEAN_EXPORT void lean_uv_free_closed() {
    // No callback resolves a promise any more, since the stop took them all, so this is safe without
    // a task manager.
    if (global_ev.on_loop_thread()) {
        return;
    }
    std::lock_guard<std::mutex> lifecycle(g_uv_lifecycle_mutex);
    // Until no closed handle waits for its close callback.
    global_ev.flush(g_uv_free_timeout_ms, [] {
        bool closing = false;
        uv_walk(global_ev.m_loop, [](uv_handle_t * handle, void * arg) {
            *static_cast<bool*>(arg) |= uv_is_closing(handle) != 0;
        }, &closing);
        return closing;
    });
}

extern "C" LEAN_EXPORT void lean_uv_run_stopped_loop() {
    if (global_ev.on_loop_thread()) {
        return;
    }
    // Whoever holds the lock runs the loop itself, or is about to start the loop thread.
    std::unique_lock<std::mutex> lifecycle(g_uv_lifecycle_mutex, std::try_to_lock);
    if (lifecycle.owns_lock()) {
        global_ev.flush(0, [] { return true; });
    }
}

/* IO.Error.canceledCode : Unit → UInt32 */
extern "C" LEAN_EXPORT uint32_t lean_uv_canceled_code(lean_obj_arg) {
    return static_cast<uint32_t>(-UV_ECANCELED);
}

// Under the lock that `IO.Process.exit` sets its flag with, so that an exit that starts later marks
// libuv stopped again only afterwards, and its cleanup under the loop lock also covers any operation
// that started meanwhile.
static void clear_stopped_unless_exit() {
    std::lock_guard<std::mutex> lock(g_uv_stop.m_mutex);
    if (!g_uv_stop.m_exit_started) global_ev.clear_stopped();
}

extern "C" LEAN_EXPORT void lean_uv_restart() {
    if (global_ev.on_loop_thread()) {
        // A finalization's flush holds the lifecycle lock and is finishing libuv. The loop thread only
        // undoes the mark of a `lean_uv_stop` on it.
        if (!global_ev.flushing()) clear_stopped_unless_exit();
        return;
    }
    std::lock_guard<std::mutex> lifecycle(g_uv_lifecycle_mutex);
    {
        // `IO.Process.exit` keeps libuv stopped until it ends the process.
        std::lock_guard<std::mutex> lock(g_uv_stop.m_mutex);
        if (g_uv_stop.m_exit_started) return;
        // The next finalization's flush starts from its own deadline.
        g_uv_stop.m_flush_until = event_loop::deadline::min();
    }
    if (global_ev.m_loop != nullptr) {
        event_loop_guard guard;
        if (guard.exiting()) return;
        // Children that the last finalization cancelled can be waited for again.
        uv_walk(global_ev.m_loop, [](uv_handle_t * handle, void *) {
            if (!uv_is_closing(handle) && handle->type == UV_PROCESS) {
                process_set_cancelled(handle, false);
            }
        }, nullptr);
    }
    global_ev.restart();
    clear_stopped_unless_exit();
}

/* Lean.libUVVersionFn : Unit → Nat */
extern "C" LEAN_EXPORT lean_obj_res lean_libuv_version(lean_obj_arg o) {
    return lean_unsigned_to_nat(uv_version());
}

#else

extern "C" void initialize_libuv() {}

extern "C" LEAN_EXPORT lean_obj_res lean_libuv_version(lean_obj_arg o) {
    return lean_box(0);
}

extern "C" LEAN_EXPORT char ** lean_setup_args(int argc, char ** argv) {
    return argv;
}

extern "C" LEAN_EXPORT void lean_uv_stop() {}
extern "C" LEAN_EXPORT bool lean_uv_stop_for_exit(uint32_t) { return true; }
extern "C" LEAN_EXPORT void lean_uv_free_closed() {}
extern "C" LEAN_EXPORT void lean_uv_close_for_exit() {}
extern "C" LEAN_EXPORT void lean_uv_run_stopped_loop() {}
extern "C" LEAN_EXPORT void lean_uv_restart() {}

// Without libuv nothing is canceled, so this matches no error code.
extern "C" LEAN_EXPORT uint32_t lean_uv_canceled_code(lean_obj_arg) {
    return UINT32_MAX;
}

#endif
}
