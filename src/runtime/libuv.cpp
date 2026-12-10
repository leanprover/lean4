/*
Copyright (c) 2024 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Markus Himmel, Sofia Rodrigues
 */
#include "runtime/libuv.h"
#include <algorithm>
#include <chrono>
#include <mutex>
#include <optional>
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

// Takes what a handle's pending operations hold. Reads `data` as the owning object.
static void take_pending(uv_handle_t * handle, void * arg) {
    // A closing handle already released what it held, and the loop's own handle has no object.
    if (uv_is_closing(handle) || handle->data == nullptr) return;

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

// Keeps queued thread-pool requests (DNS, random) from starting, which libuv's exit destructor may
// otherwise run. Called under the loop lock. `keep` receives the promises of the cancelled requests.
static void cancel_queued_work(std::vector<owned_ref> & keep) {
    for (uv_tracked_req * req = g_uv_requests; req != nullptr; req = req->m_next) {
        uv_req_type type = req->m_uv->type;
        if (type == UV_GETADDRINFO || type == UV_GETNAMEINFO || type == UV_RANDOM) {
            // Fails for a request that a worker is running, which completes as usual.
            if (uv_cancel(req->m_uv) == 0 && req->promise.get() != nullptr) {
                keep.push_back(std::move(req->promise));
            }
        }
    }
}

// Shared by `main` returning and every `IO.Process.exit`, so that none cuts short another's grace period.
struct uv_stop_state {
    std::mutex m_mutex;
    // Pending writes and shutdowns have until then.
    event_loop::deadline m_flush_until = event_loop::deadline::min();
    // `IO.Process.exit` was called, so the process ends without a finalization.
    bool m_exit_started = false;
    // Promises that `IO.Process.exit` or a finalization that gave up left pending: dropping one would
    // run its `(sync := true)` continuations inline. Kept reachable for leak checkers.
    std::vector<uv_finalize_batch> m_kept;
    // The last `lean_uv_stop` gave up on the loop thread, which may still run callbacks and the tasks
    // they resolve, so `exit()` must not run. Not guarded by `m_mutex`.
    std::atomic<bool> m_loop_thread_kept{false};

    // Called with `m_mutex` held.
    void extend_flush(uint32_t grace_period_ms) {
        m_flush_until = std::max(m_flush_until, std::chrono::steady_clock::now() + std::chrono::milliseconds(grace_period_ms));
    }
};
static uv_stop_state & g_uv_stop = *new uv_stop_state;

static event_loop::deadline flush_until() {
    std::lock_guard<std::mutex> lock(g_uv_stop.m_mutex);
    return g_uv_stop.m_flush_until;
}

static bool exit_started() {
    std::lock_guard<std::mutex> lock(g_uv_stop.m_mutex);
    return g_uv_stop.m_exit_started;
}

static void keep_until_exit(uv_finalize_batch & batch) {
    std::lock_guard<std::mutex> lock(g_uv_stop.m_mutex);
    g_uv_stop.m_kept.push_back(std::move(batch));
}

// Settles what a finalization that gave up took, unless an `IO.Process.exit` is ending the process.
static void settle_kept() {
    std::vector<uv_finalize_batch> kept;
    {
        std::lock_guard<std::mutex> lock(g_uv_stop.m_mutex);
        if (!g_uv_stop.m_exit_started) kept.swap(g_uv_stop.m_kept);
    }
    for (uv_finalize_batch & batch : kept) {
        for (owned_ref & promise : batch.m_promises) {
            lean_promise_resolve(mk_except_err(lean_decode_uv_error(LEAN_UV_ESTOPPED, nullptr)), promise.get());
        }
    }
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

// Waits until no write or shutdown is pending, or their deadline has passed. Gives up on the loop
// lock one second after it: a blocked `(sync := true)` continuation keeps the lock.
static void wait_for_writes() {
    poll_backoff backoff;
    while (true) {
        auto until = flush_until();
        {
            event_loop_guard guard(until + std::chrono::seconds(1));
            if (!guard.locked() || !flush_pending()) return;
        }
        if (std::chrono::steady_clock::now() >= until) return;
        backoff.wait(until);
    }
}

// One pass of `lean_uv_stop`: takes what it cancels, under the loop lock. Returns false if a blocked
// continuation keeps that lock one second past the flush deadline, but only once no task is queued or
// running. Once an `IO.Process.exit` has started, which sets its flag before it takes the loop lock, it
// takes nothing and never returns.
static bool finalize_pass(uv_finalize_batch & batch) {
    {
        std::optional<event_loop_guard> guard(std::in_place, flush_until() + std::chrono::seconds(1));
        while (!guard->locked() && !exit_started() && task_manager_has_work()) {
            guard.emplace(std::chrono::steady_clock::now() + std::chrono::milliseconds(100));
        }
        if (guard->locked() && !exit_started()) {
            // Under the loop lock, so that no operation fails as cancelled before the pending ones are taken.
            global_ev.mark_stopped();
            uv_walk(global_ev.m_loop, take_pending, &batch);

            if (batch.m_keep_flushable) {
                cancel_queued_work(batch.m_promises);
            }
            for (uv_tracked_req * req = g_uv_requests; req != nullptr; req = req->m_next) {
                uv_req_type type = req->m_uv->type;
                if (batch.m_keep_flushable && (type == UV_WRITE || type == UV_UDP_SEND)) continue;
                if (type == UV_CONNECT) {
                    // Also fails the writes queued behind it, which would otherwise be waited for.
                    tcp_close_cancelled((lean_object*)((uv_connect_t*)req->m_uv)->handle->data, batch);
                } else if (type == UV_WRITE) {
                    tcp_close_cancelled((lean_object*)((uv_write_t*)req->m_uv)->handle->data, batch);
                }
                if (req->promise.get() != nullptr) batch.m_promises.push_back(std::move(req->promise));
            }
            return true;
        }
    }
    keep_until_exit(batch);
    g_uv_stop.m_loop_thread_kept = true;
    // Leaves the end of the process to the `IO.Process.exit` of another thread.
    while (exit_started()) std::this_thread::sleep_for(std::chrono::hours(1));
    return false;
}

extern "C" LEAN_EXPORT bool lean_uv_stop() {
    if (global_ev.m_loop == nullptr) return true;
    {
        // Under the lock that an `IO.Process.exit` sets its flag with, so that a later exit keeps this
        // time. An earlier one keeps its own, and the first pass waits for it to end the process.
        std::lock_guard<std::mutex> lock(g_uv_stop.m_mutex);
        if (!g_uv_stop.m_exit_started) g_uv_stop.extend_flush(g_exit_grace_period_ms);
    }

    // Settled only once the loop thread is joined: a continuation that closes a socket earlier would
    // cut short the writes being flushed.
    uv_finalize_batch batch;

    // First everything that sends nothing, except child waits.
    batch.m_keep_flushable = true;
    if (!finalize_pass(batch)) return false;

    wait_for_writes();

    // Then everything still in flight, closing its TCP sockets so that a restarted loop does not send
    // what was reported cancelled. A queued UDP send is only settled: libuv cannot cancel it without
    // closing the socket.
    batch.m_keep_flushable = false;
    if (!finalize_pass(batch)) return false;

    global_ev.stop();
    g_uv_stop.m_loop_thread_kept = false;
    for (owned_ref & promise : batch.m_promises) {
        lean_promise_resolve(mk_except_err(lean_decode_uv_error(LEAN_UV_ESTOPPED, nullptr)), promise.get());
    }
    return true;
}

// Settles nothing: the loop thread keeps running callbacks while this thread waits for pending writes.
extern "C" LEAN_EXPORT bool lean_uv_stop_for_exit(uint32_t grace_period_ms) {
    // A panic may come before `start`, when the loop's mutex is not initialized yet.
    if (global_ev.m_loop == nullptr) return true;
    // A panic in an `atexit` handler is already inside `exit()`, which must not run again.
    if (global_ev.exiting_on_this_thread()) return false;
    // The loop thread cannot wait for its own callbacks.
    bool flush = !global_ev.on_loop_thread();
    {
        // Together, so that a finalization that sees this exit also leaves the writes their time.
        std::lock_guard<std::mutex> lock(g_uv_stop.m_mutex);
        g_uv_stop.m_exit_started = true;
        if (flush) g_uv_stop.extend_flush(grace_period_ms);
    }
    global_ev.mark_stopped();
    {
        event_loop_guard guard(flush_until() + std::chrono::seconds(1));
        if (guard.locked()) {
            // Signals get their default action back, so that the process stays interruptible.
            uv_walk(global_ev.m_loop, [](uv_handle_t * handle, void *) {
                if (handle->type == UV_SIGNAL && !uv_is_closing(handle)) {
                    uv_signal_stop((uv_signal_t*)handle);
                }
            }, nullptr);
            uv_finalize_batch cancelled;
            cancel_queued_work(cancelled.m_promises);
            keep_until_exit(cancelled);
        }
    }
    if (flush) wait_for_writes();
    // Also fails while another thread's `IO.Process.exit` holds the lock for good.
    return global_ev.stop_for_exit(flush_until() + std::chrono::seconds(1));
}

extern "C" LEAN_EXPORT void lean_finalize_for_exit_with_code(int code) {
    if (global_ev.m_loop == nullptr) return;
    // Unless `lean_finalize_task_manager` gave up on the loop thread, it joined it, so the lock is free
    // unless a thread outside the task manager is inside libuv.
    if (!g_uv_stop.m_loop_thread_kept
        && global_ev.stop_for_exit(std::chrono::steady_clock::now() + std::chrono::seconds(1))) {
        return;
    }
    // Leaves the end of the process to the `IO.Process.exit` of another thread.
    while (exit_started()) std::this_thread::sleep_for(std::chrono::hours(1));
    exit_without_finalization(code);
}

// How long `lean_uv_free_closed` waits for close callbacks.
static constexpr auto g_uv_free_timeout = std::chrono::milliseconds(500);

extern "C" LEAN_EXPORT void lean_uv_free_closed() {
    // The stop took every promise, so no callback needs the task manager.
    auto until = std::chrono::steady_clock::now() + g_uv_free_timeout;
    poll_backoff backoff;
    while (global_ev.run_stopped() && std::chrono::steady_clock::now() < until) {
        backoff.wait(until);
    }
}

extern "C" LEAN_EXPORT void lean_uv_restart() {
    settle_kept();
    if (global_ev.m_loop != nullptr) {
        event_loop_guard guard;
        // Children that the last finalization cancelled can be waited for again.
        uv_walk(global_ev.m_loop, [](uv_handle_t * handle, void *) {
            if (!uv_is_closing(handle) && handle->type == UV_PROCESS) {
                process_set_cancelled(handle, false);
            }
        }, nullptr);
    }
    global_ev.restart();
    // Under the lock that `IO.Process.exit` sets its flag with: it marks libuv stopped only afterwards,
    // and keeps it stopped until it ends the process.
    std::lock_guard<std::mutex> lock(g_uv_stop.m_mutex);
    if (!g_uv_stop.m_exit_started) global_ev.clear_stopped();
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

extern "C" LEAN_EXPORT bool lean_uv_stop() { return true; }
extern "C" LEAN_EXPORT bool lean_uv_stop_for_exit(uint32_t) { return true; }
extern "C" LEAN_EXPORT void lean_uv_free_closed() {}
extern "C" LEAN_EXPORT void lean_finalize_for_exit_with_code(int) {}
extern "C" LEAN_EXPORT void lean_uv_restart() {}

#endif
}
