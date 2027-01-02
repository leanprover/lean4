/*
Copyright (c) 2024 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Julia Himmel, Sofia Rodrigues
 */
#include "runtime/libuv.h"
#include <algorithm>
#include <chrono>
#include <memory>
#include <mutex>
#include <optional>
#include <string>
#include <thread>
#include <vector>
#include "runtime/exception.h"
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
    case UV_PROCESS: process_set_cancelled(handle, batch); break;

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

// A thread that fails the promises a finalization took.
struct uv_settle_state {
    std::vector<uv_finalize_batch> m_batches;
    std::atomic<bool> m_done{false};
    std::unique_ptr<lthread> m_thread{};
    ~uv_settle_state() { if (m_thread) m_thread->join(); }
};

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
    // The last `lean_uv_stop` gave up on a thread that may still run continuations and the tasks
    // they resolve, so `exit()` must not run. Not guarded by `m_mutex`.
    std::atomic<bool> m_gave_up{false};
    // The threads settling what finalizations cancelled, also those that one gave up on.
    std::vector<std::unique_ptr<uv_settle_state>> m_settling;

    // Called with `m_mutex` held.
    void extend_flush(uint32_t grace_period_ms) {
        m_flush_until = std::max(m_flush_until, std::chrono::steady_clock::now() + std::chrono::milliseconds(grace_period_ms));
    }
};
// Created on first use: a host may initialize the task manager from a static constructor that runs
// before those of this file.
static uv_stop_state & uv_stop() {
    static uv_stop_state * state = new uv_stop_state;
    return *state;
}

static event_loop::deadline flush_until() {
    std::lock_guard<std::mutex> lock(uv_stop().m_mutex);
    return uv_stop().m_flush_until;
}

static bool exit_started() {
    std::lock_guard<std::mutex> lock(uv_stop().m_mutex);
    return uv_stop().m_exit_started;
}

static void keep_until_exit(uv_finalize_batch & batch) {
    std::lock_guard<std::mutex> lock(uv_stop().m_mutex);
    uv_stop().m_kept.push_back(std::move(batch));
}

// Whether no task has been queued or running for 100 ms, when called repeatedly: a continuation that
// waits for a task returns shortly after the task ends.
struct tasks_idle {
    std::optional<event_loop::deadline> m_since;
    bool operator()() {
        auto now = std::chrono::steady_clock::now();
        if (task_manager_has_work()) {
            m_since.reset();
            return false;
        }
        if (!m_since) m_since = now;
        return now - *m_since >= std::chrono::milliseconds(100);
    }
};

// Starts failing the promises that a finalization took. Their `(sync := true)` continuations run
// inline, so this runs on a thread with the stack of every thread that runs Lean code, which the
// thread that finalizes, often the initial one, may not have. Dropping the result joins that thread.
// Until `until`, waits while a task that does not wait for another task runs: it may still win a race
// against a cancelled operation, such as a timeout.
static std::unique_ptr<uv_settle_state> settle_cancelled(std::vector<uv_finalize_batch> && batches,
                                                         event_loop::deadline until = event_loop::deadline::min()) {
    std::unique_ptr<uv_settle_state> state(new uv_settle_state{std::move(batches)});
    bool pending = std::any_of(state->m_batches.begin(), state->m_batches.end(),
                               [](uv_finalize_batch & batch) { return !batch.m_promises.empty(); });
    auto settle = [s = state.get(), until = pending ? until : event_loop::deadline::min()] {
        poll_backoff backoff;
        while (std::chrono::steady_clock::now() < until && task_manager_has_work(false)) {
            backoff.wait(until);
        }
        for (uv_finalize_batch & batch : s->m_batches) {
            for (owned_ref & promise : batch.m_promises) {
                lean_promise_resolve(mk_except_err(lean_decode_uv_error(LEAN_UV_ESTOPPED, nullptr)), promise.get());
            }
        }
        s->m_done.store(true, std::memory_order_release);
    };
    try {
        if (pending) state->m_thread = std::make_unique<lthread>(settle);
    } catch (exception &) {}  // No thread could be created.
    if (!state->m_thread) settle();
    return state;
}

// Waits for every settling thread. Gives up as `finalize_pass` does: returns false one second past the
// flush deadline, once tasks are idle, and never returns once an `IO.Process.exit` has started.
static bool wait_settled() {
    auto & settling = uv_stop().m_settling;
    auto until = std::max(flush_until(), std::chrono::steady_clock::now()) + std::chrono::seconds(1);
    poll_backoff backoff;
    tasks_idle idle;
    while (!std::all_of(settling.begin(), settling.end(),
                        [](auto & state) { return state->m_done.load(std::memory_order_acquire); })) {
        if (std::chrono::steady_clock::now() < until) {
            backoff.wait(until);
        } else if (idle()) {
            // Leaves the end of the process to that `IO.Process.exit`.
            while (exit_started()) std::this_thread::sleep_for(std::chrono::hours(1));
            return false;
        } else {
            std::this_thread::sleep_for(std::chrono::milliseconds(1));
        }
    }
    settling.clear();
    return true;
}

// What a finalization that gave up took, unless an `IO.Process.exit` is ending the process.
static std::vector<uv_finalize_batch> take_kept() {
    std::vector<uv_finalize_batch> kept;
    std::lock_guard<std::mutex> lock(uv_stop().m_mutex);
    if (!uv_stop().m_exit_started) kept.swap(uv_stop().m_kept);
    return kept;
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
        tasks_idle idle;
        while (!guard->locked() && !exit_started() && !idle()) {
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
            // A write queued behind a connect closed above fails with it. A second loop, since such a
            // write may come before its connect in the list.
            for (uv_tracked_req * req = g_uv_requests; batch.m_keep_flushable && req != nullptr; req = req->m_next) {
                if (req->m_uv->type == UV_WRITE && req->promise.get() != nullptr
                    && lean_to_uv_tcp_socket((lean_object*)((uv_write_t*)req->m_uv)->handle->data)->m_cancelled) {
                    batch.m_promises.push_back(std::move(req->promise));
                }
            }
            return true;
        }
    }
    keep_until_exit(batch);
    uv_stop().m_gave_up = true;
    // Leaves the end of the process to the `IO.Process.exit` of another thread.
    while (exit_started()) std::this_thread::sleep_for(std::chrono::hours(1));
    return false;
}

extern "C" LEAN_EXPORT bool lean_uv_stop() {
    // Before the waits below, which give up only once tasks are idle: `IO.checkCanceled` stops them.
    task_manager_set_finishing(true);
    if (global_ev.m_loop == nullptr) return true;
    {
        // Under the lock that an `IO.Process.exit` sets its flag with, so that a later exit keeps this
        // time. An earlier one keeps its own, and the first pass waits for it to end the process.
        std::lock_guard<std::mutex> lock(uv_stop().m_mutex);
        if (!uv_stop().m_exit_started) uv_stop().extend_flush(g_exit_grace_period_ms);
    }

    // Settled only once the loop thread is joined: a continuation that closes a socket earlier would
    // cut short the writes being flushed.
    uv_finalize_batch batch;

    // First everything that sends nothing.
    batch.m_keep_flushable = true;
    if (!finalize_pass(batch)) return false;

    wait_for_writes();

    // Then everything still in flight, closing its TCP sockets so that a restarted loop does not send
    // what was reported cancelled. A queued UDP send is only settled: libuv cannot cancel it without
    // closing the socket.
    batch.m_keep_flushable = false;
    if (!finalize_pass(batch)) return false;

    global_ev.stop();
    // Also what a finalization that gave up took, if no restart settled it since.
    std::vector<uv_finalize_batch> batches = take_kept();
    batches.push_back(std::move(batch));
    uv_stop().m_settling.push_back(settle_cancelled(std::move(batches), flush_until()));
    bool settled = wait_settled();
    uv_stop().m_gave_up = !settled;
    return settled;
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
        std::lock_guard<std::mutex> lock(uv_stop().m_mutex);
        uv_stop().m_exit_started = true;
        if (flush) uv_stop().extend_flush(grace_period_ms);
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
    // Unless `lean_finalize_task_manager` gave up, it joined the loop thread, so the lock is free
    // unless a thread outside the task manager is inside libuv.
    if (!uv_stop().m_gave_up
        && global_ev.stop_for_exit(std::chrono::steady_clock::now() + std::chrono::seconds(1))) {
        return;
    }
    // Leaves the end of the process to the `IO.Process.exit` of another thread.
    while (exit_started()) std::this_thread::sleep_for(std::chrono::hours(1));
    exit_without_finalization(code);
}

// How long `lean_uv_free_closed` waits for close callbacks.
static constexpr auto g_uv_free_timeout = std::chrono::milliseconds(500);

/* For a child of `fork` whose parent had stopped the loop thread: the loop gets kernel state of
   its own, which it otherwise shares with the parent and its other children. */
extern "C" LEAN_EXPORT void lean_uv_after_fork() {
    if (global_ev.m_loop != nullptr) uv_loop_fork(global_ev.m_loop);
}

extern "C" LEAN_EXPORT void lean_uv_free_closed() {
    // The stop took every promise, so no callback needs the task manager.
    auto until = std::chrono::steady_clock::now() + g_uv_free_timeout;
    poll_backoff backoff;
    while (global_ev.run_stopped() && std::chrono::steady_clock::now() < until) {
        backoff.wait(until);
    }
}

extern "C" LEAN_EXPORT void lean_uv_restart() {
    task_manager_set_finishing(false);
    settle_cancelled(take_kept());
    if (global_ev.m_loop != nullptr) {
        event_loop_guard guard;
        // Children that the last finalization cancelled can be waited for again.
        uv_walk(global_ev.m_loop, [](uv_handle_t * handle, void *) {
            if (!uv_is_closing(handle) && handle->type == UV_PROCESS) {
                process_set_cancelled(handle, std::nullopt);
            }
        }, nullptr);
    }
    global_ev.restart();
    // Under the lock that `IO.Process.exit` sets its flag with: it marks libuv stopped only afterwards,
    // and keeps it stopped until it ends the process.
    std::lock_guard<std::mutex> lock(uv_stop().m_mutex);
    if (!uv_stop().m_exit_started) global_ev.clear_stopped();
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

extern "C" LEAN_EXPORT bool lean_uv_stop() { task_manager_set_finishing(true); return true; }
extern "C" LEAN_EXPORT bool lean_uv_stop_for_exit(uint32_t) { return true; }
extern "C" LEAN_EXPORT void lean_uv_free_closed() {}
extern "C" LEAN_EXPORT void lean_finalize_for_exit_with_code(int) {}
extern "C" LEAN_EXPORT void lean_uv_restart() { task_manager_set_finishing(false); }
extern "C" LEAN_EXPORT void lean_uv_after_fork() {}

#endif
}
