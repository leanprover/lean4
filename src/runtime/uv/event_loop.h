/*
Copyright (c) 2024 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Sofia Rodrigues
*/
#pragma once
#include <lean/lean.h>
#include "runtime/io.h"
#include "runtime/object.h"
#include "runtime/thread.h"

#ifndef LEAN_EMSCRIPTEN
#include <uv.h>
#include <atomic>
#include <chrono>
#endif

namespace lean {

#ifndef LEAN_EMSCRIPTEN

class event_loop_guard;

// The libuv loop, shared by all threads. libuv is not thread-safe, so the loop thread and every other
// thread take turns holding `m_mutex`, and every libuv call and handle field is accessed under it:
//
// - The loop thread holds it while it runs `uv_run`, so callbacks run with it held.
//
// - A thread that finds it taken counts itself in `m_arrivals` and then sends on `m_async`, which makes
//   `uv_run` return. Counting first means the loop thread sees the waiter when it takes the mutex again,
//   and waits on `m_cond` instead of starting another iteration.
//
// - The loop thread lets only the waiters that had arrived when it took the mutex go first: it waits
//   until `m_departures` reaches that count. Threads that keep calling into libuv therefore cannot keep
//   it from running.
//
// - `unlock` signals `m_cond` every time; the loop thread checks its count again. A waiter that gives up
//   at a deadline counts itself departed without the mutex, so its signal may be missed: the loop thread
//   waits with a timeout for that case.
//
// - The mutex is recursive, since callbacks call back into the bindings. The loop thread waits on
//   `m_cond` only between iterations, at depth 1, where waiting fully releases the mutex.
//
class event_loop {
public:
    using deadline = std::chrono::steady_clock::time_point;
    // Waits for the lock without bound.
    static constexpr deadline no_deadline = deadline::max();

    uv_loop_t * m_loop = nullptr;

    // Initializes the loop and starts the loop thread.
    void start();

    // Whether the loop has work other than `m_async`.
    bool alive(event_loop_guard const &);

    // Whether the caller is the loop thread, which runs every callback and the continuations that
    // these run inline. No callback runs while that thread is blocked.
    bool on_loop_thread() const;

    bool exiting() const { return m_exiting.load(std::memory_order_acquire); }

    // Whether this thread ran `stop_for_exit`, and so holds the lock for good.
    bool exiting_on_this_thread() const;

    // Whether this thread runs the loop in `flush`, which `on_loop_thread` also reports.
    bool flushing() const;

    // Marks libuv stopped, so that new operations fail.
    void mark_stopped() { m_stopped.store(true, std::memory_order_release); }
    void clear_stopped() { m_stopped.store(false, std::memory_order_release); }

    // Marks libuv stopped and joins the loop thread, so that no callback runs afterwards. Returns false
    // without a loop, or on the loop thread, which cannot join itself.
    bool stop();
    // Starts the loop thread again after `stop`. libuv stays marked stopped until `clear_stopped`.
    void restart();

    // If `stop` joined the loop thread, runs the loop on this thread as the loop thread would, until
    // `pending` returns false or `timeout_ms` passes. Callbacks run, but new operations still fail.
    void flush(uint64_t timeout_ms, bool (*pending)());

    // The deadline of `flush`.
    uv_timer_t       m_flush_timer;

    // Whether `handle` is one of the loop's own handles, which are not Lean objects and are never closed.
    bool is_own_handle(uv_handle_t const * handle) const {
        return handle == (uv_handle_t const *)&m_async || handle == (uv_handle_t const *)&m_flush_timer;
    }

    // Stops libuv for `IO.Process.exit`, whose `exit()` runs libuv's destructor while other threads
    // keep running. Takes the lock and never releases it, so that no thread is inside libuv by then,
    // and the loop thread runs no more callbacks. Returns false if the lock is not free by `until`.
    bool stop_for_exit(deadline until);

private:
    uv_mutex_t       m_mutex;
    uv_cond_t        m_cond;
    uv_async_t       m_async;   // Interrupts `uv_run` for a waiting thread.
    // Threads that found `m_mutex` taken, and those of them that have taken it since or gave up.
    std::atomic<uint64_t> m_arrivals{0};
    std::atomic<uint64_t> m_departures{0};
    std::atomic<bool> m_stopped{false};
    std::atomic<bool> m_exiting{false};
    lthread *        m_thread = nullptr;
    bool             m_thread_stop = false; // Asks the loop thread to return. Guarded by `m_mutex`.

    void lock();
    bool lock_until(deadline until);
    void unlock();
    // Called by the thread that runs the loop, with `m_mutex` held at depth 1: lets the threads waiting
    // for it go first.
    void let_waiters_go();
    void run();

    friend class event_loop_guard;
};

extern event_loop global_ev;

// Paces a thread that polls for another thread, which usually finishes within microseconds. It yields
// before it sleeps, since even the shortest sleep can last a scheduler tick, about 15 ms on Windows.
class poll_backoff {
    event_loop::deadline      m_start = std::chrono::steady_clock::now();
    std::chrono::microseconds m_pause{50};
public:
    // Waits before the next poll, but not past `until`.
    void wait(event_loop::deadline until);
};

// Holds the `global_ev` lock for its scope. Must be a named local: a temporary would unlock
// immediately. libuv callbacks already run under the lock and do not take it, but a finalizer or an FFI
// call from a continuation they run inline does; the lock is recursive, so this nests.
class event_loop_guard {
    bool m_locked;
public:
    [[nodiscard]] event_loop_guard() : m_locked(!global_ev.exiting()) {
        if (m_locked) global_ev.lock();
    }
    // Gives up on the lock at `until`. Check `locked` first: `stopped` and `exiting` assume the lock.
    [[nodiscard]] explicit event_loop_guard(event_loop::deadline until)
        : m_locked(!global_ev.exiting() && global_ev.lock_until(until)) {}
    ~event_loop_guard() { if (m_locked) global_ev.unlock(); }
    event_loop_guard(event_loop_guard const &) = delete;
    event_loop_guard & operator=(event_loop_guard const &) = delete;

    // Whether libuv has stopped: new operations fail with `UV_ECANCELED`, but cancellations, closes and
    // finalizers still clean up. Checked under the lock, since libuv may stop while waiting for it.
    bool stopped() const { return !m_locked || global_ev.m_stopped.load(std::memory_order_acquire); }
    // Whether `stop_for_exit` ran, so that the guard holds no lock: callers then do nothing.
    bool exiting() const { return !m_locked; }
    bool locked() const { return m_locked; }
};

#endif

// =======================================
// Global event loop manipulation functions
extern "C" LEAN_EXPORT lean_obj_res lean_uv_event_loop_configure(b_obj_arg options);
extern "C" LEAN_EXPORT uint8_t lean_uv_event_loop_alive();
// Returns false if `exit()` must not run: a thread kept libuv busy past a deadline, so that libuv's
// destructor must not run, another thread is ending the process already, or this thread stopped libuv
// for good, inside `exit()` or after `lean_finalize_for_exit`.
extern "C" LEAN_EXPORT bool lean_uv_stop_for_exit(uint32_t grace_period_ms);
extern "C" LEAN_EXPORT void lean_uv_stop();
// After the task manager is finalized: frees the handles that finalizers closed after the stop.
extern "C" LEAN_EXPORT void lean_uv_free_closed();
// When `main` returns: prepares the TCP sockets still open for the end of the process, as
// `lean_uv_stop_for_exit` does.
extern "C" LEAN_EXPORT void lean_uv_close_for_exit();
// After the stop no thread runs the loop, so libuv reaps no child that exits. Runs one iteration that
// does not block, on this thread; does nothing while the loop thread runs.
extern "C" LEAN_EXPORT void lean_uv_run_stopped_loop();
extern "C" LEAN_EXPORT void lean_uv_restart();

}
