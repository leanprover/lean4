/*
Copyright (c) 2024 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Sofia Rodrigues, Henrik Böving
*/
#include "runtime/uv/event_loop.h"
#include "runtime/thread.h"
#include <algorithm>
#include <atomic>
#include <system_error>
#include <thread>

namespace lean {
#ifndef LEAN_EMSCRIPTEN
event_loop global_ev;

LEAN_THREAD_VALUE(bool, g_on_loop_thread, false);
LEAN_THREAD_VALUE(bool, g_holds_exit_lock, false);

// How often the loop thread rechecks its waiters, in case it missed the signal of one that gave up.
static constexpr uint64_t g_waiter_recheck_ns = 10 * 1000 * 1000;

void poll_backoff::wait(event_loop::deadline until) {
    auto now = std::chrono::steady_clock::now();
    if (now >= until) return;
    if (now - m_start < std::chrono::microseconds(200)) {
        std::this_thread::yield();
        return;
    }
    std::this_thread::sleep_until(std::min(until, now + m_pause));
    m_pause = std::min(m_pause * 2, std::chrono::microseconds(1000));
}

// Utility function for error checking. This function is only used inside the
// initializition of the event loop.
static void check_uv(int result, const char * msg) {
    if (result != 0) {
        std::string err_message = std::string(msg) + ": " + uv_strerror(result);
        lean_internal_panic(err_message.c_str());
    }
}

void event_loop::start() {
    // Not `uv_default_loop()`: finalization takes every handle on the loop to be a Lean object.
    m_loop = new uv_loop_t;
    check_uv(uv_loop_init(m_loop), "Failed to initialize the event loop");
    check_uv(uv_mutex_init_recursive(&m_mutex), "Failed to initialize mutex");
    check_uv(uv_cond_init(&m_cond), "Failed to initialize condition variable");
    check_uv(uv_async_init(m_loop, &m_async, nullptr), "Failed to initialize async");

    m_thread = new lthread([this]() { run(); });
}

bool event_loop::lock_until(deadline until) {
    if (uv_mutex_trylock(&m_mutex) == 0) {
        return true;
    }
    m_arrivals++;
    int result = uv_async_send(&m_async);
    (void)result;
    lean_assert(result == 0);
    bool locked = true;
    if (until == no_deadline) {
        uv_mutex_lock(&m_mutex);
    } else {
        // libuv has no timed lock, so this polls.
        poll_backoff backoff;
        while (locked && uv_mutex_trylock(&m_mutex) != 0) {
            locked = std::chrono::steady_clock::now() < until;
            backoff.wait(until);
        }
    }
    m_departures++;
    if (!locked) {
        uv_cond_signal(&m_cond);
    }
    return locked;
}

void event_loop::unlock() {
    uv_cond_signal(&m_cond);
    uv_mutex_unlock(&m_mutex);
}

bool event_loop::alive(event_loop_guard const &) {
    // `m_async` only wakes the loop for waiting threads and is always active, so it is left out.
    uv_unref((uv_handle_t*)&m_async);
    bool alive = uv_loop_alive(m_loop);
    uv_ref((uv_handle_t*)&m_async);
    return alive;
}

bool event_loop::has_handles(event_loop_guard const &) {
    struct walk { uv_handle_t * m_async; bool m_found; } w = { (uv_handle_t*)&m_async, false };
    uv_walk(m_loop, [](uv_handle_t * h, void * arg) {
        walk * w = static_cast<walk *>(arg);
        if (h != w->m_async) w->m_found = true;
    }, &w);
    return w.m_found;
}

bool event_loop::on_loop_thread() const {
    return g_on_loop_thread;
}

bool event_loop::exiting_on_this_thread() const {
    return g_holds_exit_lock;
}

void event_loop::stop() {
    if (m_thread != nullptr) {
        lock();
        m_thread_stop = true;
        // Wakes a loop thread waiting on `m_cond`; `lock` already made a running `uv_run` return.
        unlock();
        m_thread->join();
        delete m_thread;
        m_thread = nullptr;
    }
}

void event_loop::restart() {
    if (m_thread != nullptr || m_loop == nullptr) {
        return;
    }
    lock();
    m_thread_stop = false;
    // A timer started before the loop thread's first iteration would count from the stale cached time.
    uv_update_time(m_loop);
    unlock();
    m_thread = new lthread([this]() { run(); });
}

bool event_loop::run_stopped() {
    // Read without the lock, which a blocked callback keeps while the loop thread runs.
    if (!m_thread_stop.load(std::memory_order_acquire)) {
        return false;
    }

    bool closing = false;
    lock();
    if (m_thread_stop) {
        uv_run(m_loop, UV_RUN_NOWAIT);
        uv_walk(m_loop, [](uv_handle_t * handle, void * arg) {
            *static_cast<bool*>(arg) |= uv_is_closing(handle) != 0;
        }, &closing);
    }
    unlock();
    return closing;
}

bool event_loop::stop_for_exit(deadline until) {
    if (!lock_until(until)) {
        return false;
    }

    g_holds_exit_lock = true;
#ifndef LEAN_WINDOWS
    // libuv's signal handler uses the pipe that `uv_library_shutdown` closes, so no signal handle may
    // stay started. `uv_walk` skips the loop's own handle for `SIGCHLD`, a private field of the loop.
    uv_walk(m_loop, [](uv_handle_t * handle, void *) {
        if (handle->type == UV_SIGNAL && !uv_is_closing(handle)) {
            uv_signal_stop((uv_signal_t*)handle);
        }
    }, nullptr);
    uv_signal_stop(&m_loop->child_watcher);
#endif
    // Waits for running thread-pool requests now. `exit()` would do so in libuv's exit handler, which
    // may run after the allocator's, while other threads still start and allocate. On a thread of its
    // own, since a DNS lookup may take far longer than `until`.
    static std::atomic<bool> shut_down{false};
    try {
        std::thread([] {
            uv_library_shutdown();
            shut_down = true;
        }).detach();
    } catch (std::system_error &) {
        uv_library_shutdown();
        shut_down = true;
    }
    // The loop thread takes the lock even when `until` has passed, as before `main` returns, when its
    // flush deadline is not set yet.
    until = std::max(until, std::chrono::steady_clock::now() + std::chrono::seconds(1));
    poll_backoff backoff;
    while (!shut_down) {
        if (std::chrono::steady_clock::now() >= until) return false;
        backoff.wait(until);
    }
#ifdef LEAN_WINDOWS
    // Windows resets a socket that is still open when the process ends, discarding its send buffer,
    // while `closesocket` keeps sending it.
    uv_walk(m_loop, [](uv_handle_t * handle, void *) {
        uv_os_fd_t fd;
        if (handle->type == UV_TCP && !uv_is_closing(handle) && uv_fileno(handle, &fd) == 0) {
            closesocket((SOCKET)fd);
        }
    }, nullptr);
#endif
    return true;
}

// The loop thread's body.
void event_loop::run() {
    g_on_loop_thread = true;
    while (true) {
        uv_mutex_lock(&m_mutex);

        // The waiters that had arrived by now go first.
        uint64_t arrived = m_arrivals.load();
        while (m_departures.load() < arrived) {
            uv_cond_timedwait(&m_cond, &m_mutex, g_waiter_recheck_ns);
        }

        // Checked with the lock held, since `alive` unreferences `m_async` under it.
        if (m_thread_stop || !uv_loop_alive(m_loop)) {
            uv_mutex_unlock(&m_mutex);
            break;
        }

        // `m_async` is always active, so the loop never runs out of things to wait on. A waiting thread
        // sends on it to make `uv_run` return, so that the mutex is released.
        uv_run(m_loop, UV_RUN_ONCE);

        uv_mutex_unlock(&m_mutex);
    }
}

/* Std.Internal.UV.Loop.configure (options : @& Loop.Options) : IO Unit */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_event_loop_configure(b_obj_arg options) {
    bool accum = lean_ctor_get_uint8(options, 0);
    bool block = lean_ctor_get_uint8(options, 1);

    int result = 0;

    {
        event_loop_guard guard;

        if (guard.stopped()) {
            result = LEAN_UV_ESTOPPED;
        } else if (accum) {
            result = uv_loop_configure(global_ev.m_loop, UV_METRICS_IDLE_TIME);
        }

        #if !defined(WIN32) && !defined(_WIN32)
        if (result == 0 && block) {
            result = uv_loop_configure(global_ev.m_loop, UV_LOOP_BLOCK_SIGNAL, SIGPROF);
        }
        #endif
    }

    if (result != 0) {
        return io_result_mk_uv_error(result);
    }

    return lean_io_result_mk_ok(lean_box(0));
}

/* Std.Internal.UV.Loop.alive : BaseIO Bool */
extern "C" LEAN_EXPORT uint8_t lean_uv_event_loop_alive() {
    event_loop_guard guard;
    return !guard.stopped() && global_ev.alive(guard);
}

extern "C" LEAN_EXPORT uint8_t lean_uv_event_loop_has_handles() {
    event_loop_guard guard;
    return !guard.stopped() && global_ev.has_handles(guard);
}

#else

/* Std.Internal.UV.Loop.configure (options : @& Loop.Options) : IO Unit */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_event_loop_configure(b_obj_arg options) {
    return io_result_mk_error("lean_uv_event_loop_configure is not supported");
}

/* Std.Internal.UV.Loop.alive : BaseIO Bool */
extern "C" LEAN_EXPORT uint8_t lean_uv_event_loop_alive() {
    return 0;
}

extern "C" LEAN_EXPORT uint8_t lean_uv_event_loop_has_handles() {
    return 0;
}

#endif

}
