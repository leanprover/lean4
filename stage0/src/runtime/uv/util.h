/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Sofia Rodrigues
*/
#pragma once
#include <lean/lean.h>
#include "runtime/debug.h"
#include "runtime/object.h"
#include "runtime/uv/event_loop.h"
#include <array>
#include <utility>
#include <vector>
#include <uv.h>

namespace lean {

// An owned reference to a Lean object, or `nullptr`. Move-only, so every transfer is explicit.
class owned_ref {
    lean_object * m_obj = nullptr;
public:
    owned_ref() = default;

    explicit owned_ref(obj_arg o) : m_obj(o) {}

    owned_ref(owned_ref && o) noexcept : m_obj(std::exchange(o.m_obj, nullptr)) {}

    owned_ref & operator=(owned_ref && o) noexcept {
        lean_assert(m_obj == nullptr);
        m_obj = std::exchange(o.m_obj, nullptr);
        return *this;
    }

    owned_ref(owned_ref const &) = delete;

    owned_ref & operator=(owned_ref const &) = delete;

    ~owned_ref() {
        if (m_obj != nullptr) lean_dec(m_obj);
    }

    static owned_ref retain(b_obj_arg o) {
        lean_inc(o);
        return owned_ref(o);
    }

    lean_object * get() const {
        return m_obj;
    }

    lean_object * release() {
        return std::exchange(m_obj, nullptr);
    }
};

// An operation in flight on a handle: its promise and an optional payload. The event loop holds a
// reference to the handle exactly while `m_promise` is set.
struct uv_pending_op {
    owned_ref m_promise;
    owned_ref m_payload;

    bool pending() const { return m_promise.get() != nullptr; }
};

// The `foreach` of a handle's external class: applies `f` to every Lean object `T::lean_refs()` lists.
// Under the loop lock, since other threads may replace and free these objects.
template<class T>
void uv_foreach_refs(void * obj, b_obj_arg f) {
#ifndef LEAN_EMSCRIPTEN
    event_loop_guard guard;
#endif
    for (owned_ref * ref : static_cast<T*>(obj)->lean_refs()) {
        if (lean_object * o = ref->get()) {
            lean_inc(f);
            lean_inc(o);
            lean_dec(lean_apply_1(f, o));
        }
    }
}

// The loop thread resolves and releases the promise, so its refcount has to be atomic.
inline lean_obj_res mk_mt_promise() {
    lean_object * promise = lean_promise_new();
    mark_mt(promise);
    return promise;
}

// Resolves `promise` with `.ok ()` if `status` is zero, and with the decoded libuv error otherwise.
// Does nothing without a promise, which finalization or `close` took and settles.
inline void resolve_with_code(int status, b_obj_arg promise) {
    if (promise == nullptr) {
        return;
    }
    obj_arg res = status == 0
        ? mk_except_ok(lean_box(0))
        : mk_except_err(lean_decode_uv_error(status, nullptr));

    lean_promise_resolve(res, promise);
}

struct uv_tracked_req;
// Every request libuv owns. Guarded by the loop lock.
inline uv_tracked_req * g_uv_requests = nullptr;

// A request whose callback settles `promise`, linked into `g_uv_requests` while libuv owns it, so that
// finalization can take the promise; the callback then finds it empty. It stays linked after that: a
// restarted loop runs the callback, which unlinks and frees it.
struct uv_tracked_req {
    uv_tracked_req * m_prev = nullptr;
    uv_tracked_req * m_next = nullptr;
    uv_req_t *       m_uv = nullptr;
    owned_ref        promise;

    void link(uv_req_t * uv) {
        m_uv = uv;
        m_next = g_uv_requests;
        if (g_uv_requests != nullptr) {
            g_uv_requests->m_prev = this;
        }
        g_uv_requests = this;
    }

    // Called once, by the callback of a linked request.
    void unlink() {
        if (m_prev != nullptr) {
            m_prev->m_next = m_next;
        } else {
            g_uv_requests = m_next;
        }
        if (m_next != nullptr) {
            m_next->m_prev = m_prev;
        }
    }
};

#ifndef LEAN_EMSCRIPTEN
// Starts `req` with `start`, which returns libuv's status, and returns the promise its callback settles.
// Under one lock with the stop check: once libuv has stopped there may be no task manager for a promise.
template<class Req, class Start>
lean_obj_res start_tracked(Req * req, Start start) {
    event_loop_guard guard;
    int result = LEAN_UV_ESTOPPED;

    if (!guard.stopped()) {
        req->promise = owned_ref(mk_mt_promise());
        result = start();
    }

    if (result != 0) {
        delete req;
        return io_result_mk_uv_error(result);
    }

    req->link((uv_req_t*)&req->uv);
    return lean_io_result_mk_ok(owned_ref::retain(req->promise.get()).release());
}
#endif

// What finalization takes from pending operations under the loop lock: their promises, settled with
// `LEAN_UV_ESTOPPED` once the loop thread is joined, and the loop's references to their handles.
struct uv_finalize_batch {
    std::vector<owned_ref> m_promises;
    std::vector<owned_ref> m_refs;
    // Before the flush: leave writes, UDP sends and TCP shutdowns pending. After it, they
    // are cancelled, closing the TCP sockets of writes and shutdowns.
    bool m_keep_flushable = false;

    // Takes a pending promise and the loop's reference to `handle`, held while the promise is pending.
    void take(owned_ref & promise, lean_object * handle) {
        if (promise.get() != nullptr) {
            m_promises.push_back(std::move(promise));
            m_refs.push_back(owned_ref(handle));
        }
    }

    // Also takes the payload, released with the references.
    void take(uv_pending_op & op, lean_object * handle) {
        if (op.pending()) {
            m_refs.push_back(std::move(op.m_payload));
            take(op.m_promise, handle);
        }
    }
};

// An array libuv allocated together with its length, released with `Free(data, count)`.
template<class T, void (*Free)(T*, int)>
class uv_owned_array {
    T * m_data;
    int m_count;
public:
    uv_owned_array(T * data, int count) : m_data(data), m_count(count) {}
    ~uv_owned_array() { Free(m_data, m_count); }
    uv_owned_array(uv_owned_array const &) = delete;
    uv_owned_array & operator=(uv_owned_array const &) = delete;
    T * begin() const { return m_data; }
    T * end() const { return m_data + m_count; }
};

}
