/*
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Sofia Rodrigues
*/

#include "runtime/uv/tcp.h"
#include "runtime/uv/buffer.h"
#include "runtime/uv/util.h"
#include <cstring>
#include <memory>
#include <new>

namespace lean {

#ifndef LEAN_EMSCRIPTEN

namespace {

// A connect request. The callback deletes it, and so does a failed submit.
struct tcp_connect_req_t : uv_tracked_req {
    uv_connect_t uv;
    owned_ref    socket;
};

// A write request. The callback deletes it, and so does a failed submit. It keeps `data` alive
// because libuv writes from its bytes.
struct tcp_send_req_t : uv_tracked_req {
    uv_write_t uv;
    owned_ref  socket;
    owned_ref  data;
};

}

// =======================================
// TCP socket object manipulation functions.

static void tcp_socket_finalizer(void* ptr) {
    lean_uv_tcp_socket_object* tcp_socket = (lean_uv_tcp_socket_object*)ptr;

    for (owned_ref * ref : tcp_socket->lean_refs()) {
        lean_always_assert(ref->get() == nullptr);
    }

    // `close` held the socket until its close callback, so the handle is already fully closed.
    if (tcp_socket->m_closed) {
        delete tcp_socket;
        return;
    }

    event_loop_guard guard;

    // The Lean object is being freed, so the close callback gets the struct instead. No callback
    // reads `data` as the Lean object after `uv_close`.
    tcp_socket->m_uv_tcp.data = tcp_socket;

    uv_close((uv_handle_t*)&tcp_socket->m_uv_tcp, [](uv_handle_t* handle) {
        delete static_cast<lean_uv_tcp_socket_object*>(handle->data);
    });
}

void initialize_libuv_tcp_socket() {
    g_uv_tcp_socket_external_class = lean_register_external_class(tcp_socket_finalizer, uv_foreach_refs<lean_uv_tcp_socket_object>);
}

// What a closed socket's pending operations report: `LEAN_UV_ESTOPPED` when a finalization closed it,
// and `EBADF` after a user's `close`. libuv completes pending writes and connects with `UV_ECANCELED`,
// as it does for a write queued behind a connect that fails, which is reported as it is.
static int closed_status(lean_uv_tcp_socket_object * tcp_socket, int status) {
    if (status != UV_ECANCELED || !tcp_socket->m_closed) return status;
    return tcp_socket->m_cancelled ? LEAN_UV_ESTOPPED : UV_EBADF;
}

// =======================================
// TCP Socket Operations

/* Std.Internal.UV.TCP.Socket.new : IO Socket */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_new() {
    lean_uv_tcp_socket_object* tcp_socket = new (std::nothrow) lean_uv_tcp_socket_object;
    if (tcp_socket == nullptr) {
        return io_result_mk_enomem();
    }

    event_loop_guard guard;
    int result = guard.stopped() ? LEAN_UV_ESTOPPED : uv_tcp_init(global_ev.m_loop, &tcp_socket->m_uv_tcp);

    if (result != 0) {
        delete tcp_socket;

        return io_result_mk_uv_error(result);
    }

    lean_object* obj = lean_uv_tcp_socket_new(tcp_socket);
    lean_mark_mt(obj);

    tcp_socket->m_uv_tcp.data = obj;

    return lean_io_result_mk_ok(obj);
}

/* Std.Internal.UV.TCP.Socket.connect (socket : @& Socket) (addr : @& SocketAddress) : IO (IO.Promise (Except IO.Error Unit)) */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_connect(b_obj_arg socket, b_obj_arg addr) {
    lean_uv_tcp_socket_object* tcp_socket = lean_to_uv_tcp_socket(socket);

    sockaddr_storage addr_struct;
    lean_socket_address_to_sockaddr_storage(addr, &addr_struct);

    tcp_connect_req_t * req = new (std::nothrow) tcp_connect_req_t;
    if (req == nullptr) {
        return io_result_mk_enomem();
    }
    req->uv.data = req;
    req->socket = owned_ref::retain(socket);

    auto on_connect = [](uv_connect_t * uv, int status) {
        std::unique_ptr<tcp_connect_req_t> req(static_cast<tcp_connect_req_t*>(uv->data));
        req->unlink();
        resolve_with_code(closed_status(lean_to_uv_tcp_socket(req->socket.get()), status), req->promise.get());
    };

    return start_tracked(req, [&] {
        return tcp_socket->m_closed ? UV_EBADF : uv_tcp_connect(&req->uv, &tcp_socket->m_uv_tcp, (sockaddr*)&addr_struct, on_connect);
    });
}

/* Std.Internal.UV.TCP.Socket.send (socket : @& Socket) (data : Array ByteArray) : IO (IO.Promise (Except IO.Error Unit)) */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_send(b_obj_arg socket, obj_arg data_array) {
    lean_uv_tcp_socket_object* tcp_socket = lean_to_uv_tcp_socket(socket);
    owned_ref data(data_array);

    if (lean_array_size(data_array) == 0) {
        // Made under the lock after the stop check, as in `start_tracked`.
        event_loop_guard guard;
        if (guard.stopped()) {
            return io_result_mk_uv_error(LEAN_UV_ESTOPPED);
        }
        lean_object * promise = mk_mt_promise();
        resolve_with_code(0, promise);

        return lean_io_result_mk_ok(promise);
    }

    uv_send_bufs bufs;
    if (lean_object * error = bufs.init(data_array)) {
        return error;
    }

    tcp_send_req_t * req = new (std::nothrow) tcp_send_req_t;
    if (req == nullptr) {
        return io_result_mk_enomem();
    }
    mark_mt(data_array);
    req->uv.data = req;
    req->socket = owned_ref::retain(socket);
    req->data = std::move(data);

    auto on_write = [](uv_write_t * uv, int status) {
        std::unique_ptr<tcp_send_req_t> req(static_cast<tcp_send_req_t*>(uv->data));
        req->unlink();
        resolve_with_code(closed_status(lean_to_uv_tcp_socket(req->socket.get()), status), req->promise.get());
    };

    return start_tracked(req, [&] {
        return tcp_socket->m_closed ? UV_EBADF : uv_write(&req->uv, (uv_stream_t*)&tcp_socket->m_uv_tcp, bufs.data(), bufs.count(), on_write);
    });
}

/* Std.Internal.UV.TCP.Socket.recv? (socket : @& Socket) (size : UInt64) : IO (IO.Promise (Except IO.Error (Option ByteArray))) */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_recv(b_obj_arg socket, uint64_t buffer_size) {
    lean_uv_tcp_socket_object* tcp_socket = lean_to_uv_tcp_socket(socket);

    auto alloc_cb = [](uv_handle_t* handle, size_t suggested_size, uv_buf_t* buf) {
        lean_uv_tcp_socket_object* tcp_socket = lean_to_uv_tcp_socket((lean_object*)handle->data);

        buf->base = (char*)lean_sarray_cptr(tcp_socket->m_read.m_payload.get());
        buf->len = lean_sarray_capacity(tcp_socket->m_read.m_payload.get());
    };

    auto read_cb = [](uv_stream_t* stream, ssize_t nread, const uv_buf_t* buf) {
        if (nread == 0) return;

        uv_read_stop(stream);

        lean_uv_tcp_socket_object* tcp_socket = lean_to_uv_tcp_socket((lean_object*)stream->data);

        // The event loop does not own the socket anymore. Declared first so it is released last.
        owned_ref keep_alive((lean_object*)stream->data);
        uv_pending_op op = std::move(tcp_socket->m_read);

        if (nread >= 0) {
            lean_object * byte_array = fit_read_buffer(op.m_payload.release(), nread);
            lean_promise_resolve(mk_except_ok(lean::mk_option_some(byte_array)), op.m_promise.get());
        } else if (nread == UV_EOF) {
            lean_promise_resolve(mk_except_ok(lean::mk_option_none()), op.m_promise.get());
        } else {
            lean_promise_resolve(mk_except_err(lean_decode_uv_error(nread, nullptr)), op.m_promise.get());
        }
    };

    owned_ref promise;
    uv_pending_op failed;

    int result;
    {
        // Locking early prevents potential parallelism issues setting the receive buffer.
        event_loop_guard guard;

        if (guard.stopped()) return io_result_mk_uv_error(LEAN_UV_ESTOPPED);
        if (tcp_socket->m_closed) {
            return io_result_mk_uv_error(UV_EBADF);
        }

        if (tcp_socket->m_read.pending()) {
            return io_result_mk_uv_error(UV_EALREADY);
        }

        if (lean_object * size_error = recv_size_error(buffer_size)) {
            return size_error;
        }

        promise = owned_ref(mk_mt_promise());
        tcp_socket->m_read = uv_pending_op{owned_ref::retain(promise.get()), owned_ref(lean_alloc_sarray(1, 0, buffer_size))};

        result = uv_read_start((uv_stream_t*)&tcp_socket->m_uv_tcp, alloc_cb, read_cb);

        if (result < 0) {
            failed = std::move(tcp_socket->m_read);
        } else {
            // The event loop owns the socket.
            lean_inc(socket);
        }
    }

    if (result < 0) {
        return io_result_mk_uv_error(result);
    }

    return lean_io_result_mk_ok(promise.release());
}

/* Std.Internal.UV.TCP.Socket.waitReadable (socket : @& Socket) : IO (IO.Promise (Except IO.Error Bool)) */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_wait_readable(b_obj_arg socket) {
    lean_uv_tcp_socket_object* tcp_socket = lean_to_uv_tcp_socket(socket);

    auto alloc_cb = [](uv_handle_t* handle, size_t suggested_size, uv_buf_t* buf) {
        // According to libuv documentation if we do this we do not lose data and a UV_ENOBUFS will
        // be triggered in the read cb.
        buf->base = nullptr;
        buf->len = 0;
    };

    auto read_cb = [](uv_stream_t* stream, ssize_t nread, const uv_buf_t* buf) {
        // `nread == 0` is libuv's equivalent of `EAGAIN`: the socket is not actually readable, so
        // keep waiting rather than resolving the promise.
        if (nread == 0) return;

        uv_read_stop(stream);

        lean_uv_tcp_socket_object* tcp_socket = lean_to_uv_tcp_socket((lean_object*)stream->data);

        // The event loop does not own the socket anymore. Declared first so it is released last.
        owned_ref keep_alive((lean_object*)stream->data);
        uv_pending_op op = std::move(tcp_socket->m_read);

        if (nread == UV_EOF) {
            lean_promise_resolve(mk_except_ok(lean_box(0)), op.m_promise.get());
        } else if (nread < 0 && nread != UV_ENOBUFS) {
            lean_promise_resolve(mk_except_err(lean_decode_uv_error(nread, nullptr)), op.m_promise.get());
        } else {
            lean_promise_resolve(mk_except_ok(lean_box(1)), op.m_promise.get());
        }
    };

    owned_ref promise;
    uv_pending_op failed;
    int result;
    {
        event_loop_guard guard;

        if (guard.stopped()) return io_result_mk_uv_error(LEAN_UV_ESTOPPED);
        if (tcp_socket->m_closed) {
            return io_result_mk_uv_error(UV_EBADF);
        }

        if (tcp_socket->m_read.pending()) {
            return io_result_mk_uv_error(UV_EALREADY);
        }

        promise = owned_ref(mk_mt_promise());
        tcp_socket->m_read = uv_pending_op{owned_ref::retain(promise.get()), owned_ref()};

        result = uv_read_start((uv_stream_t*)&tcp_socket->m_uv_tcp, alloc_cb, read_cb);

        if (result < 0) {
            failed = std::move(tcp_socket->m_read);
        } else {
            // The event loop owns the socket.
            lean_inc(socket);
        }
    }

    if (result < 0) {
        return io_result_mk_uv_error(result);
    }

    return lean_io_result_mk_ok(promise.release());
}

/* Std.Internal.UV.TCP.Socket.cancelRecv (socket : @& Socket) : IO Unit */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_cancel_recv(b_obj_arg socket) {
    lean_uv_tcp_socket_object* tcp_socket = lean_to_uv_tcp_socket(socket);

    // Released after the unlock, the socket last.
    owned_ref keep_alive;
    uv_pending_op op;
    {
        event_loop_guard guard;

        if (tcp_socket->m_read.pending()) {
            uv_read_stop((uv_stream_t*)&tcp_socket->m_uv_tcp);

            op = std::move(tcp_socket->m_read);
            keep_alive = owned_ref(socket);
        }
    }

    return lean_io_result_mk_ok(lean_box(0));
}

/* Std.Internal.UV.TCP.Socket.bind (socket : @& Socket) (addr : @& SocketAddress) : IO Unit */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_bind(b_obj_arg socket, b_obj_arg addr) {
    lean_uv_tcp_socket_object* tcp_socket = lean_to_uv_tcp_socket(socket);

    sockaddr_storage addr_ptr;
    lean_socket_address_to_sockaddr_storage(addr, &addr_ptr);

    int result;
    {
        event_loop_guard guard;
        // On a closed handle, libuv would open a new socket.
        result = guard.stopped() ? LEAN_UV_ESTOPPED : tcp_socket->m_closed ? UV_EBADF : uv_tcp_bind(&tcp_socket->m_uv_tcp, (sockaddr*)&addr_ptr, 0);
    }

    if (result < 0) {
        return io_result_mk_uv_error(result);
    }

    return lean_io_result_mk_ok(lean_box(0));
}

/* Std.Internal.UV.TCP.Socket.listen (socket : @& Socket) (backlog : Int32) : IO Unit */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_listen(b_obj_arg socket, int32_t backlog) {
    lean_uv_tcp_socket_object* tcp_socket = lean_to_uv_tcp_socket(socket);

    auto on_connection = [](uv_stream_t* stream, int status) {
        lean_object* socket = (lean_object*)stream->data;
        lean_uv_tcp_socket_object* tcp_socket = lean_to_uv_tcp_socket(socket);

        // libuv reports a connection once and keeps it queued until `uv_accept` takes it.
        if (status >= 0 && tcp_socket->m_accept.m_payload.get() == nullptr) {
            tcp_socket->m_pending_connections++;
        }

        if (!tcp_socket->m_accept.pending()) {
            return;
        }

        // The accept increases the count and then the listen decreases. Declared first so it is
        // released last.
        owned_ref keep_alive(socket);
        uv_pending_op op = std::move(tcp_socket->m_accept);

        int result = status;

        if (status >= 0 && op.m_payload.get() != nullptr) {
            lean_uv_tcp_socket_object* client_socket = lean_to_uv_tcp_socket(op.m_payload.get());
            result = uv_accept((uv_stream_t*)&tcp_socket->m_uv_tcp, (uv_stream_t*)&client_socket->m_uv_tcp);
        }

        if (result < 0) {
            resolve_with_code(result, op.m_promise.get());
        } else {
            lean_object * client = op.m_payload.get() != nullptr ? op.m_payload.release() : lean_box(0);
            lean_promise_resolve(mk_except_ok(client), op.m_promise.get());
        }
    };

    int result;
    {
        event_loop_guard guard;

        result = guard.stopped() ? LEAN_UV_ESTOPPED : tcp_socket->m_closed ? UV_EBADF : uv_listen((uv_stream_t*)&tcp_socket->m_uv_tcp, backlog, on_connection);

        if (result == 0) {
            tcp_socket->m_listening = true;
        }
    }

    if (result < 0) {
        return io_result_mk_uv_error(result);
    }

    return lean_io_result_mk_ok(lean_box(0));
}

// An accept on a socket that is not listening would wait for a connection that never arrives.
static lean_obj_res tcp_not_listening_error() {
    return lean_io_result_mk_error(lean_mk_io_error_invalid_argument(EINVAL, mk_string("socket is not listening")));
}

/* Std.Internal.UV.TCP.Socket.accept (socket : @& Socket) : IO (IO.Promise (Except IO.Error Socket)) */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_accept(b_obj_arg socket) {
    lean_uv_tcp_socket_object* tcp_socket = lean_to_uv_tcp_socket(socket);

    owned_ref client;
    owned_ref promise;
    int result;
    {
        // Locking early prevents potential parallelism issues setting `m_accept`.
        event_loop_guard guard;

        if (guard.stopped()) return io_result_mk_uv_error(LEAN_UV_ESTOPPED);
        if (tcp_socket->m_closed) {
            return io_result_mk_uv_error(UV_EBADF);
        }

        if (tcp_socket->m_accept.pending()) {
            return lean_io_result_mk_error(lean_mk_io_error_other_error(-UV_EALREADY, mk_string("parallel accept is not allowed! consider binding multiple sockets to the same address and accepting on them instead")));
        }

        if (!tcp_socket->m_listening) {
            return tcp_not_listening_error();
        }

        lean_object* client_res = lean_uv_tcp_new();

        if (lean_io_result_is_error(client_res)) {
            return client_res;
        }

        client = owned_ref(lean_io_result_take_value(client_res));

        promise = owned_ref(mk_mt_promise());

        lean_uv_tcp_socket_object* client_socket = lean_to_uv_tcp_socket(client.get());

        result = uv_accept((uv_stream_t*)&tcp_socket->m_uv_tcp, (uv_stream_t*)&client_socket->m_uv_tcp);

        // `uv_accept` takes the queued connection unless there is none, even when it fails.
        if (result != UV_EAGAIN && tcp_socket->m_pending_connections > 0) {
            tcp_socket->m_pending_connections--;
        }

        if (result == UV_EAGAIN) {
            // The event loop owns the object. It will be released in the listen
            lean_inc(socket);

            tcp_socket->m_accept = uv_pending_op{owned_ref::retain(promise.get()), std::move(client)};
        }
    }

    if (result < 0 && result != UV_EAGAIN) {
        resolve_with_code(result, promise.get());
    } else if (result >= 0) {
        lean_promise_resolve(mk_except_ok(client.release()), promise.get());
    }

    return lean_io_result_mk_ok(promise.release());
}

/* Std.Internal.UV.TCP.Socket.tryAccept (socket : @& Socket) : IO (Except IO.Error (Option Socket)) */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_try_accept(b_obj_arg socket) {
    lean_uv_tcp_socket_object* tcp_socket = lean_to_uv_tcp_socket(socket);

    owned_ref client;
    int result;
    {
        // Locking early prevents potential parallelism issues setting `m_accept`.
        event_loop_guard guard;

        if (guard.stopped()) return io_result_mk_uv_error(LEAN_UV_ESTOPPED);
        if (tcp_socket->m_closed) {
            return io_result_mk_uv_error(UV_EBADF);
        }

        if (tcp_socket->m_accept.pending()) {
            return lean_io_result_mk_error(lean_mk_io_error_other_error(-UV_EALREADY, mk_string("parallel accept is not allowed! consider binding multiple sockets to the same address and accepting on them instead")));
        }

        if (!tcp_socket->m_listening) {
            return tcp_not_listening_error();
        }

        lean_object* client_res = lean_uv_tcp_new();

        if (lean_io_result_is_error(client_res)) {
            return client_res;
        }

        client = owned_ref(lean_io_result_take_value(client_res));
        lean_uv_tcp_socket_object* client_socket = lean_to_uv_tcp_socket(client.get());

        result = uv_accept((uv_stream_t*)&tcp_socket->m_uv_tcp, (uv_stream_t*)&client_socket->m_uv_tcp);

        // `uv_accept` takes the queued connection unless there is none, even when it fails.
        if (result != UV_EAGAIN && tcp_socket->m_pending_connections > 0) {
            tcp_socket->m_pending_connections--;
        }
    }

    if (result < 0 && result != UV_EAGAIN) {
        return io_result_mk_uv_error(result);
    } else if (result >= 0) {
        return lean_io_result_mk_ok(mk_except_ok(lean::mk_option_some(client.release())));
    } else {
        return lean_io_result_mk_ok(mk_except_ok(lean::mk_option_none()));
    }
}



/* Std.Internal.UV.TCP.Socket.waitAcceptable (socket : @& Socket) : IO (IO.Promise (Except IO.Error Unit)) */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_wait_acceptable(b_obj_arg socket) {
    lean_uv_tcp_socket_object* tcp_socket = lean_to_uv_tcp_socket(socket);

    owned_ref promise;
    bool ready;
    {
        event_loop_guard guard;

        if (guard.stopped()) return io_result_mk_uv_error(LEAN_UV_ESTOPPED);
        if (tcp_socket->m_closed) {
            return io_result_mk_uv_error(UV_EBADF);
        }

        if (tcp_socket->m_accept.pending()) {
            return io_result_mk_uv_error(UV_EALREADY);
        }

        if (!tcp_socket->m_listening) {
            return tcp_not_listening_error();
        }

        promise = owned_ref(mk_mt_promise());

        ready = tcp_socket->m_pending_connections > 0;

        if (!ready) {
            // The event loop owns the object. It will be released in the listen
            lean_inc(socket);
            tcp_socket->m_accept = uv_pending_op{owned_ref::retain(promise.get()), owned_ref()};
        }
    }

    if (ready) {
        lean_promise_resolve(mk_except_ok(lean_box(0)), promise.get());
    }

    return lean_io_result_mk_ok(promise.release());
}

/* Std.Internal.UV.TCP.Socket.cancelAccept (socket : @& Socket) : IO Unit */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_cancel_accept(b_obj_arg socket) {
    lean_uv_tcp_socket_object* tcp_socket = lean_to_uv_tcp_socket(socket);

    // Released after the unlock, the socket last.
    owned_ref keep_alive;
    uv_pending_op op;
    {
        event_loop_guard guard;

        if (tcp_socket->m_accept.pending()) {
            op = std::move(tcp_socket->m_accept);
            keep_alive = owned_ref(socket);
        }
    }

    return lean_io_result_mk_ok(lean_box(0));
}

/* Std.Internal.UV.TCP.Socket.shutdown (socket : @& Socket) : IO (IO.Promise (Except IO.Error Unit)) */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_shutdown(b_obj_arg socket) {
    lean_uv_tcp_socket_object* tcp_socket = lean_to_uv_tcp_socket(socket);

    auto on_shutdown = [](uv_shutdown_t* req, int status) {
        lean_uv_tcp_socket_object* tcp_socket = lean_to_uv_tcp_socket((lean_object*)req->data);

        // Declared first so it is released last.
        owned_ref keep_alive((lean_object*)req->data);
        owned_ref promise = std::move(tcp_socket->m_promise_shutdown);

        resolve_with_code(status, promise.get());

        free(req);
    };

    uv_shutdown_t* shutdown_req;
    owned_ref promise;
    owned_ref failed;
    int result;
    {
        // Locking early prevents potential parallelism issues setting the m_promise_shutdown.
        event_loop_guard guard;

        if (guard.stopped()) return io_result_mk_uv_error(LEAN_UV_ESTOPPED);

        // `uv_shutdown` clears the writable flag right away, so a second request fails with `ENOTCONN`
        // no matter whether the first one is still pending; reject it here to report a meaningful error.
        if (tcp_socket->m_closed) {
            return io_result_mk_uv_error(UV_EBADF);
        }

        if (tcp_socket->m_shutdown_requested) {
            return lean_io_result_mk_error(lean_mk_io_error_other_error(-UV_EALREADY, mk_string("shutdown already requested")));
        }

        shutdown_req = (uv_shutdown_t*)malloc(sizeof(uv_shutdown_t));
        if (shutdown_req == nullptr) {
            return io_result_mk_enomem();
        }
        shutdown_req->data = (void*)socket;

        promise = owned_ref(mk_mt_promise());
        tcp_socket->m_promise_shutdown = owned_ref::retain(promise.get());

        result = uv_shutdown(shutdown_req, (uv_stream_t*)&tcp_socket->m_uv_tcp, on_shutdown);

        if (result < 0) {
            failed = std::move(tcp_socket->m_promise_shutdown);
        } else {
            tcp_socket->m_shutdown_requested = true;

            // The event loop owns the socket.
            lean_inc(socket);
        }
    }

    if (result < 0) {
        free(shutdown_req);

        return io_result_mk_uv_error(result);
    }

    return lean_io_result_mk_ok(promise.release());
}

/* Std.Internal.UV.TCP.Socket.close (socket : @& Socket) : IO Unit */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_close(b_obj_arg socket) {
    lean_uv_tcp_socket_object* tcp_socket = lean_to_uv_tcp_socket(socket);

    // Released after the unlock, the socket last: each is the loop's reference for a pending read or
    // accept, which no callback releases once the handle is closed.
    owned_ref read_keep_alive;
    owned_ref accept_keep_alive;
    uv_pending_op read;
    uv_pending_op accept;
    // Finalization skips closing handles, and libuv may complete the shutdown without a task manager.
    owned_ref shutdown;
    {
        event_loop_guard guard;

        if (tcp_socket->m_closed) {
            return lean_io_result_mk_ok(lean_box(0));
        }
        tcp_socket->m_closed = true;
        shutdown = std::move(tcp_socket->m_promise_shutdown);

        if (tcp_socket->m_read.pending()) {
            read = std::move(tcp_socket->m_read);
            read_keep_alive = owned_ref(socket);
        }

        if (tcp_socket->m_accept.pending()) {
            accept = std::move(tcp_socket->m_accept);
            accept_keep_alive = owned_ref(socket);
        }

#ifdef LEAN_WINDOWS
        // libuv on Windows cancels pending writes with `CancelIo`, which reaches only the writes this
        // thread issued, and closes the socket once no write is pending. A write another thread
        // issued to a peer that does not read would keep the socket open, so cancel them all.
        uv_os_fd_t fd;
        if (!tcp_socket->m_listening && uv_fileno((uv_handle_t*)&tcp_socket->m_uv_tcp, &fd) == 0) {
            CancelIoEx(fd, nullptr);
        }
#endif

        // libuv reads `data` as the Lean object until the close callback, which then releases it.
        // Pending writes and connects complete before that, as `closed_status` describes.
        lean_inc(socket);
        uv_close((uv_handle_t*)&tcp_socket->m_uv_tcp, [](uv_handle_t* handle) {
            lean_dec((lean_object*)handle->data);
        });
    }

    if (read.pending()) {
        resolve_with_code(UV_EBADF, read.m_promise.get());
    }

    if (accept.pending()) {
        resolve_with_code(UV_EBADF, accept.m_promise.get());
    }

    resolve_with_code(UV_EBADF, shutdown.get());

    return lean_io_result_mk_ok(lean_box(0));
}

/* Std.Internal.UV.TCP.Socket.getPeerName (socket : @& Socket) : IO SocketAddress */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_getpeername(b_obj_arg socket) {
    lean_uv_tcp_socket_object* tcp_socket = lean_to_uv_tcp_socket(socket);

    sockaddr_storage addr_storage;
    int addr_len = sizeof(addr_storage);

    int result;
    {
        event_loop_guard guard;
        result = guard.stopped() ? LEAN_UV_ESTOPPED : tcp_socket->m_closed ? UV_EBADF : uv_tcp_getpeername(&tcp_socket->m_uv_tcp, (struct sockaddr*)&addr_storage, &addr_len);
    }

    if (result < 0) {
        return io_result_mk_uv_error(result);
    }

    lean_object* lean_addr = lean_sockaddr_to_socketaddress((struct sockaddr*)&addr_storage);

    return lean_io_result_mk_ok(lean_addr);
}

/* Std.Internal.UV.TCP.Socket.getSockName (socket : @& Socket) : IO SocketAddress */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_getsockname(b_obj_arg socket) {
    lean_uv_tcp_socket_object* tcp_socket = lean_to_uv_tcp_socket(socket);

    struct sockaddr_storage addr_storage;
    int addr_len = sizeof(addr_storage);

    int result;
    {
        event_loop_guard guard;
        result = guard.stopped() ? LEAN_UV_ESTOPPED : tcp_socket->m_closed ? UV_EBADF : uv_tcp_getsockname(&tcp_socket->m_uv_tcp, (struct sockaddr*)&addr_storage, &addr_len);
    }

    if (result < 0) {
        return io_result_mk_uv_error(result);
    }

    lean_object* lean_addr = lean_sockaddr_to_socketaddress((struct sockaddr*)&addr_storage);
    return lean_io_result_mk_ok(lean_addr);
}

/* Std.Internal.UV.TCP.Socket.noDelay (socket : @& Socket) : IO Unit */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_nodelay(b_obj_arg socket) {
    lean_uv_tcp_socket_object* tcp_socket = lean_to_uv_tcp_socket(socket);

    int result;
    {
        event_loop_guard guard;
        result = guard.stopped() ? LEAN_UV_ESTOPPED : tcp_socket->m_closed ? UV_EBADF : uv_tcp_nodelay(&tcp_socket->m_uv_tcp, 1);
    }

    if (result < 0) {
        return io_result_mk_uv_error(result);
    }

    return lean_io_result_mk_ok(lean_box(0));
}

/* Std.Internal.UV.TCP.Socket.keepAlive (socket : @& Socket) (enable : Int8) (delay : UInt32) : IO Unit */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_keepalive(b_obj_arg socket, uint8_t enable, uint32_t delay) {
    lean_uv_tcp_socket_object* tcp_socket = lean_to_uv_tcp_socket(socket);

    int result;
    {
        event_loop_guard guard;
        // Lean passes `Int8` as `uint8_t`.
        result = guard.stopped() ? LEAN_UV_ESTOPPED : tcp_socket->m_closed ? UV_EBADF : uv_tcp_keepalive(&tcp_socket->m_uv_tcp, (int8_t)enable, delay);
    }

    if (result < 0) {
        return io_result_mk_uv_error(result);
    }

    return lean_io_result_mk_ok(lean_box(0));
}

void tcp_close_cancelled(lean_object * socket, uv_finalize_batch & batch) {
    lean_uv_tcp_socket_object * tcp_socket = lean_to_uv_tcp_socket(socket);
    if (tcp_socket->m_closed) return;
    tcp_socket->m_cancelled = true;
    // The close would settle it. The shutdown request keeps its own reference to the socket.
    if (tcp_socket->m_promise_shutdown.get() != nullptr) {
        batch.m_promises.push_back(std::move(tcp_socket->m_promise_shutdown));
    }
    lean_dec(lean_uv_tcp_close(socket));
}

// Discards what a socket reads while finalization flushes its writes.
static void drain_alloc(uv_handle_t *, size_t, uv_buf_t * buf) {
    // Only callbacks use it, which run under the loop lock.
    static char scratch[64 * 1024];
    *buf = uv_buf_init(scratch, sizeof(scratch));
}

static void drain_read(uv_stream_t * stream, ssize_t nread, uv_buf_t const *) {
    if (nread < 0) uv_read_stop(stream);
}

void tcp_take_pending(lean_object * obj, uv_finalize_batch & batch) {
    lean_uv_tcp_socket_object * tcp_socket = lean_to_uv_tcp_socket(obj);
    uv_stream_t * stream = (uv_stream_t*)&tcp_socket->m_uv_tcp;
    if (tcp_socket->m_read.pending() || tcp_socket->m_draining) {
        uv_read_stop(stream);
        tcp_socket->m_draining = false;
    }
    // A peer that answers what it reads stops reading once its answers fill the receive buffer, which
    // would stall the flush.
    if (batch.m_keep_flushable && !tcp_socket->m_listening
        && (uv_stream_get_write_queue_size(stream) > 0 || tcp_socket->m_promise_shutdown.get() != nullptr)) {
        tcp_socket->m_draining = uv_read_start(stream, drain_alloc, drain_read) == 0;
    }
    // An accept's payload is a socket whose finalizer closes a handle, so it must outlive the walk.
    batch.take(tcp_socket->m_read, obj);
    batch.take(tcp_socket->m_accept, obj);
    if (!batch.m_keep_flushable && tcp_socket->m_promise_shutdown.get() != nullptr) {
        tcp_close_cancelled(obj, batch);
    }
}

#else

// =======================================
// TCP Socket Operations

extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_new() {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_connect(b_obj_arg socket, b_obj_arg addr) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_send(b_obj_arg socket, obj_arg data) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_recv(b_obj_arg socket, uint64_t buffer_size) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_wait_readable(b_obj_arg socket) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_cancel_recv(b_obj_arg socket) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_bind(b_obj_arg socket, b_obj_arg addr) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_listen(b_obj_arg socket, int32_t backlog) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_cancel_accept(b_obj_arg socket) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_try_accept(b_obj_arg socket) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_wait_acceptable(b_obj_arg socket) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_accept(b_obj_arg socket) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_shutdown(b_obj_arg socket) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_close(b_obj_arg socket) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}


// =======================================
// TCP Socket Utility Functions

extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_getpeername(b_obj_arg socket) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_getsockname(b_obj_arg socket) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_nodelay(b_obj_arg socket) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

extern "C" LEAN_EXPORT lean_obj_res lean_uv_tcp_keepalive(b_obj_arg socket, uint8_t enable, uint32_t delay) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

#endif
}
