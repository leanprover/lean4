/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Sebastian Ullrich
*/
#include <cstdlib>
#include <cstring>
#include <string>
#include "runtime/object.h"
#include "runtime/io.h"
#include "runtime/sstream.h"
#include "library/module.h"

/* PROTOTYPE (shared build process): the server side of a build session. See `util/shell.cpp` for
   the protocol and the client side. */
#if !defined(LEAN_WINDOWS) && !defined(LEAN_EMSCRIPTEN)
#include <poll.h>
#include <unistd.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <netinet/in.h>
#include <arpa/inet.h>
#include <sys/file.h>
#include <sys/wait.h>
#include <fcntl.h>
#include <thread>
namespace lean {
static bool write_all(int fd, void const * buf, size_t n) {
    char const * p = static_cast<char const *>(buf);
    while (n > 0) {
        ssize_t r = write(fd, p, n);
        if (r < 0) { if (errno == EINTR) continue; return false; }
        p += r; n -= r;
    }
    return true;
}

static bool read_all(int fd, void * buf, size_t n) {
    char * p = static_cast<char *>(buf);
    while (n > 0) {
        ssize_t r = read(fd, p, n);
        if (r < 0) { if (errno == EINTR) continue; return false; }
        if (r == 0) return false;
        p += r; n -= r;
    }
    return true;
}

static bool write_u32(int fd, uint32_t v) { return write_all(fd, &v, sizeof(v)); }
static bool read_u32(int fd, uint32_t & v) { return read_all(fd, &v, sizeof(v)); }
static bool write_str(int fd, char const * s, size_t n) {
    return write_u32(fd, static_cast<uint32_t>(n)) && write_all(fd, s, n);
}
static bool read_str(int fd, std::string & s) {
    uint32_t n;
    if (!read_u32(fd, n)) return false;
    s.resize(n);
    return n == 0 || read_all(fd, &s[0], n);
}

/* Test-only transport for environments without Unix sockets, such as some sandboxes: with
   `LEAN_BUILD_SESSION_TCP` set, a worker listens on a loopback port and the socket path is a
   regular file that holds the port. Any local user can connect to such a port. */
static bool build_session_tcp() {
    char const * v = getenv("LEAN_BUILD_SESSION_TCP");
    return v && *v;
}

extern "C" void lean_shared_region_cache_counts(size_t * hits, size_t * misses);
extern "C" void lean_request_counts(size_t * started, size_t * destroyed);
extern "C" size_t lean_request_num_escapes();
extern "C" void lean_request_memory_report(size_t * before_kb, size_t * after_kb);
extern "C" void lean_request_main_heap_report();
extern "C" void lean_request_purge_idle();
extern "C" void lean_request_mappings_report();
extern "C" void lean_request_memory_by_mapping(size_t * files_kb, size_t * other_kb, size_t * num_file_mappings);

/* buildWorkerListen (sock : @& String) : IO UInt32
   Listens on `sock` and exits the process once the session lock next to it is released. */
extern "C" LEAN_EXPORT obj_res lean_build_worker_listen(b_obj_arg osock) {
    std::string sock(lean_string_cstr(osock));
    int fd;
    if (build_session_tcp()) {
        struct sockaddr_in addr;
        socklen_t len = sizeof(addr);
        fd = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
        memset(&addr, 0, sizeof(addr));
        addr.sin_family = AF_INET;
        addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
        if (fd < 0 || bind(fd, reinterpret_cast<struct sockaddr *>(&addr), sizeof(addr)) != 0 || listen(fd, 512) != 0
            || getsockname(fd, reinterpret_cast<struct sockaddr *>(&addr), &len) != 0)
            return io_result_mk_error((sstream() << "build worker: cannot listen on a loopback port: " << strerror(errno)).str());
        // clients must only see the complete file
        std::string tmp = sock + ".tmp";
        FILE * f = fopen(tmp.c_str(), "w");
        if (!f) return io_result_mk_error("build worker: cannot write the port file");
        fprintf(f, "%d\n", static_cast<int>(ntohs(addr.sin_port)));
        fclose(f);
        rename(tmp.c_str(), sock.c_str());
    } else {
        struct sockaddr_un addr;
        if (sock.size() >= sizeof(addr.sun_path))
            return io_result_mk_error("build worker: socket path too long");
        fd = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0);
        memset(&addr, 0, sizeof(addr));
        addr.sun_family = AF_UNIX;
        strcpy(addr.sun_path, sock.c_str());
        if (fd < 0 || bind(fd, reinterpret_cast<struct sockaddr *>(&addr), sizeof(addr)) != 0 || listen(fd, 512) != 0)
            return io_result_mk_error((sstream() << "build worker: cannot listen on '" << sock << "': " << strerror(errno)).str());
    }
    std::string dir = sock.substr(0, sock.find_last_of('/'));
    std::thread([=]() {
        int lock_fd = open((dir + "/session.lock").c_str(), O_RDONLY | O_CLOEXEC);
        // The build tool holds the lock exclusively; if the file is gone, so is the session.
        if (lock_fd >= 0) {
            while (flock(lock_fd, LOCK_SH) != 0 && errno == EINTR) {}
        }
        size_t hits = 0, misses = 0;
        lean_shared_region_cache_counts(&hits, &misses);
        size_t started = 0, destroyed = 0;
        lean_request_counts(&started, &destroyed);
        fprintf(stderr, "build worker: session ended; region cache hits %zu, misses %zu; request heaps %zu, destroyed %zu, escaped values %zu\n",
                hits, misses, started, destroyed, lean_request_num_escapes());
        size_t before_kb = 0, after_kb = 0;
        lean_request_memory_report(&before_kb, &after_kb);
        fprintf(stderr, "build worker: anonymous memory %zu MB, after returning idle memory %zu MB\n",
                before_kb / 1024, after_kb / 1024);
        if (getenv("LEAN_BUILD_WORKER_HEAP_REPORT"))
            lean_request_main_heap_report(), lean_request_mappings_report();
        size_t files_kb = 0, other_kb = 0, num_files = 0;
        lean_request_memory_by_mapping(&files_kb, &other_kb, &num_files);
        fprintf(stderr, "build worker: by mapping: module files %zu MB in %zu mappings, other %zu MB\n",
                files_kb / 1024, num_files, other_kb / 1024);
        unlink(sock.c_str());
        _exit(0);
    }).detach();
    return lean_io_result_mk_ok(lean_box_uint32(static_cast<uint32_t>(fd)));
}

/* buildWorkerAccept (listenFd : UInt32) : IO UInt32 */
extern "C" LEAN_EXPORT obj_res lean_build_worker_accept(uint32_t listen_fd) {
    /* `LEAN_BUILD_WORKER_IDLE_PURGE=<ms>`: a worker that got no request for that long returns its
       idle memory to the system. */
    static const char * idle_env = getenv("LEAN_BUILD_WORKER_IDLE_PURGE");
    if (idle_env) {
        struct pollfd pfd = { static_cast<int>(listen_fd), POLLIN, 0 };
        if (poll(&pfd, 1, atoi(idle_env)) == 0)
            lean_request_purge_idle();
    }
    while (true) {
        int fd = accept4(static_cast<int>(listen_fd), nullptr, nullptr, SOCK_CLOEXEC);
        if (fd >= 0) return lean_io_result_mk_ok(lean_box_uint32(static_cast<uint32_t>(fd)));
        if (errno != EINTR && errno != ECONNABORTED)
            return io_result_mk_error((sstream() << "build worker: accept failed: " << strerror(errno)).str());
    }
}

/* buildWorkerRecv (fd : UInt32) : IO (Array String)
   Returns the working directory of the client followed by its arguments. */
extern "C" LEAN_EXPORT obj_res lean_build_worker_recv(uint32_t fd) {
    uint32_t n;
    if (!read_u32(static_cast<int>(fd), n) || n > 100000)
        return io_result_mk_error("build worker: invalid request");
    object * arr = lean_alloc_array(0, n);
    for (uint32_t i = 0; i < n; i++) {
        std::string s;
        if (!read_str(static_cast<int>(fd), s)) {
            lean_dec(arr);
            return io_result_mk_error("build worker: truncated request");
        }
        arr = lean_array_push(arr, lean_mk_string_from_bytes(s.data(), s.size()));
    }
    return lean_io_result_mk_ok(arr);
}

/* buildWorkerSend (fd status exitCode : UInt32) (out err : @& ByteArray) : IO Unit
   Sends the response and closes the connection. */
extern "C" LEAN_EXPORT obj_res lean_build_worker_send(uint32_t fd, uint32_t status, uint32_t code, b_obj_arg out, b_obj_arg err) {
    int f = static_cast<int>(fd);
    bool ok = write_u32(f, status) && write_u32(f, code)
        && write_str(f, reinterpret_cast<char const *>(lean_sarray_cptr(out)), lean_sarray_size(out))
        && write_str(f, reinterpret_cast<char const *>(lean_sarray_cptr(err)), lean_sarray_size(err));
    close(f);
    (void)ok; // the client has gone away
    return lean_io_result_mk_ok(lean_box(0));
}
}
#else
namespace lean {
extern "C" LEAN_EXPORT obj_res lean_build_worker_listen(b_obj_arg) { return io_result_mk_error("build worker: unsupported platform"); }
extern "C" LEAN_EXPORT obj_res lean_build_worker_accept(uint32_t) { return io_result_mk_error("build worker: unsupported platform"); }
extern "C" LEAN_EXPORT obj_res lean_build_worker_recv(uint32_t) { return io_result_mk_error("build worker: unsupported platform"); }
extern "C" LEAN_EXPORT obj_res lean_build_worker_send(uint32_t, uint32_t, uint32_t, b_obj_arg, b_obj_arg) { return io_result_mk_error("build worker: unsupported platform"); }
}
#endif
