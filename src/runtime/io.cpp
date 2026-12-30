/*
Copyright (c) 2018 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Leonardo de Moura, Sebastian Ullrich
*/
#if defined(LEAN_WINDOWS)
#include <icu.h>
#include <windows.h>
#include <io.h>
#define NOMINMAX // prevent ntdef.h from defining min/max macros
#include <ntdef.h>
#include <bcrypt.h>
#elif defined(__APPLE__)
#include <mach-o/dyld.h>
#include <unistd.h>
#else
#if defined(LEAN_EMSCRIPTEN)
#include <emscripten.h>
#endif
// Linux include files
#include <unistd.h> // NOLINT
#include <sys/mman.h>
#include <sys/file.h>
#ifndef LEAN_EMSCRIPTEN
#include <sys/random.h>
#endif
#endif
#ifndef LEAN_WINDOWS
#include <csignal>
#endif
#include <dirent.h>
#include <fcntl.h>
#include <iostream>
#include <chrono>
#include <sstream>
#include <fstream>
#include <iomanip>
#include <string>
#include <cstdlib>
#include <cctype>
#include <cmath>
#include <sys/stat.h>
#include <uv.h>
#include "util/io.h"
#include "util/alloc.h"
#include "runtime/alloc.h"
#include "runtime/io.h"
#include "runtime/utf8.h"
#include "runtime/object.h"
#include "runtime/thread.h"
#include "runtime/allocprof.h"
#include "runtime/option_ref.h"
#include "runtime/uv/event_loop.h"

#ifdef _MSC_VER
#define S_ISDIR(mode) ((mode & _S_IFDIR) != 0)
#else
#include <dirent.h>
#endif

#ifndef LEAN_WINDOWS
#ifndef __APPLE__
#include <sys/syscall.h>
#include <linux/fs.h> // RENAME_NOREPLACE
#endif
#endif

#if defined(_MSC_VER)
#define LEAN_REQUEST_NOINLINE __declspec(noinline)
#else
#define LEAN_REQUEST_NOINLINE __attribute__((noinline))
#endif

namespace lean {

extern "C" LEAN_EXPORT void lean_io_result_show_error(b_obj_arg r) {
    object * err = io_result_get_error(r);
    inc(err);
    object * str = lean_io_error_to_string(err);
    std::cerr << "uncaught exception: " << string_cstr(str) << std::endl;
    dec_ref(str);
}

obj_res io_result_mk_error(char const * msg) {
    return io_result_mk_error(lean_mk_io_user_error(mk_string(msg)));
}

obj_res io_result_mk_error(std::string const & msg) {
    return io_result_mk_error(lean_mk_io_user_error(mk_string(msg)));
}

static bool g_initializing = true;
extern "C" LEAN_EXPORT void lean_io_mark_end_initialization() {
    g_initializing = false;
}
extern "C" LEAN_EXPORT uint8_t lean_io_initializing() {
    return g_initializing;
}

static obj_res mk_file_not_found_error(b_obj_arg fname) {
    inc(fname);
    int errnum = ENOENT;
    object * details = mk_string("");
    return io_result_mk_error(lean_mk_io_error_no_file_or_directory(fname, errnum, details));
}

static lean_external_class * g_io_handle_external_class = nullptr;

static void io_handle_finalizer(void * h) {
    // There is no sensible way to handle errors here; in particular, we should
    // not panic as finalizing a handle that already is in an invalid state
    // (broken pipe etc.) should work and not terminate the process. The same
    // decision was made for `std::fs::File` in the Rust stdlib.
    fclose(static_cast<FILE *>(h));
}

static void io_handle_foreach(void * /* mod */, b_obj_arg /* fn */) {
}

lean_object * io_wrap_handle(FILE *hfile) {
    return lean_alloc_external(g_io_handle_external_class, hfile);
}

extern "C" obj_res lean_stream_of_handle(obj_arg h);

static object * g_stream_stdin  = nullptr;
static object * g_stream_stdout = nullptr;
static object * g_stream_stderr = nullptr;
/* The stream that a thread set for itself, if any. A thread without one uses the default stream
   of the process at each use and keeps no reference to it, so that the default can be an object
   of a build worker request. */
MK_THREAD_LOCAL_GET(object_ref, get_stream_current_stdin,  box(0));
MK_THREAD_LOCAL_GET(object_ref, get_stream_current_stdout, box(0));
MK_THREAD_LOCAL_GET(object_ref, get_stream_current_stderr, box(0));

static obj_res get_stream(object_ref & x, object * def) {
    // `box(0)` stands for no stream
    object * r = lean_is_scalar(x.raw()) ? def : x.raw();
    lean_inc(r);
    return r;
}

static obj_res get_set_stream(object_ref & x, object * def, obj_arg h) {
    object * r = x.steal();
    if (lean_is_scalar(r)) {
        r = def;
        lean_inc(r);
    }
    if (h == def) {
        lean_dec(h);
    } else {
        x = object_ref(h);
    }
    return r;
}

/* getStdin : BaseIO FS.Stream */
extern "C" LEAN_EXPORT obj_res lean_get_stdin() {
    return get_stream(get_stream_current_stdin(), g_stream_stdin);
}

/* getStdout : BaseIO FS.Stream */
extern "C" LEAN_EXPORT obj_res lean_get_stdout() {
    return get_stream(get_stream_current_stdout(), g_stream_stdout);
}

/* getStderr : BaseIO FS.Stream */
extern "C" LEAN_EXPORT obj_res lean_get_stderr() {
    return get_stream(get_stream_current_stderr(), g_stream_stderr);
}

/* PROTOTYPE (build workers). setDefaultStdout, setDefaultStderr : FS.Stream -> BaseIO FS.Stream

   Replaces the stream that a thread writes to when it did not set one of its own, and returns
   the previous one. A `lean` process writes the output of all its threads to its standard
   streams; a build worker collects the output of a request in buffers, and the tasks of the
   request run on threads that start with these defaults. */
extern "C" LEAN_EXPORT obj_res lean_get_set_default_stdout(obj_arg h) {
    lean_mark_mt(h);
    object * r = g_stream_stdout;
    g_stream_stdout = h;
    return r;
}

extern "C" LEAN_EXPORT obj_res lean_get_set_default_stderr(obj_arg h) {
    lean_mark_mt(h);
    object * r = g_stream_stderr;
    g_stream_stderr = h;
    return r;
}

/* setStdin  : FS.Stream -> BaseIO FS.Stream */
extern "C" LEAN_EXPORT obj_res lean_get_set_stdin(obj_arg h) {
    return get_set_stream(get_stream_current_stdin(), g_stream_stdin, h);
}

/* setStdout  : FS.Stream -> BaseIO FS.Stream */
extern "C" LEAN_EXPORT obj_res lean_get_set_stdout(obj_arg h) {
    return get_set_stream(get_stream_current_stdout(), g_stream_stdout, h);
}

/* setStderr  : FS.Stream -> BaseIO FS.Stream */
extern "C" LEAN_EXPORT obj_res lean_get_set_stderr(obj_arg h) {
    return get_set_stream(get_stream_current_stderr(), g_stream_stderr, h);
}

/* Sets the stdin and stdout streams that threads start with. Threads read these when they first use
   their own stdin or stdout stream, so this must be called before other threads can do so. */
extern "C" LEAN_EXPORT obj_res lean_set_default_stdin_stdout(obj_arg in, obj_arg out) {
    mark_persistent(in);
    mark_persistent(out);
    g_stream_stdin  = in;
    g_stream_stdout = out;
    return box(0);
}

static FILE * io_get_handle(lean_object * hfile) {
    return static_cast<FILE *>(lean_get_external_data(hfile));
}

/* Translates a CRT `errno` value into the corresponding libuv error code.
   (`uv_translate_sys_error` is unsuitable for this: on Windows it expects Win32 system error
   codes, not CRT `errno` values.) `errno` values libuv cannot represent are translated to the
   closest libuv error code; unrecognized values are negated, which `decode_uv_error_impl`
   treats as an unknown error. */
static int lean_crt_to_uv_err(int err) {
    switch (err) {
    case E2BIG:           return UV_E2BIG;
    case EACCES:          return UV_EACCES;
    case EADDRINUSE:      return UV_EADDRINUSE;
    case EADDRNOTAVAIL:   return UV_EADDRNOTAVAIL;
    case EAFNOSUPPORT:    return UV_EAFNOSUPPORT;
    case EAGAIN:          return UV_EAGAIN;
    case EBADF:           return UV_EBADF;
    case EBUSY:           return UV_EBUSY;
    case ECONNABORTED:    return UV_ECONNABORTED;
    case ECONNREFUSED:    return UV_ECONNREFUSED;
    case ECONNRESET:      return UV_ECONNRESET;
    case EDESTADDRREQ:    return UV_EDESTADDRREQ;
    case EEXIST:          return UV_EEXIST;
    case EFAULT:          return UV_EFAULT;
    case EFBIG:           return UV_EFBIG;
    case EHOSTUNREACH:    return UV_EHOSTUNREACH;
    case EILSEQ:          return UV_EILSEQ;
    case EINTR:           return UV_EINTR;
    case EINVAL:          return UV_EINVAL;
    case EIO:             return UV_EIO;
    case EISCONN:         return UV_EISCONN;
    case EISDIR:          return UV_EISDIR;
    case ELOOP:           return UV_ELOOP;
    case EMFILE:          return UV_EMFILE;
    case EMLINK:          return UV_EMLINK;
    case EMSGSIZE:        return UV_EMSGSIZE;
    case ENAMETOOLONG:    return UV_ENAMETOOLONG;
    case ENETDOWN:        return UV_ENETDOWN;
    case ENETUNREACH:     return UV_ENETUNREACH;
    case ENFILE:          return UV_ENFILE;
    case ENOBUFS:         return UV_ENOBUFS;
    case ENODEV:          return UV_ENODEV;
    case ENOENT:          return UV_ENOENT;
    case ENOMEM:          return UV_ENOMEM;
    case ENOPROTOOPT:     return UV_ENOPROTOOPT;
    case ENOSPC:          return UV_ENOSPC;
    case ENOSYS:          return UV_ENOSYS;
    case ENOTCONN:        return UV_ENOTCONN;
    case ENOTDIR:         return UV_ENOTDIR;
    case ENOTEMPTY:       return UV_ENOTEMPTY;
    case ENOTSOCK:        return UV_ENOTSOCK;
    case ENOTTY:          return UV_ENOTTY;
    case ENXIO:           return UV_ENXIO;
    case EOPNOTSUPP:      return UV_ENOTSUP;
    case EPERM:           return UV_EPERM;
    case EPIPE:           return UV_EPIPE;
    case EPROTO:          return UV_EPROTO;
    case EPROTONOSUPPORT: return UV_EPROTONOSUPPORT;
    case EPROTOTYPE:      return UV_EPROTOTYPE;
    case ERANGE:          return UV_ERANGE;
    case EROFS:           return UV_EROFS;
    case ESPIPE:          return UV_ESPIPE;
    case ESRCH:           return UV_ESRCH;
    case ETIMEDOUT:       return UV_ETIMEDOUT;
    case ETXTBSY:         return UV_ETXTBSY;
    case EXDEV:           return UV_EXDEV;
#if UV_VERSION_HEX >= 0x012D00 /* libuv maps ENODATA since 1.45.0 */
    case ENODATA:         return UV_ENODATA;
    case ENOMSG:          return UV_ENODATA;
#else
    case ENODATA:         return UV_ENXIO;
    case ENOMSG:          return UV_ENXIO;
#endif
#if UV_VERSION_HEX >= 0x013200 /* libuv maps ENOEXEC since 1.50.0 */
    case ENOEXEC:         return UV_ENOEXEC;
#else
    case ENOEXEC:         return UV_EINVAL;
#endif
    /* approximations for `errno` values libuv cannot represent */
    case EBADMSG:         return UV_EPROTO;
    case ECHILD:          return UV_ESRCH;
    case EDEADLK:         return UV_EBUSY;
    case EDOM:            return UV_EINVAL;
    case EIDRM:           return UV_EPIPE;
    case EINPROGRESS:     return UV_EISCONN;
    case ENETRESET:       return UV_ECONNRESET;
    case ENOLCK:          return UV_EAGAIN;
    case ENOLINK:         return UV_ECONNRESET;
    case ENOSR:           return UV_ENOBUFS;
    case ENOSTR:          return UV_EINVAL;
    case ETIME:           return UV_ETIMEDOUT;
    default:              return -err;
    }
}

/* `errnum` is the libuv error code used for classification and the error message; `posix_errnum`
   is the `errno`-style value stored in the resulting `IO.Error`. */
static obj_res decode_uv_error_impl(int errnum, int posix_errnum, b_lean_obj_arg fname) {
    object * details = mk_string(uv_strerror(errnum));
    switch (errnum) {
    /* `interrupted` and `noFileOrDirectory` require a file name; callers without one get "". */
    case UV_EINTR:
        if (fname == nullptr) {
            return lean_mk_io_error_interrupted(mk_string(""), posix_errnum, details);
        }
        inc_ref(fname);
        return lean_mk_io_error_interrupted(fname, posix_errnum, details);
    /* LibUV does not map EDOM and ENOSTR as of version 1.52.1 */
    case UV_ELOOP: case UV_ENAMETOOLONG: case UV_EDESTADDRREQ:
    case UV_EBADF: case UV_EINVAL: case UV_EILSEQ:
    case UV_ENOTCONN: case UV_ENOTSOCK:
#if UV_VERSION_HEX >= 0x013200 /* libuv maps ENOEXEC since 1.50.0 */
    case UV_ENOEXEC:
#endif
        if (fname == nullptr) {
            return lean_mk_io_error_invalid_argument(posix_errnum, details);
        } else {
            inc_ref(fname);
            return lean_mk_io_error_invalid_argument_file(fname, posix_errnum, details);
        }
    case UV_ENOENT:
        if (fname == nullptr) {
            return lean_mk_io_error_no_file_or_directory(mk_string(""), posix_errnum, details);
        }
        inc_ref(fname);
        return lean_mk_io_error_no_file_or_directory(fname, posix_errnum, details);
    case UV_EACCES: case UV_EROFS: case UV_ECONNABORTED: case UV_EFBIG:
    case UV_EPERM:
        if (fname == nullptr) {
            return lean_mk_io_error_permission_denied(posix_errnum, details);
        } else {
            inc_ref(fname);
            return lean_mk_io_error_permission_denied_file(fname, posix_errnum, details);
        }
    /* LibUV does not map ENOLCK and ENOSR as of version 1.52.1 */
    case UV_EMFILE: case UV_ENFILE: case UV_ENOSPC:
    case UV_E2BIG:  case UV_EAGAIN: case UV_EMLINK:
    case UV_EMSGSIZE: case UV_ENOBUFS:
    case UV_ENOMEM:
        if (fname == nullptr) {
            return lean_mk_io_error_resource_exhausted(posix_errnum, details);
        } else {
            inc_ref(fname);
            return lean_mk_io_error_resource_exhausted_file(fname, posix_errnum, details);
        }
    /* LibUV does not map EBADMSG as of version 1.52.1 */
    case UV_EISDIR: case UV_ENOTDIR:
        if (fname == nullptr) {
            return lean_mk_io_error_inappropriate_type(posix_errnum, details);
        } else {
            inc_ref(fname);
            return lean_mk_io_error_inappropriate_type_file(fname, posix_errnum, details);
        }
    /* LibUV does not map ECHILD as of version 1.52.1 */
    case UV_ENXIO: case UV_EHOSTUNREACH: case UV_ENETUNREACH:
    case UV_ECONNREFUSED:
#if UV_VERSION_HEX >= 0x012D00 /* libuv maps ENODATA since 1.45.0 */
    case UV_ENODATA:
#endif
    case UV_ESRCH:
        if (fname == nullptr) {
            return lean_mk_io_error_no_such_thing(posix_errnum, details);
        } else {
            inc_ref(fname);
            return lean_mk_io_error_no_such_thing_file(fname, posix_errnum, details);
        }
    /* LibUV does not map EINPROGRESS as of version 1.52.1 */
    case UV_EEXIST: case UV_EISCONN:
        if (fname == nullptr) {
            return lean_mk_io_error_already_exists(posix_errnum, details);
        } else {
            inc_ref(fname);
            return lean_mk_io_error_already_exists_file(fname, posix_errnum, details);
        }
    case UV_EIO:
        lean_assert(fname == nullptr);
        return lean_mk_io_error_hardware_fault(posix_errnum, details);
    case UV_ENOTEMPTY:
        lean_assert(fname == nullptr);
        return lean_mk_io_error_unsatisfied_constraints(posix_errnum, details);
    case UV_ENOTTY:
        lean_assert(fname == nullptr);
        return lean_mk_io_error_illegal_operation(posix_errnum, details);
    /* LibUV does not map EIDRM, ENETRESET and ENOLINK as of version 1.52.1 */
    case UV_ECONNRESET: case UV_ENETDOWN:
    case UV_EPIPE:
        lean_assert(fname == nullptr);
        return lean_mk_io_error_resource_vanished(posix_errnum, details);
    case UV_EPROTO: case UV_EPROTONOSUPPORT: case UV_EPROTOTYPE:
        lean_assert(fname == nullptr);
        return lean_mk_io_error_protocol_error(posix_errnum, details);
    /* LibUV does not map ETIME as of version 1.52.1 */
    case UV_ETIMEDOUT:
        lean_assert(fname == nullptr);
        return lean_mk_io_error_time_expired(posix_errnum, details);
    /* LibUV does not map EDEADLK as of version 1.52.1 */
    case UV_EADDRINUSE: case UV_EBUSY: case UV_ETXTBSY:
        lean_assert(fname == nullptr);
        return lean_mk_io_error_resource_busy(posix_errnum, details);
    case UV_EADDRNOTAVAIL: case UV_EAFNOSUPPORT: case UV_ENODEV:
    case UV_ENOPROTOOPT: case UV_ENOSYS: case UV_ENOTSUP:
    case UV_ERANGE: case UV_ESPIPE: case UV_EXDEV:
        lean_assert(fname == nullptr);
        return lean_mk_io_error_unsupported_operation(posix_errnum, details);
    case UV_EFAULT:
    default:
        lean_assert(fname == nullptr);
        return lean_mk_io_error_other_error(posix_errnum, details);
    }
}

extern "C" LEAN_EXPORT obj_res lean_decode_io_error(int errnum, b_lean_obj_arg fname) {
    return decode_uv_error_impl(lean_crt_to_uv_err(errnum), errnum, fname);
}

extern "C" LEAN_EXPORT obj_res lean_decode_uv_error(int errnum, b_lean_obj_arg fname) {
    if (errnum == LEAN_UV_ESTOPPED) {
        return lean_mk_io_error_other_error(-errnum, mk_string("operation canceled, the program is finishing"));
    }
    /* On Unix libuv error codes are negated `errno` values, so this approximately reconstructs
       the value C library calls would report. */
    return decode_uv_error_impl(errnum, -errnum, fname);
}

bool string_has_nul(b_obj_arg str) {
    return strlen(string_cstr(str)) != lean_string_size(str) - 1;
}

// Used for when you try to convert a string with NUL bytes into a C string
obj_res mk_embedded_nul_error(b_obj_arg str) {
    lean_inc(str);
    return io_result_mk_error(lean_mk_io_error_invalid_argument_file(str, EINVAL, mk_string("string contains NUL bytes")));
}

/* IO.setAccessRights (filename : @& String) (mode : UInt32) : IO Unit */
extern "C" LEAN_EXPORT obj_res lean_chmod (b_obj_arg filename, uint32_t mode) {
    const char* fname = string_cstr(filename);
    if (strlen(fname) != lean_string_size(filename) - 1) {
        return mk_embedded_nul_error(filename);
    }
    if (!chmod(fname, mode)) {
        return io_result_mk_ok(box(0));
    } else {
        return io_result_mk_error(decode_io_error(errno, filename));
    }
}

/* Handle.mk (filename : @& String) (mode : FS.Mode) : IO Handle */
extern "C" LEAN_EXPORT obj_res lean_io_prim_handle_mk(b_obj_arg filename, uint8 mode) {
    int flags = 0;
#ifdef LEAN_WINDOWS
    // do not translate line endings
    flags |= O_BINARY;
    // do not inherit across process creation
    flags |= O_NOINHERIT;
#else
    // do not inherit across process creation
    flags |= O_CLOEXEC;
#endif
    switch (mode) {
    case 0: flags |= O_RDONLY; break;  // read
    case 1: flags |= O_WRONLY | O_CREAT | O_TRUNC; break;  // write
    case 2: flags |= O_WRONLY | O_CREAT | O_TRUNC | O_EXCL; break;  // writeNew
    case 3: flags |= O_RDWR; break;  // readWrite
    case 4: flags |= O_WRONLY | O_CREAT | O_APPEND; break;  // append
    }
    const char* fname = string_cstr(filename);
    if (strlen(fname) != lean_string_size(filename) - 1) {
        return mk_embedded_nul_error(filename);
    }
    int fd = open(fname, flags, 0666);
    if (fd == -1) {
        return io_result_mk_error(decode_io_error(errno, filename));
    }
    char const * fp_mode;
    switch (mode) {
    case 0: fp_mode = "r"; break;  // read
    case 1: fp_mode = "w"; break;  // write
    case 2: fp_mode = "w"; break;  // writeNew
    case 3: fp_mode = "r+"; break;  // readWrite
    case 4: fp_mode = "a"; break;  // append
    }
    FILE * fp = fdopen(fd, fp_mode);
    if (!fp) {
        int errnum = errno;
        close(fd);
        return io_result_mk_error(decode_io_error(errnum, filename));
    } else {
        return io_result_mk_ok(io_wrap_handle(fp));
    }
}

#ifdef LEAN_WINDOWS

static inline HANDLE win_handle(FILE * fp) {
    return (HANDLE)_get_osfhandle(_fileno(fp));
}

/* Handle.lock : (@& Handle) → (exclusive : Bool) → IO Unit */
extern "C" LEAN_EXPORT obj_res lean_io_prim_handle_lock(b_obj_arg h, uint8_t x) {
    OVERLAPPED o = {0};
    HANDLE wh = win_handle(io_get_handle(h));
    DWORD flags = x ? LOCKFILE_EXCLUSIVE_LOCK : 0;
    if (LockFileEx(wh, flags, 0, MAXDWORD, MAXDWORD, &o)) {
        return io_result_mk_ok(box(0));
    } else {
        return io_result_mk_error((sstream() << GetLastError()).str());
    }
}

/* Handle.tryLock : (@& Handle) → (exclusive : Bool) → IO Bool */
extern "C" LEAN_EXPORT obj_res lean_io_prim_handle_try_lock(b_obj_arg h, uint8_t x) {
    OVERLAPPED o = {0};
    HANDLE wh = win_handle(io_get_handle(h));
    DWORD flags = (x ? LOCKFILE_EXCLUSIVE_LOCK : 0) | LOCKFILE_FAIL_IMMEDIATELY;
    if (LockFileEx(wh, flags, 0, MAXDWORD, MAXDWORD, &o)) {
        return io_result_mk_ok(box(1));
    } else {
        if (GetLastError() == ERROR_LOCK_VIOLATION) {
            return io_result_mk_ok(box(0));
        } else {
            return io_result_mk_error((sstream() << GetLastError()).str());
        }
    }
}

/* Handle.unlock : (@& Handle) → IO Unit */
extern "C" LEAN_EXPORT obj_res lean_io_prim_handle_unlock(b_obj_arg h) {
    OVERLAPPED o = {0};
    HANDLE wh = win_handle(io_get_handle(h));
    if (UnlockFileEx(wh, 0, MAXDWORD, MAXDWORD, &o)) {
        return io_result_mk_ok(box(0));
    } else {
        if (GetLastError() == ERROR_NOT_LOCKED) {
            // For consistency with Unix
            return io_result_mk_ok(box(0));
        } else {
            return io_result_mk_error((sstream() << GetLastError()).str());
        }
    }
}

#else

/* Handle.lock : (@& Handle) → (exclusive : Bool) → IO Unit */
extern "C" LEAN_EXPORT obj_res lean_io_prim_handle_lock(b_obj_arg h, uint8_t x) {
    FILE * fp = io_get_handle(h);
    if (!flock(fileno(fp), x ? LOCK_EX : LOCK_SH)) {
        return io_result_mk_ok(box(0));
    } else {
        return io_result_mk_error(decode_io_error(errno, nullptr));
    }
}

/* Handle.tryLock : (@& Handle) → (exclusive : Bool) → IO Bool */
extern "C" LEAN_EXPORT obj_res lean_io_prim_handle_try_lock(b_obj_arg h, uint8_t x) {
    FILE * fp = io_get_handle(h);
    if (!flock(fileno(fp), (x ? LOCK_EX : LOCK_SH) | LOCK_NB)) {
        return io_result_mk_ok(box(1));
    } else {
        if (errno == EWOULDBLOCK) {
            return io_result_mk_ok(box(0));
        } else {
            return io_result_mk_error(decode_io_error(errno, nullptr));
        }
    }
}

/* Handle.unlock : (@& Handle) → IO Unit */
extern "C" LEAN_EXPORT obj_res lean_io_prim_handle_unlock(b_obj_arg h) {
    FILE * fp = io_get_handle(h);
    if (!flock(fileno(fp), LOCK_UN)) {
        return io_result_mk_ok(box(0));
    } else {
        return io_result_mk_error(decode_io_error(errno, nullptr));
    }
}

#endif

/* Handle.isTty : (@& Handle) → BaseIO Bool */
extern "C" LEAN_EXPORT uint8_t lean_io_prim_handle_is_tty(b_obj_arg h) {
    FILE * fp = io_get_handle(h);
#ifdef LEAN_WINDOWS
    /*
    On Windows, there are two approaches for detecting a console.
    1)  _isatty(_fileno(fp)) != 0
        This checks whether the file descriptor is a *character device*,
        not just a terminal (unlike Unix's isatty). Thus, it produces a false
        positive in some edge cases (such as NUL).
        https://stackoverflow.com/q/3648711
    2)  GetConsoleMode(win_handle(fp), &mode) != 0
        Errors if the handle is not a console. Unfortunately, this produces
        a false negative for a terminal emulator like MSYS/Cygwin's Mintty,
        which is not implemented as a Windows-recognized console on
        old Windows versions (e.g., pre-Windows 10, pre-ConPTY).
        https://github.com/msys2/MINGW-packages/issues/14087
    We choose to use GetConsoleMode as that seems like the more modern approach,
    and Lean does not support pre-Windows 10.
    */
    DWORD mode;
    return GetConsoleMode(win_handle(fp), &mode) != 0;
#else
    // We ignore errors for consistency with Windows.
    return isatty(fileno(fp));
#endif
}

/* Handle.flush : (@& Handle) → IO Unit */
extern "C" LEAN_EXPORT obj_res lean_io_prim_handle_flush(b_obj_arg h) {
    FILE * fp = io_get_handle(h);
    if (!std::fflush(fp)) {
        return io_result_mk_ok(box(0));
    } else {
        return io_result_mk_error(decode_io_error(errno, nullptr));
    }
}

/* Handle.rewind : (@& Handle) → IO Unit */
extern "C" LEAN_EXPORT obj_res lean_io_prim_handle_rewind(b_obj_arg h) {
    FILE * fp = io_get_handle(h);
    if (!std::fseek(fp, 0, SEEK_SET)) {
        return io_result_mk_ok(box(0));
    } else {
        return io_result_mk_error(decode_io_error(errno, nullptr));
    }
}

/* Handle.truncate : (@& Handle) → IO Unit */
extern "C" LEAN_EXPORT obj_res lean_io_prim_handle_truncate(b_obj_arg h) {
    FILE * fp = io_get_handle(h);
#ifdef LEAN_WINDOWS
    if (!_chsize_s(_fileno(fp), _ftelli64(fp))) {
#else
    if (!ftruncate(fileno(fp), ftello(fp))) {
#endif
        return io_result_mk_ok(box(0));
    } else {
        return io_result_mk_error(decode_io_error(errno, nullptr));
    }
}

/* Handle.read : (@& Handle) → USize → IO ByteArray */
extern "C" LEAN_EXPORT obj_res lean_io_prim_handle_read(b_obj_arg h, usize nbytes) {
    FILE * fp = io_get_handle(h);
    if (lean_alloc_sarray_would_overflow(1, nbytes)) {
        return io_result_mk_error(decode_io_error(ENOMEM, NULL));
    }
    obj_res res = lean_alloc_sarray(1, 0, nbytes);
    if (nbytes == 0) {
        // std::fread doesn't handle 0 reads well, see https://github.com/leanprover/lean4/issues/12138
        return io_result_mk_ok(res);
    }
    usize n = std::fread(lean_sarray_cptr(res), 1, nbytes, fp);
    if (n > 0) {
        lean_sarray_set_size(res, n);
        return io_result_mk_ok(res);
    } else if (feof(fp)) {
        clearerr(fp);
        lean_sarray_set_size(res, n);
        return io_result_mk_ok(res);
    } else {
        dec_ref(res);
        return io_result_mk_error(decode_io_error(errno, nullptr));
    }
}

/* Handle.write : (@& Handle) → (@& ByteArray) → IO Unit */
extern "C" LEAN_EXPORT obj_res lean_io_prim_handle_write(b_obj_arg h, b_obj_arg buf) {
    FILE * fp = io_get_handle(h);
    usize n = lean_sarray_size(buf);
    usize m = std::fwrite(lean_sarray_cptr(buf), 1, n, fp);
    if (m == n) {
        return io_result_mk_ok(box(0));
    } else {
        return io_result_mk_error(decode_io_error(errno, nullptr));
    }
}

#if defined(LEAN_WINDOWS)

#define LEAN_IO_LOCK_FILE(fp) _lock_file(fp)
#define LEAN_IO_UNLOCK_FILE(fp) _unlock_file(fp)
#define LEAN_IO_GETC_UNLOCKED(fp) _fgetc_nolock(fp)

#else

#define LEAN_IO_LOCK_FILE(fp) flockfile(fp)
#define LEAN_IO_UNLOCK_FILE(fp) funlockfile(fp)
#define LEAN_IO_GETC_UNLOCKED(fp) getc_unlocked(fp)

#endif

/* Handle.getLine : (@& Handle) → IO Unit */
extern "C" LEAN_EXPORT obj_res lean_io_prim_handle_get_line(b_obj_arg h) {
    FILE * fp = io_get_handle(h);

    std::string result;
    int c; // Note: int, not char, required to handle EOF
    LEAN_IO_LOCK_FILE(fp);
    while ((c = LEAN_IO_GETC_UNLOCKED(fp)) != EOF) {
        result.push_back(c);
        if (c == '\n') {
            break;
        }
    }
    LEAN_IO_UNLOCK_FILE(fp);

    if (std::ferror(fp)) {
        return io_result_mk_error(decode_io_error(errno, nullptr));
    } else if (std::feof(fp)) {
        clearerr(fp);
        return io_result_mk_ok(mk_string(result));
    } else {
        obj_res ret = io_result_mk_ok(mk_string(result));
        return ret;
    }
}

/* Handle.putStr : (@& Handle) → (@& String) → IO Unit */
extern "C" LEAN_EXPORT obj_res lean_io_prim_handle_put_str(b_obj_arg h, b_obj_arg s) {
    FILE * fp = io_get_handle(h);
    usize n = lean_string_size(s) - 1; // - 1 to ignore the terminal NULL byte.
    usize m = std::fwrite(lean_string_cstr(s), 1, n, fp);
    if (m == n) {
        return io_result_mk_ok(box(0));
    } else {
        return io_result_mk_error(decode_io_error(errno, nullptr));
    }
}

/* Std.Time.Timestamp.now : IO Timestamp */
extern "C" LEAN_EXPORT obj_res lean_get_current_time() {
    using namespace std::chrono;

    std::chrono::system_clock::time_point now = std::chrono::system_clock::now();
    long long timestamp = std::chrono::duration_cast<std::chrono::nanoseconds>(now.time_since_epoch()).count();

    long long secs = timestamp / 1000000000;
    long long nano = timestamp % 1000000000;

    lean_object *lean_ts = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(lean_ts, 0, lean_int64_to_int(secs));
    lean_ctor_set(lean_ts, 1, lean_int64_to_int(nano));

    return lean_io_result_mk_ok(lean_ts);
}

/* Std.Time.Database.Windows.getNextTransition : @&String -> Int64 -> Bool -> IO (Option (Int64 × TimeZone)) */
extern "C" LEAN_EXPORT obj_res lean_windows_get_next_transition(b_obj_arg timezone_str, uint64_t tm_obj, uint8 default_time) {
#if defined(LEAN_WINDOWS)
    UErrorCode status = U_ZERO_ERROR;
    const char* dst_name_id = lean_string_cstr(timezone_str);

    UChar tzID[256];
    u_strFromUTF8(tzID, sizeof(tzID) / sizeof(tzID[0]), NULL, dst_name_id, lean_string_size(timezone_str) - 1, &status);

    if (U_FAILURE(status)) {
        return lean_io_result_mk_error(lean_mk_io_error_invalid_argument(EINVAL, mk_string("failed to read identifier")));
    }

    UCalendar *cal = ucal_open(tzID, -1, NULL, UCAL_GREGORIAN, &status);

    if (U_FAILURE(status)) {
        ucal_close(cal);
        return lean_io_result_mk_error(lean_mk_io_error_invalid_argument(EINVAL, mk_string("failed to open calendar")));
    }

    int64_t tm = 0;

    if (!default_time) {
        int64_t timestamp_secs = (int64_t)tm_obj;

        ucal_setMillis(cal, timestamp_secs * 1000, &status);
        if (U_FAILURE(status)) {
            ucal_close(cal);
            return lean_io_result_mk_error(lean_mk_io_error_invalid_argument(EINVAL, mk_string("failed to set calendar time")));
        }

        UDate nextTransition;
        if (!ucal_getTimeZoneTransitionDate(cal, UCAL_TZ_TRANSITION_NEXT, &nextTransition, &status)) {
            ucal_close(cal);
            return io_result_mk_ok(mk_option_none());
        }

        if (U_FAILURE(status)) {
            ucal_close(cal);
            return lean_io_result_mk_error(lean_mk_io_error_invalid_argument(EINVAL, mk_string("failed to get next transition")));
        }

        // Round up to whole seconds: Windows models midnight transitions as 23:59:59.999 on the
        // preceding day, and truncation would move such transitions a full second early.
        tm = (int64_t)std::ceil(nextTransition / 1000.0);
    }

    int32_t dst_offset = ucal_get(cal, UCAL_DST_OFFSET, &status);

    if (U_FAILURE(status)) {
        ucal_close(cal);
        return lean_io_result_mk_error(lean_mk_io_error_invalid_argument(EINVAL, mk_string("failed to get dst_offset")));
    }

    int is_dst = dst_offset != 0;

    int32_t tzIDLength = ucal_getTimeZoneDisplayName(cal, is_dst ? UCAL_DST : UCAL_STANDARD, "en_US", tzID, 32, &status);

    if (U_FAILURE(status)) {
        ucal_close(cal);
        return lean_io_result_mk_error(lean_mk_io_error_invalid_argument(EINVAL, mk_string("failed to timezone identifier")));
    }

    char dst_name[256];
    int32_t dst_name_len;
    u_strToUTF8(dst_name, sizeof(dst_name), &dst_name_len, tzID, tzIDLength, &status);

    if (U_FAILURE(status)) {
        ucal_close(cal);
        return lean_io_result_mk_error(lean_mk_io_error_invalid_argument(EINVAL, mk_string("failed to convert DST name to UTF-8")));
    }

    UChar display_name[32];
    int32_t display_name_len = ucal_getTimeZoneDisplayName(cal, is_dst ? UCAL_SHORT_DST : UCAL_SHORT_STANDARD, "en_US", display_name, 32, &status);

    if (U_FAILURE(status)) {
        ucal_close(cal);
        return lean_io_result_mk_error(lean_mk_io_error_invalid_argument(EINVAL, mk_string("failed to read abbreaviation")));
    }

    char display_name_str[256];
    int32_t display_name_str_len;
    u_strToUTF8(display_name_str, sizeof(display_name_str), &display_name_str_len, display_name, display_name_len, &status);

    if (U_FAILURE(status)) {
        ucal_close(cal);
        return lean_io_result_mk_error(lean_mk_io_error_invalid_argument(EINVAL, mk_string("failed to get abbreviation to cstr")));
    }

    int32_t zone_offset = ucal_get(cal, UCAL_ZONE_OFFSET, &status);
    zone_offset += dst_offset;

    if (U_FAILURE(status)) {
        ucal_close(cal);
        return lean_io_result_mk_error(lean_mk_io_error_invalid_argument(EINVAL, mk_string("failed to get zone_offset")));
    }

    ucal_close(cal);

    int offset_seconds = zone_offset / 1000;

    lean_object *lean_tz = lean_alloc_ctor(0, 3, 1);
    lean_ctor_set(lean_tz, 0, lean_int_to_int(offset_seconds));
    lean_ctor_set(lean_tz, 1, lean_mk_string_from_bytes_unchecked(dst_name, dst_name_len));
    lean_ctor_set(lean_tz, 2, lean_mk_string_from_bytes_unchecked(display_name_str, display_name_str_len));
    lean_ctor_set_uint8(lean_tz, sizeof(void*)*3, is_dst);

    lean_object *lean_pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(lean_pair, 0, lean_box_uint64((uint64_t)tm));
    lean_ctor_set(lean_pair, 1, lean_tz);

    return lean_io_result_mk_ok(mk_option_some(lean_pair));
#else
    return lean_io_result_mk_error(lean_mk_io_error_invalid_argument(EINVAL, mk_string("failed to get timezone, its windows only.")));
#endif
}

/* Std.Time.Database.Windows.getLocalTimeZoneIdentifierAt : Int64 → IO String */
extern "C" LEAN_EXPORT obj_res lean_get_windows_local_timezone_id_at(uint64_t tm_obj) {
#if defined(LEAN_WINDOWS)
    UErrorCode status = U_ZERO_ERROR;
    UCalendar* cal = ucal_open(NULL, -1, NULL, UCAL_GREGORIAN, &status);

    if (U_FAILURE(status)) {
        return lean_io_result_mk_error(lean_mk_io_error_invalid_argument(EINVAL, mk_string("failed to open calendar")));
    }

    int64_t timestamp_secs = (int64_t)tm_obj;
    ucal_setMillis(cal, timestamp_secs * 1000, &status);

    if (U_FAILURE(status)) {
        ucal_close(cal);
        return lean_io_result_mk_error(lean_mk_io_error_invalid_argument(EINVAL, mk_string("failed to set calendar time")));
    }

    UChar tzId[256];
    int32_t tzIdLength = ucal_getTimeZoneID(cal, tzId, sizeof(tzId) / sizeof(tzId[0]), &status);
    ucal_close(cal);

    if (U_FAILURE(status)) {
        return lean_io_result_mk_error(lean_mk_io_error_invalid_argument(EINVAL, mk_string("failed to get timezone ID")));
    }

    char tzIdStr[256];
    u_strToUTF8(tzIdStr, sizeof(tzIdStr), NULL, tzId, tzIdLength, &status);

    if (U_FAILURE(status)) {
        return lean_io_result_mk_error(lean_mk_io_error_invalid_argument(EINVAL, mk_string("failed to convert timezone ID to UTF-8")));
    }

    return lean_io_result_mk_ok(lean_mk_ascii_string_unchecked(tzIdStr));
#else
    return lean_io_result_mk_error(lean_mk_io_error_invalid_argument(EINVAL, mk_string("timezone retrieval is Windows-only")));
#endif
}

/* monoMsNow : BaseIO Nat */
extern "C" LEAN_EXPORT obj_res lean_io_mono_ms_now() {
    static_assert(sizeof(std::chrono::milliseconds::rep) <= sizeof(uint64), "size of std::chrono::nanoseconds::rep may not exceed 64");
    auto now = std::chrono::steady_clock::now();
    auto tm = std::chrono::duration_cast<std::chrono::milliseconds>(now.time_since_epoch());
    return uint64_to_nat(tm.count());
}

/* monoNanosNow : BaseIO Nat */
extern "C" LEAN_EXPORT obj_res lean_io_mono_nanos_now() {
    static_assert(sizeof(std::chrono::nanoseconds::rep) <= sizeof(uint64), "size of std::chrono::nanoseconds::rep may not exceed 64");
    auto now = std::chrono::steady_clock::now();
    auto tm = std::chrono::duration_cast<std::chrono::nanoseconds>(now.time_since_epoch());
    return uint64_to_nat(tm.count());
}

/* getRandomBytes (nBytes : USize) : IO ByteArray */
extern "C" LEAN_EXPORT obj_res lean_io_get_random_bytes (size_t nbytes) {
    // Adapted from https://github.com/rust-random/getrandom/blob/30308ae845b0bf3839e5a92120559eaf56048c28/src/

    if (nbytes == 0) return io_result_mk_ok(lean_alloc_sarray(1, 0, 0));

    if (lean_alloc_sarray_would_overflow(1, nbytes)) {
        return io_result_mk_error(decode_io_error(ENOMEM, NULL));
    }

#if !defined(LEAN_WINDOWS)
    int fd_urandom = open("/dev/urandom", O_RDONLY | O_CLOEXEC);
    if (fd_urandom < 0) {
        int errnum = errno;
        object * fname = lean_mk_ascii_string_unchecked("/dev/urandom");
        obj_res ret = io_result_mk_error(decode_io_error(errnum, fname));
        dec_ref(fname);
        return ret;
    }
#endif
    obj_res res = lean_alloc_sarray(1, 0, nbytes);
    size_t remain = nbytes;
    uint8_t *dst = lean_sarray_cptr(res);

    while (remain > 0) {
#if defined(LEAN_WINDOWS)
        // Prevent ULONG (32-bit) overflow
        size_t read_sz = std::min(remain, static_cast<size_t>(std::numeric_limits<uint32_t>::max()));
        NTSTATUS status = BCryptGenRandom(
            NULL,
            dst,
            static_cast<ULONG>(read_sz),
            BCRYPT_USE_SYSTEM_PREFERRED_RNG
        );
        if (!NT_SUCCESS(status)) {
            dec_ref(res);
            return io_result_mk_error("BCryptGenRandom failed");
        }
        remain -= read_sz;
        dst += read_sz;
#else
    #if defined(LEAN_EMSCRIPTEN)
        // `Crypto.getRandomValues` documents `dest` should be at most 65536 bytes.
        size_t read_sz = std::min(remain, static_cast<size_t>(65536));
    #else
        size_t read_sz = remain;
    #endif
        ssize_t nread = read(fd_urandom, dst, read_sz);
        if (nread < 0) {
            if (errno != EINTR) {
                int errnum = errno;
                close(fd_urandom);
                dec_ref(res);
                return io_result_mk_error(decode_io_error(errnum, nullptr));
            }
        } else {
            remain -= nread;
            dst += nread;
        }
#endif
    }

#if !defined(LEAN_WINDOWS)
    close(fd_urandom);
#endif
    lean_sarray_set_size(res, nbytes);
    return io_result_mk_ok(res);
}

/* timeit {α : Type} (msg : @& String) (fn : IO α) : IO α */
extern "C" LEAN_EXPORT obj_res lean_io_timeit(b_obj_arg msg, obj_arg fn) {
    auto start = std::chrono::steady_clock::now();
    obj_arg w = apply_1(fn, lean_io_mk_world());
    auto end   = std::chrono::steady_clock::now();
    auto diff  = std::chrono::duration<double>(end - start);
    sstream out;
    out << std::setprecision(3);
    if (diff < std::chrono::duration<double>(1)) {
        out << string_cstr(msg) << " " << std::chrono::duration<double, std::milli>(diff).count() << "ms";
    } else {
        out << string_cstr(msg) << " " << diff.count() << "s";
    }
    io_eprintln(mk_string(out.str()));
    return w;
}

/* allocprof {α : Type} (msg : @& String) (fn : IO α) : IO α */
extern "C" LEAN_EXPORT obj_res lean_io_allocprof(b_obj_arg msg, obj_arg fn) {
    std::ostringstream out;
    obj_res res;
    {
        allocprof prof(out, string_cstr(msg));
        res = apply_1(fn, lean_io_mk_world());
    }
    io_eprintln(mk_string(out.str()));
    return res;
}

/* getNumHeartbeats : BaseIO Nat */
extern "C" LEAN_EXPORT obj_res lean_io_get_num_heartbeats() {
    return lean_uint64_to_nat(get_num_heartbeats());
}

/* setHeartbeats (count : Nat) : BaseIO Unit */
extern "C" LEAN_EXPORT obj_res lean_io_set_heartbeats(obj_arg count) {
    set_heartbeats(lean_uint64_of_nat(count));
    lean_dec(count);
    return box(0);
}

bool is_env_var_name(char const * name) {
    if (name[0] == '\0') {
        return false;
    }
#if defined(LEAN_WINDOWS)
    // Windows keeps hidden variables whose names start with `=`, such as `=C:`.
    name++;
#endif
    return strchr(name, '=') == nullptr;
}

extern "C" LEAN_EXPORT obj_res lean_io_getenv(b_obj_arg env_var) {
    const char* env_var_str = string_cstr(env_var);
    if (strlen(env_var_str) != lean_string_size(env_var) - 1 || !is_env_var_name(env_var_str)) {
        return mk_option_none();
    }
#if defined(LEAN_EMSCRIPTEN)
    // HACK(WN): getenv doesn't seem to work in Emscripten even though it should
    // see https://emscripten.org/docs/porting/connecting_cpp_and_javascript/Interacting-with-code.html#interacting-with-code-environment-variables
    char* val = reinterpret_cast<char*>(EM_ASM_INT({
        var envVar = UTF8ToString($0);
        var val = ENV[envVar];
        if (val) {
            var lengthBytes = lengthBytesUTF8(val)+1;
            var valOnWasmHeap = _malloc(lengthBytes);
            stringToUTF8(val, valOnWasmHeap, lengthBytes);
            return valOnWasmHeap;
        } else {
            return 0;
        }
    }, env_var_str));

    if (val) {
        object * valLean = mk_string(val);
        free(val);
        return mk_option_some(valLean);
    } else {
        return mk_option_none();
    }
#else
    char * val = std::getenv(env_var_str);
    if (val) {
        return mk_option_some(mk_string(val));
    } else {
        return mk_option_none();
    }
#endif
}

extern "C" LEAN_EXPORT obj_res lean_io_realpath(obj_arg filename) {
    const char* fname = string_cstr(filename);
    if (strlen(fname) != lean_string_size(filename) - 1) {
        obj_res res = mk_embedded_nul_error(filename);
        dec_ref(filename);
        return res;
    }
#if defined(LEAN_WINDOWS)
    constexpr unsigned BufferSize = 8192;
    char buffer[BufferSize];
    HANDLE handle = CreateFile(fname, 0, FILE_SHARE_READ, NULL, OPEN_EXISTING, FILE_FLAG_BACKUP_SEMANTICS, NULL);
    if (handle == INVALID_HANDLE_VALUE) {
        obj_res res = mk_file_not_found_error(filename);
        dec_ref(filename);
        return res;
    }
    DWORD retval = GetFinalPathNameByHandle(handle, buffer, BufferSize, 0);
    CloseHandle(handle);
    if (retval == 0 || retval > BufferSize) {
        return io_result_mk_ok(filename);
    } else {
        dec_ref(filename);
        char * res = buffer;
        if (memcmp(res, "\\\\?\\", 4) == 0) {
            if (memcmp(res + 4, "UNC\\", 4) == 0) {
                // network path: convert "\\\\?\\UNC\\..." to "\\\\..."
                res[6] = '\\';
                res += 6;
            } else {
                // simple path: convert "\\\\?\\C:\\.." to "C:\\..."
                res += 4;
            }
        }
        // Hack for making sure disk is lower case
        // TODO(Leo): more robust solution
        if (strlen(res) >= 2 && res[1] == ':') {
            res[0] = tolower(res[0]);
        }
        return io_result_mk_ok(mk_string(res));
    }
#else
    char buffer[PATH_MAX];
    char * tmp = realpath(fname, buffer);
    if (tmp) {
        obj_res s = mk_string(tmp);
        dec_ref(filename);
        return io_result_mk_ok(s);
    } else {
        obj_res res = mk_file_not_found_error(filename);
        dec_ref(filename);
        return res;
    }
#endif
}

/*
structure DirEntry where
  root     : String
  filename : String

constant readDir : @& FilePath → IO (Array DirEntry)
*/
extern "C" LEAN_EXPORT obj_res lean_io_read_dir(b_obj_arg dirname) {
    const char* dirname_ptr = string_cstr(dirname);
    if (strlen(dirname_ptr) != lean_string_size(dirname) - 1) {
        return mk_embedded_nul_error(dirname);
    }
    object * arr = array_mk_empty();
    DIR * dp = opendir(dirname_ptr);
    if (!dp) {
        return io_result_mk_error(decode_io_error(errno, dirname));
    }
    while (dirent * entry = readdir(dp)) {
        if (strcmp(entry->d_name, ".") == 0 || strcmp(entry->d_name, "..") == 0) {
            continue;
        }
        object * lentry = alloc_cnstr(0, 2, 0);
        lean_inc(dirname);
        cnstr_set(lentry, 0, dirname);
        cnstr_set(lentry, 1, lean_mk_string(entry->d_name));
        arr = lean_array_push(arr, lentry);
    }
    lean_always_assert(closedir(dp) == 0);
    return io_result_mk_ok(arr);
}

/*
inductive FileType where
  | dir
  | file
  | symlink
  | other

structure SystemTime where
  sec  : Int
  nsec : UInt32

structure Metadata where
  --permissions : ...
  accessed : SystemTime
  modified : SystemTime
  byteSize : UInt64
  type     : FileType

constant metadata : @& FilePath → IO IO.FS.Metadata
*/
static obj_res timespec_to_obj(uv_timespec_t const & ts) {
    object * o = alloc_cnstr(0, 1, sizeof(uint32));
    cnstr_set(o, 0, lean_int64_to_int(ts.tv_sec));
    cnstr_set_uint32(o, sizeof(object *), ts.tv_nsec);
    return o;
}

static obj_res metadata_core(uv_stat_t const & st) {
    object * mdata = alloc_cnstr(0, 2, 2 * sizeof(uint64) + sizeof(uint8));
    cnstr_set(mdata, 0, timespec_to_obj(st.st_atim));
    cnstr_set(mdata, 1, timespec_to_obj(st.st_mtim));
    cnstr_set_uint64(mdata, 2 * sizeof(object *), st.st_size);
    cnstr_set_uint64(mdata, 2 * sizeof(object *) + sizeof(uint64), st.st_nlink);
    cnstr_set_uint8(mdata, 2 * sizeof(object *) + 2 * sizeof(uint64),
                    S_ISDIR(st.st_mode) ? 0 :
                    S_ISREG(st.st_mode) ? 1 :
#ifndef LEAN_WINDOWS
                    S_ISLNK(st.st_mode) ? 2 :
#endif
                    3);
    return io_result_mk_ok(mdata);
}

extern "C" LEAN_EXPORT obj_res lean_io_metadata(b_obj_arg filename) {
    const char* fname = string_cstr(filename);
    if (strlen(fname) != lean_string_size(filename) - 1) {
        return mk_embedded_nul_error(filename);
    }
    uv_fs_t req;
    int ret = uv_fs_stat(NULL, &req, fname, NULL);
    if (ret < 0) {
        uv_fs_req_cleanup(&req);
        return io_result_mk_error(decode_uv_error(ret, filename));
    } else {
        object* mdata = metadata_core(req.statbuf);
        uv_fs_req_cleanup(&req);
        return mdata;
    }
}

extern "C" LEAN_EXPORT obj_res lean_io_symlink_metadata(b_obj_arg filename) {
#ifdef LEAN_WINDOWS
    return lean_io_metadata(filename);
#else
    const char* fname = string_cstr(filename);
    if (strlen(fname) != lean_string_size(filename) - 1) {
        return mk_embedded_nul_error(filename);
    }
    uv_fs_t req;
    int ret = uv_fs_lstat(NULL, &req, fname, NULL);
    if (ret < 0) {
        uv_fs_req_cleanup(&req);
        return io_result_mk_error(decode_uv_error(ret, filename));
    } else {
        object* mdata = metadata_core(req.statbuf);
        uv_fs_req_cleanup(&req);
        return mdata;
    }
#endif
}

extern "C" LEAN_EXPORT obj_res lean_io_create_dir(b_obj_arg p) {
    const char* str = string_cstr(p);
    if (strlen(str) != lean_string_size(p) - 1) {
        return mk_embedded_nul_error(p);
    }
#ifdef LEAN_WINDOWS
    if (mkdir(str) == 0) {
#else
    if (mkdir(str, 0777) == 0) {
#endif
        return io_result_mk_ok(box(0));
    } else {
        return io_result_mk_error(decode_io_error(errno, p));
    }
}

extern "C" LEAN_EXPORT obj_res lean_io_remove_dir(b_obj_arg p) {
    const char* str = string_cstr(p);
    if (strlen(str) != lean_string_size(p) - 1) {
        return mk_embedded_nul_error(p);
    }
    if (rmdir(str) == 0) {
        return io_result_mk_ok(box(0));
    } else {
        return io_result_mk_error(decode_io_error(errno, p));
    }
}

extern "C" LEAN_EXPORT obj_res lean_io_rename(b_obj_arg from, b_obj_arg to) {
    const char* from_str = string_cstr(from);
    if (strlen(from_str) != lean_string_size(from) - 1) {
        return mk_embedded_nul_error(from);
    }
    const char* to_str = string_cstr(to);
    if (strlen(to_str) != lean_string_size(to) - 1) {
        return mk_embedded_nul_error(to);
    }
#ifdef LEAN_WINDOWS
    // Note: On windows, std::rename gives an error if the `to` file already exists,
    // so we have to call the underlying windows API directly to get behavior consistent
    // with the unix-like OSs
    bool ok = MoveFileEx(from_str, to_str, MOVEFILE_REPLACE_EXISTING) != 0;
    if (!ok) {
        // TODO: actually produce the right type of IO error
        return io_result_mk_error((sstream()
            << "failed to rename '" << from_str << "' to '" << to_str << "': " << GetLastError()).str());
    }
#else
    bool ok = std::rename(from_str, to_str) == 0;
    if (!ok) {
        std::ostringstream s;
        s << from_str << " and/or " << to_str;
        object_ref out{mk_string(s.str())};
        return io_result_mk_error(decode_io_error(errno, out.raw()));
    }
#endif
    return io_result_mk_ok(box(0));
}

extern "C" LEAN_EXPORT obj_res lean_io_rename_if_new(b_obj_arg from, b_obj_arg to) {
    const char* from_str = string_cstr(from);
    if (strlen(from_str) != lean_string_size(from) - 1) {
        return mk_embedded_nul_error(from);
    }
    const char* to_str = string_cstr(to);
    if (strlen(to_str) != lean_string_size(to) - 1) {
        return mk_embedded_nul_error(to);
    }
#ifdef LEAN_WINDOWS
    bool ok = MoveFileEx(from_str, to_str, 0) != 0;
    if (!ok) {
        // TODO: actually produce the right type of IO error
        return io_result_mk_error((sstream()
            << "failed to rename '" << from_str << "' to '" << to_str << "': " << GetLastError()).str());
    }
#else
#if defined(__APPLE__)
    bool ok = renameatx_np(AT_FDCWD, from_str, AT_FDCWD, to_str, RENAME_EXCL) == 0;
#else
    // glibc 2.26 does not yet have `renameat2` (2.28+)
    bool ok = syscall(SYS_renameat2, AT_FDCWD, from_str, AT_FDCWD, to_str, RENAME_NOREPLACE) == 0;
#endif
    if (!ok) {
        std::ostringstream s;
        s << from_str << " and/or " << to_str;
        object_ref out{mk_string(s.str())};
        return io_result_mk_error(decode_io_error(errno, out.raw()));
    }
#endif
    return io_result_mk_ok(box(0));
}

/* hardLink (orig link : @& FilePath) : IO Unit */
extern "C" LEAN_EXPORT obj_res lean_io_hard_link(b_obj_arg orig, b_obj_arg link) {
    const char* orig_str = string_cstr(orig);
    if (strlen(orig_str) != lean_string_size(orig) - 1) {
        return mk_embedded_nul_error(orig);
    }
    const char* link_str = string_cstr(link);
    if (strlen(link_str) != lean_string_size(link) - 1) {
        return mk_embedded_nul_error(link);
    }
    uv_fs_t req;
    int ret = uv_fs_link(NULL, &req, orig_str, link_str, NULL);
    uv_fs_req_cleanup(&req);
    if (ret < 0) {
        return io_result_mk_error(decode_uv_error(ret, orig));
    } else {
        return io_result_mk_ok(box(0));
    }
}

/* createTempFile : IO (Handle × FilePath) */
extern "C" LEAN_EXPORT obj_res lean_io_create_tempfile() {
    char path[PATH_MAX];
    size_t base_len = PATH_MAX;
    int ret = uv_os_tmpdir(path, &base_len);
    if (ret < 0) {
        return io_result_mk_error(decode_uv_error(ret, nullptr));
    } else if (base_len == 0) {
        return lean_io_result_mk_error(decode_uv_error(UV_ENOENT, nullptr));
    }

#if defined(LEAN_WINDOWS)
    // On Windows `GetTempPathW` always returns a path ending in \, but libuv removes it.
    // https://learn.microsoft.com/en-us/windows/win32/fileio/creating-and-using-a-temporary-file
    if (path[base_len - 1] != '\\') {
        lean_always_assert(PATH_MAX >= base_len + 1 + 1);
        strcat(path, "\\");
    }
#else
    // No guarantee that we have a trailing / in TMPDIR.
    if (path[base_len - 1] != '/') {
        lean_always_assert(PATH_MAX >= base_len + 1 + 1);
        strcat(path, "/");
    }
#endif

    const char* file_pattern = "tmp.XXXXXXXX";
    const size_t file_pattern_size = strlen(file_pattern);
    lean_always_assert(PATH_MAX >= strlen(path) + file_pattern_size + 1);
    strcat(path, file_pattern);

    uv_fs_t req;
    // Differences from lean_io_create_tempdir start here
    ret = uv_fs_mkstemp(NULL, &req, path, NULL);
    if (ret < 0) {
        uv_fs_req_cleanup(&req);
        // If mkstemp throws an error we cannot rely on path to contain a proper file name.
        return io_result_mk_error(decode_uv_error(ret, nullptr));
    } else {
        FILE* handle = fdopen(req.result, "r+");
        if (!handle) {
            int errnum = errno;
            close(req.result);
            uv_fs_t unlink_req;
            uv_fs_unlink(NULL, &unlink_req, req.path, NULL);
            uv_fs_req_cleanup(&unlink_req);
            uv_fs_req_cleanup(&req);
            return io_result_mk_error(decode_io_error(errnum, nullptr));
        }
        object_ref pair = mk_cnstr(0, io_wrap_handle(handle), mk_string(req.path));
        uv_fs_req_cleanup(&req);
        return lean_io_result_mk_ok(pair.steal());
    }
}

/* createTempDir : IO FilePath */
extern "C" LEAN_EXPORT obj_res lean_io_create_tempdir() {
    char path[PATH_MAX];
    size_t base_len = PATH_MAX;
    int ret = uv_os_tmpdir(path, &base_len);
    if (ret < 0) {
        return io_result_mk_error(decode_uv_error(ret, nullptr));
    } else if (base_len == 0) {
        return lean_io_result_mk_error(decode_uv_error(UV_ENOENT, nullptr));
    }

#if defined(LEAN_WINDOWS)
    // On Windows `GetTempPathW` always returns a path ending in \, but libuv removes it.
    // https://learn.microsoft.com/en-us/windows/win32/fileio/creating-and-using-a-temporary-file
    if (path[base_len - 1] != '\\') {
        lean_always_assert(PATH_MAX >= base_len + 1 + 1);
        strcat(path, "\\");
    }
#else
    // No guarantee that we have a trailing / in TMPDIR.
    if (path[base_len - 1] != '/') {
        lean_always_assert(PATH_MAX >= base_len + 1 + 1);
        strcat(path, "/");
    }
#endif

    const char* file_pattern = "tmp.XXXXXXXX";
    const size_t file_pattern_size = strlen(file_pattern);
    lean_always_assert(PATH_MAX >= strlen(path) + file_pattern_size + 1);
    strcat(path, file_pattern);

    uv_fs_t req;
    // Differences from lean_io_create_tempfile start here
    ret = uv_fs_mkdtemp(NULL, &req, path, NULL);
    if (ret < 0) {
        uv_fs_req_cleanup(&req);
        // If mkdtemp throws an error we cannot rely on path to contain a proper file name.
        return io_result_mk_error(decode_uv_error(ret, nullptr));
    } else {
        obj_res res = lean_io_result_mk_ok(mk_string(req.path));
        uv_fs_req_cleanup(&req);
        return res;
    }
}

extern "C" LEAN_EXPORT obj_res lean_io_remove_file(b_obj_arg filename) {
    const char* fname = string_cstr(filename);
    if (strlen(fname) != lean_string_size(filename) - 1) {
        return mk_embedded_nul_error(filename);
    }
    uv_fs_t req;
    int ret = uv_fs_unlink(NULL, &req, fname, NULL);
    uv_fs_req_cleanup(&req);
    if (ret < 0) {
        return io_result_mk_error(decode_uv_error(ret, filename));
    } else {
        return io_result_mk_ok(box(0));
    }
}

extern "C" LEAN_EXPORT obj_res lean_io_app_path() {
#if defined(LEAN_WINDOWS)
    HMODULE hModule = GetModuleHandle(NULL);
    char path[MAX_PATH];
    GetModuleFileName(hModule, path, MAX_PATH);
    std::string pathstr(path);
    // Hack for making sure disk is lower case
    // TODO(Leo): more robust solution
    if (pathstr.size() >= 2 && pathstr[1] == ':') {
        pathstr[0] = tolower(pathstr[0]);
    }
    return io_result_mk_ok(mk_string(pathstr));
#elif defined(__APPLE__)
    char buf1[PATH_MAX];
    char buf2[PATH_MAX];
    uint32_t bufsize = PATH_MAX;
    if (_NSGetExecutablePath(buf1, &bufsize) != 0)
        return io_result_mk_error("failed to locate application");
    if (!realpath(buf1, buf2))
        return io_result_mk_error("failed to resolve symbolic links when locating application");
    return io_result_mk_ok(mk_string(buf2));
#elif defined(LEAN_EMSCRIPTEN)
    // See https://emscripten.org/docs/api_reference/emscripten.h.html#c.EM_ASM_INT
    char* appPath = reinterpret_cast<char*>(EM_ASM_INT({
        if ((typeof process === "undefined") || (process.release.name !== "node")) {
            return 0;
        }

        var lengthBytes = lengthBytesUTF8(__filename)+1;
        var pathOnWasmHeap = _malloc(lengthBytes);
        stringToUTF8(__filename, pathOnWasmHeap, lengthBytes);
        return pathOnWasmHeap;
    }));
    if (appPath == nullptr) {
        return io_result_mk_error("no Lean executable file exists in WASM outside of Node.js");
    }

    object * appPathLean = mk_string(appPath);
    free(appPath);
    return io_result_mk_ok(appPathLean);
#else
    // Linux version
    char dest[PATH_MAX];
    memset(dest, 0, PATH_MAX);
    if (readlink("/proc/self/exe", dest, PATH_MAX - 1) == -1) {
        return io_result_mk_error("failed to locate application");
    } else {
        return io_result_mk_ok(mk_string(dest));
    }
#endif
}

extern "C" LEAN_EXPORT obj_res lean_io_current_dir() {
    char buffer[PATH_MAX];
    char * cwd = getcwd(buffer, sizeof(buffer));
    if (cwd) {
        return io_result_mk_ok(mk_string(cwd));
    } else {
        return io_result_mk_error(decode_io_error(errno, nullptr));
    }
}

// =======================================
// ST ref primitives

LEAN_REQUEST_NOINLINE static object * request_write_barrier(b_obj_arg ref, obj_arg a);


extern "C" bool lean_request_is_suspended();
extern "C" bool lean_g_request_heaps;
extern "C" object * lean_request_copy_out(obj_arg a);

static std::vector<lean_object *> * g_init_refs = new std::vector<lean_object *>();
static inline atomic<object*> * mt_ref_val_addr(object * o);

extern "C" LEAN_EXPORT obj_res lean_st_mk_ref(obj_arg a) {
    // PROTOTYPE (request heaps): a reference created while the request is suspended is an object
    // of the main heap
    if (LEAN_UNLIKELY(lean_g_request_heaps) && lean_request_is_suspended()) a = lean_request_copy_out(a);
    lean_ref_object * o = (lean_ref_object*)lean_alloc_small_object(sizeof(lean_ref_object));
    lean_set_st_header((lean_object*)o, LeanRef, 0);
    o->m_value = a;
    if (LEAN_UNLIKELY(g_initializing)) {
        // PROTOTYPE (request heaps): a candidate for a global cell, see `lean_request_snapshot_globals`
        lean_inc((lean_object*)o);
        g_init_refs->push_back((lean_object*)o);
    }
    return (lean_object*)o;
}

/* PROTOTYPE (request heaps): snapshot and restore of the global reference cells.

   The global mutable state of Lean code lives in reference cells that `builtin_initialize`
   declarations create while the process starts. A build worker records their values before its
   first request. Each request then runs the initializers of its imports itself, as a process
   does; these add to the builtin tables, that is, they write to the recorded cells. When the
   request ends, the worker puts the recorded values back, so that the next request starts from
   the state of a fresh process. Cells that initializers of imported modules create are objects
   of the request and go away with its heap. */
struct global_ref_snapshot { object * m_ref; object * m_value; };
static std::vector<global_ref_snapshot> * g_global_refs = nullptr;

/* requestSnapshotGlobals : BaseIO Unit */
extern "C" LEAN_EXPORT obj_res lean_request_snapshot_globals() {
    if (g_global_refs) return box(0);
    g_global_refs = new std::vector<global_ref_snapshot>();
    for (object * ref : *g_init_refs) {
        // a cell that is not reachable from a global constant was a temporary of some initializer
        if (!lean_is_persistent(ref)) { lean_dec(ref); continue; }
        object * v = mt_ref_val_addr(ref)->load();
        if (!v) continue;
        if (!lean_is_scalar(v)) lean_inc(v);
        // marks the cell for `request_write_barrier`: it may point into a request heap
        ref->m_other = 1;
        g_global_refs->push_back({ref, v});
    }
    g_init_refs->clear();
    return box(0);
}

/* Puts the recorded values back. No thread may run code of a request. */
extern "C" LEAN_EXPORT void lean_request_restore_globals() {
    if (!g_global_refs) return;
    for (global_ref_snapshot const & s : *g_global_refs) {
        atomic<object *> * addr = mt_ref_val_addr(s.m_ref);
        if (addr->load(std::memory_order_relaxed) == s.m_value) continue;
        // The current value is an object of the request, or was replaced by one: it is not
        // released. The cell owns a reference to its value again.
        if (!lean_is_scalar(s.m_value)) lean_inc(s.m_value);
        addr->store(s.m_value);
    }
}

static inline atomic<object*> * mt_ref_val_addr(object * o) {
    return reinterpret_cast<atomic<object*> *>(&(lean_to_ref(o)->m_value));
}

/*
  Important: we have added support for initializing global constants
  at program startup. This feature is particularly useful for
  initializing `ST.Ref` values. Any `ST.Ref` value created during
  initialization will be marked as persistent. Thus, to make `ST.Ref`
  API thread-safe, we must treat persistent `ST.Ref` objects created
  during initialization as a multi-threaded object. Then, whenever we store
  a value `val` into a global `ST.Ref`, we have to mark `va`l as a multi-threaded
  object as we do for multi-threaded `ST.Ref`s. It makes sense since
  the global `ST.Ref` may be used to communicate data between threads.
*/
static inline bool ref_maybe_mt(b_obj_arg ref) { return lean_is_mt(ref) || lean_is_persistent(ref); }

extern "C" LEAN_EXPORT obj_res lean_st_ref_get(b_obj_arg ref) {
    if (ref_maybe_mt(ref)) {
        atomic<object *> * val_addr = mt_ref_val_addr(ref);
        while (true) {
            /*
              We cannot simply read `val` from the ref and `inc` it like in the `else` branch since someone else could
              write to the ref in between and remove the last owning reference to the object. Instead, we must take
              ownership of the RC token in the ref via `exchange`, duplicate it, then put one RC token back. */
            object * val = val_addr->exchange(nullptr);
            if (val != nullptr) {
                inc(val);
                object * tmp = val_addr->exchange(val);
                lean_assert(tmp == nullptr);
                (void)tmp;
                return val;
            }
        }
    } else {
        object * val = lean_to_ref(ref)->m_value;
        if (val == nullptr)
            lean_internal_panic("null reference read");
        inc(val);
        return val;
    }
}

extern "C" LEAN_EXPORT obj_res lean_st_ref_take(b_obj_arg ref) {
    if (ref_maybe_mt(ref)) {
        atomic<object *> * val_addr = mt_ref_val_addr(ref);
        while (true) {
            object * val = val_addr->exchange(nullptr);
            if (val != nullptr)
                return val;
        }
    } else {
        object * val = lean_to_ref(ref)->m_value;
        if (val == nullptr)
            lean_internal_panic("null reference read");
        lean_to_ref(ref)->m_value = nullptr;
        return val;
    }
}

static_assert(sizeof(atomic<unsigned short>) == sizeof(unsigned short), "`atomic<unsigned short>` and `unsigned short` must have the same size"); // NOLINT

extern "C" LEAN_EXPORT obj_res lean_st_ref_put(b_obj_arg ref, obj_arg a) {
    if (LEAN_UNLIKELY(lean_g_request_heaps)) a = request_write_barrier(ref, a);
    if (ref_maybe_mt(ref)) {
        /* We must mark `a` as multi-threaded if `ref` is marked as multi-threaded.
           Reason: our runtime relies on the fact that a single-threaded object
           cannot be reached from a multi-thread object. */
        mark_mt(a);
        atomic<object *> * val_addr = mt_ref_val_addr(ref);
        object * old_a = val_addr->exchange(a);
        lean_assert(old_a == nullptr);
        (void)old_a;
        return box(0);
    } else {
        if (lean_to_ref(ref)->m_value != nullptr)
            dec(lean_to_ref(ref)->m_value);
        lean_to_ref(ref)->m_value = a;
        return box(0);
    }
}

extern "C" LEAN_EXPORT obj_res lean_st_ref_swap(b_obj_arg ref, obj_arg a) {
    if (LEAN_UNLIKELY(lean_g_request_heaps)) a = request_write_barrier(ref, a);
    if (ref_maybe_mt(ref)) {
        /* See io_ref_write */
        mark_mt(a);
        atomic<object *> * val_addr = mt_ref_val_addr(ref);
        while (true) {
            object * old_a = val_addr->load();
            if (old_a != nullptr && val_addr->compare_exchange_strong(old_a, a))
                return old_a;
        }
    } else {
        object * old_a = lean_to_ref(ref)->m_value;
        if (old_a == nullptr)
            lean_internal_panic("null reference read");
        lean_to_ref(ref)->m_value = a;
        return old_a;
    }
}

extern "C" LEAN_EXPORT uint8_t lean_st_ref_ptr_eq(b_obj_arg ref1, b_obj_arg ref2) {
    return lean_to_ref(ref1) == lean_to_ref(ref2);
}

/* {α : Type} (act : BaseIO α) (_ : IO.RealWorld) : α */
static obj_res lean_io_as_task_fn(obj_arg act, obj_arg) {
    object_ref r(apply_1(act, io_mk_world()));
    return object_ref(r.raw(), true).steal();
}

/* asTask {α : Type} (act : BaseIO α) (prio : Nat) : BaseIO (Task α) */
extern "C" LEAN_EXPORT obj_res lean_io_as_task(obj_arg act, obj_arg prio) {
    object * c = lean_alloc_closure((void*)lean_io_as_task_fn, 2, 1);
    lean_closure_set(c, 0, act);
    object * t = lean_task_spawn_core(c, lean_task_prio_of_nat(prio), /* keep_alive */ true);
    return t;
}

/* {α β : Type} (f : α → BaseIO β) (a : α) : β */
static obj_res lean_io_bind_task_fn(obj_arg f, obj_arg a) {
    object_ref r(apply_2(f, a, io_mk_world()));
    return object_ref(r.raw(), true).steal();
}

/*  mapTask (f : α → BaseIO β) (t : Task α) (prio : Nat) (sync : Bool) : BaseIO (Task β) */
extern "C" LEAN_EXPORT obj_res lean_io_map_task(obj_arg f, obj_arg t, obj_arg prio, uint8 sync) {
    object * c = lean_alloc_closure((void*)lean_io_bind_task_fn, 2, 1);
    lean_closure_set(c, 0, f);
    object * t2 = lean_task_map_core(c, t, lean_task_prio_of_nat(prio), sync, /* keep_alive */ true);
    return t2;
}

/*  bindTask (t : Task α) (f : α → BaseIO (Task β)) (prio : Nat) (sync : Bool) : BaseIO (Task β) */
extern "C" LEAN_EXPORT obj_res lean_io_bind_task(obj_arg t, obj_arg f, obj_arg prio, uint8 sync) {
    object * c = lean_alloc_closure((void*)lean_io_bind_task_fn, 2, 1);
    lean_closure_set(c, 0, f);
    object * t2 = lean_task_bind_core(t, c, lean_task_prio_of_nat(prio), sync, /* keep_alive */ true);
    return t2;
}

extern "C" LEAN_EXPORT uint8_t lean_io_check_canceled() {
    return lean_io_check_canceled_core();
}

extern "C" LEAN_EXPORT obj_res lean_io_cancel(b_obj_arg t) {
    lean_io_cancel_core(t);
    return box(0);
}

extern "C" LEAN_EXPORT uint8_t lean_io_get_task_state(b_obj_arg t) {
    return lean_io_get_task_state_core(t);
}

extern "C" LEAN_EXPORT obj_res lean_io_wait(obj_arg t) {
    return lean_task_get_own(t);
}

extern "C" LEAN_EXPORT obj_res lean_io_wait_any(b_obj_arg task_list) {
    object * t = lean_io_wait_any_core(task_list);
    object * v = lean_task_get(t);
    lean_inc(v);
    return v;
}

void exit_without_finalization(int code) {
    fflush(stdout);
    fflush(stderr);
    std::_Exit(code);
}

extern "C" LEAN_EXPORT obj_res lean_io_exit(uint8_t code, uint32_t grace_period_ms) {
    if (!lean_uv_stop_for_exit(grace_period_ms)) exit_without_finalization(code);
    exit(code);
}

extern "C" LEAN_EXPORT obj_res lean_io_force_exit(uint8_t code) {
    std::_Exit((int)code);
}

extern "C" LEAN_EXPORT obj_res lean_runtime_mark_multi_threaded(obj_arg a) {
    lean_mark_mt(a);
    return a;
}

extern "C" LEAN_EXPORT obj_res lean_runtime_mark_persistent(obj_arg a) {
    lean_mark_persistent_shared(a);
    return a;
}

extern "C" LEAN_EXPORT obj_res lean_runtime_mark_persistent_unshared(obj_arg a) {
    lean_mark_persistent(a);
    return a;
}

/* def Runtime.deepCopy : {α : Type} → α → IO α := fun {α} a => pure a */
/* PROTOTYPE (request heaps), see `runtime/object.cpp` */
extern "C" bool lean_request_owns(void * p);
extern "C" bool lean_request_active();
extern "C" void * lean_request_current();
extern "C" size_t lean_request_suspend();
extern "C" object * lean_request_resume(size_t token);
static std::atomic<size_t> g_request_escapes(0);
extern "C" LEAN_EXPORT size_t lean_request_num_escapes() { return g_request_escapes.load(); }

/* Copies the objects reachable from `o`. If `only_request`, copies only objects of the heap of the
   current request and shares the others. Returns `nullptr` and sets `err` on failure. */
static object * deep_copy_core(b_obj_arg o, bool only_request, char const ** err) {
    // We point at atomic and non-atomic slots from `todo`.
    // The object we create is only used from this thread,
    // but we also need atomic and ordinary pointer sizes to match.
    static_assert(sizeof(std::atomic<object *>) == sizeof(object *));

    object * root = lean_box(0);
    // maps source objects to their copies so that sharing in the input graph is preserved
    lean::unordered_map<object *, object *> copies;
    // pairs of source object and destination slot to store its copy in
    buffer<std::pair<object *, object **>> todo;
    todo.push_back({o, &root});
    // Returns a partial copy of `src` if `src` has finished, scheduling the value in `todo`.
    // Returns `nullptr` if `src` has not finished.
    auto copy_finished_task = [&](lean_task_object * src) -> object * {
        object * v = src->m_value.load(std::memory_order_acquire);
        if (!v) return nullptr;
        object * new_t = lean_task_pure(lean_box(0));
        todo.push_back({v, reinterpret_cast<object **>(&lean_to_task(new_t)->m_value)});
        return new_t;
    };
    while (!todo.empty()) {
        auto [src, slot] = todo.back();
        todo.pop_back();
        if (lean_is_scalar(src)) {
            *slot = src;
            continue;
        }
        if (only_request && !lean_request_owns(src)) {
            // Persistent objects and objects shared between threads that are not in the request
            // heap do not point into it: such objects are never updated in place. A thread-local
            // object of the main heap can, if it was created while the request was suspended; but
            // references, tasks and the like of the main heap are shared, and what they hold was
            // checked when it was stored.
            uint8_t src_tag = lean_ptr_tag(src);
            bool container = src_tag <= LeanMaxCtorTag || src_tag == LeanArray || src_tag == LeanClosure;
            if (!lean_is_st(src) || !container) {
                lean_inc(src);
                *slot = src;
                continue;
            }
        }
        auto it = copies.find(src);
        if (it != copies.end()) {
            lean_inc(it->second);
            *slot = it->second;
            continue;
        }
        object * new_o;
        uint8_t tag = lean_ptr_tag(src);
        if (tag <= LeanMaxCtorTag) {
            size_t sz = lean_object_byte_size(src);
            unsigned num_objs = lean_ctor_num_objs(src);
            new_o = lean_alloc_ctor_memory(sz);
            lean_set_st_header(new_o, tag, num_objs);
            size_t scalars_off = sizeof(lean_ctor_object) + num_objs * sizeof(object *);
            memcpy(reinterpret_cast<char *>(new_o) + scalars_off,
                   reinterpret_cast<char *>(src) + scalars_off, sz - scalars_off);
            object ** src_objs = lean_ctor_obj_cptr(src);
            object ** new_objs = lean_ctor_obj_cptr(new_o);
            for (unsigned i = 0; i < num_objs; i++) {
                // keep the partial copy a valid object graph so it can be freed on error
                new_objs[i] = lean_box(0);
                todo.push_back({src_objs[i], &new_objs[i]});
            }
        } else {
            switch (tag) {
            case LeanArray: {
                size_t sz = lean_array_size(src);
                // shrinking the capacity does not violate the spec,
                // as capacities are not observable by Lean code
                new_o = lean_alloc_array(sz, sz);
                object ** src_elems = lean_array_cptr(src);
                object ** new_elems = lean_array_cptr(new_o);
                for (size_t i = 0; i < sz; i++) {
                    new_elems[i] = lean_box(0);
                    todo.push_back({src_elems[i], &new_elems[i]});
                }
                break;
            }
            case LeanScalarArray: {
                size_t sz = lean_sarray_size(src);
                unsigned elem_sz = lean_sarray_elem_size(src);
                new_o = lean_alloc_sarray(elem_sz, sz, sz);
                memcpy(lean_sarray_cptr(new_o), lean_sarray_cptr(src), elem_sz * sz);
                break;
            }
            case LeanString: {
                size_t sz = lean_string_size(src);
                new_o = lean_alloc_string(sz, sz, lean_string_len(src));
                memcpy(lean_to_string(new_o)->m_data, lean_to_string(src)->m_data, sz);
                break;
            }
            case LeanClosure: {
                unsigned num_fixed = lean_closure_num_fixed(src);
                // the code pointer `m_fun` is shared with the input; only captured values are copied
                new_o = lean_alloc_closure(lean_closure_fun(src), lean_closure_arity(src), num_fixed);
                object ** src_args = lean_closure_arg_cptr(src);
                object ** new_args = lean_closure_arg_cptr(new_o);
                for (unsigned i = 0; i < num_fixed; i++) {
                    new_args[i] = lean_box(0);
                    todo.push_back({src_args[i], &new_args[i]});
                }
                break;
            }
            case LeanExternal:
                lean_dec(root);
                { *err = "external objects cannot be copied"; return nullptr; }
            case LeanThunk: {
                object * v = lean_to_thunk(src)->m_value.load(std::memory_order_acquire);
                if (!v) {
                    lean_dec(root);
                    { *err = "only evaluated Thunks can be copied"; return nullptr; }
                }
                new_o = lean_thunk_pure(lean_box(0));
                todo.push_back({v, reinterpret_cast<object **>(&lean_to_thunk(new_o)->m_value)});
                break;
            }
            case LeanTask:
                new_o = copy_finished_task(lean_to_task(src));
                if (!new_o) {
                    lean_dec(root);
                    { *err = "only finished Tasks can be copied"; return nullptr; }
                }
                break;
            case LeanPromise: {
                // We must copy the nested task eagerly rather than leaving it to the next iteration,
                // since a Promise object cannot have a lean_box(0) "hole" in the task slot
                // (deallocation would crash if it did).
                object * src_t = reinterpret_cast<object *>(lean_to_promise(src)->m_result);
                object * new_t;
                // The nested task may be shared in the object graph.
                auto it_t = copies.find(src_t);
                if (it_t != copies.end()) {
                    new_t = it_t->second;
                    lean_inc(new_t);
                } else {
                    new_t = copy_finished_task(lean_to_task(src_t));
                    if (!new_t) {
                        lean_dec(root);
                        { *err = "only resolved Promises can be copied"; return nullptr; }
                    }
                    copies.insert({src_t, new_t});
                }

                new_o = lean_alloc_small_object(sizeof(lean_promise_object));
                lean_set_st_header(new_o, LeanPromise, 0);
                lean_to_promise(new_o)->m_result = lean_to_task(new_t);
                break;
            }
            case LeanRef:
                lean_dec(root);
                { *err = "Refs cannot be copied"; return nullptr; }
            default:
                lean_internal_panic_unreachable();
            }
        }
        copies.insert({src, new_o});
        *slot = new_o;
    }
    return root;
}

extern "C" LEAN_EXPORT obj_res lean_runtime_deep_copy(b_obj_arg o) {
    char const * err = nullptr;
    object * r = deep_copy_core(o, false, &err);
    if (!r) return io_result_mk_error(err);
    return lean_io_result_mk_ok(r);
}

static object * request_write_barrier(b_obj_arg ref, obj_arg a);

/* Returns `a` with its objects of the heap of the current request copied to the main heap, for a
   value that is stored in a global table. */
extern "C" LEAN_EXPORT object * lean_request_copy_out(obj_arg a) {
    return request_write_barrier(lean_box(0), a);
}

/* A value `a` about to be stored in the reference `ref`. If the thread works for a request and
   `ref` is not an object of the request, the value outlives the request: its objects of the request
   heap are copied to the main heap. */
LEAN_REQUEST_NOINLINE static object * request_write_barrier(b_obj_arg ref, obj_arg a) {
    // also while the request is suspended, as for initializers: they store objects of the request,
    // such as names of its environment, in global tables
    // a recorded global cell is restored when the request ends
    if (!lean_is_scalar(ref) && lean_ptr_other(ref) == 1) return a;
    if (lean_is_scalar(a) || !lean_request_current() || lean_request_owns(ref) ||
        (!lean_is_st(a) && !lean_request_owns(a)))
        return a;
    char const * err = nullptr;
    object * r;
    {
        struct suspension {
            size_t m_token = lean_request_suspend();
            ~suspension() { lean_request_resume(m_token); }
        } guard;
        r = deep_copy_core(a, true, &err);
    }
    if (!r) {
        // cannot be copied (a task, a reference, ...); the value escapes
        if (g_request_escapes++ < 12)
            fprintf(stderr, "request heaps: value escapes: %s (root tag %u)\n", err, (unsigned)lean_ptr_tag(a));
        return a;
    }
    lean_dec(a);
    return r;
}

#if defined(__has_feature)
#if __has_feature(address_sanitizer)
#include <sanitizer/lsan_interface.h>
#endif
#endif

extern "C" LEAN_EXPORT obj_res lean_runtime_forget(obj_arg o) {
#if defined(__has_feature)
#if __has_feature(address_sanitizer)
    __lsan_ignore_object(o);
#endif
#endif
    return box(0);
}

extern "C" LEAN_EXPORT obj_res lean_runtime_release_free_memory() {
#ifdef LEAN_MIMALLOC
    mi_collect(true);
#endif
    return box(0);
}

extern "C" LEAN_EXPORT obj_res lean_option_get_or_block(obj_arg o_opt) {
    option_ref<object_ref> opt = option_ref<object_ref>(o_opt);
    if (opt) {
        return opt.get_val().steal();
    } else {
        lean_panic("PANIC: Promise.result!: promise has been dropped without ever being resolved",
          /* force_stderr */ true);
        // this is only reachable when using non-fatal panics
        while (true) {
            this_thread::sleep_for(std::chrono::seconds::max());
        }
    }
}

#if !defined(LEAN_WINDOWS) && !defined(LEAN_EMSCRIPTEN)
// Connects each closed standard stream to the null device. Otherwise the next descriptor to be opened,
// such as one of the event loop's, would take its number and be read, written and passed on to child
// processes as that stream.
static void open_closed_standard_streams() {
    for (int fd = STDIN_FILENO; fd <= STDERR_FILENO; fd++) {
        if (fcntl(fd, F_GETFD) == -1 && errno == EBADF) {
            // The lowest free descriptor is `fd`, unless another thread opens or closes one meanwhile.
            int null_fd = open("/dev/null", O_RDWR);
            if (null_fd > STDERR_FILENO) {
                close(null_fd);
            }
        }
    }
}
#endif

void initialize_io() {
#if !defined(LEAN_WINDOWS) && !defined(LEAN_EMSCRIPTEN)
    open_closed_standard_streams();
#endif
    g_io_handle_external_class = lean_register_external_class(io_handle_finalizer, io_handle_foreach);
#if defined(LEAN_WINDOWS)
    _setmode(_fileno(stdout), _O_BINARY);
    _setmode(_fileno(stderr), _O_BINARY);
    _setmode(_fileno(stdin), _O_BINARY);
#endif
    g_stream_stdout = lean_stream_of_handle(io_wrap_handle(stdout));
    mark_persistent(g_stream_stdout);
    g_stream_stderr = lean_stream_of_handle(io_wrap_handle(stderr));
    mark_persistent(g_stream_stderr);
    g_stream_stdin  = lean_stream_of_handle(io_wrap_handle(stdin));
    mark_persistent(g_stream_stdin);
#if !defined(LEAN_WINDOWS) && !defined(LEAN_EMSCRIPTEN)
    // We want to handle SIGPIPE ourselves
    lean_always_assert(signal(SIGPIPE, SIG_IGN) != SIG_ERR);
#endif
}

void finalize_io() {
}
}
