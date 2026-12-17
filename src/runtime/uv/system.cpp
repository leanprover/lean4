/*
Copyright (c) 2024 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Sofia Rodrigues
*/
#include <cerrno>
#include <climits>
#include <cstring>
#include <limits>
#include <memory>
#include <new>
#if !defined(LEAN_WINDOWS)
#include <unistd.h>
#endif
#include "runtime/uv/system.h"
#include "runtime/uv/util.h"
#ifdef LEAN_EMSCRIPTEN
#include <unistd.h>
#endif

namespace lean {
#ifndef LEAN_EMSCRIPTEN

namespace {

// A `uv_random` request. The callback fills `byte_array` and deletes it, and so does a failed submit.
struct random_req_t : uv_tracked_req {
    uv_random_t uv;
    owned_ref   byte_array;
};

}

/* Std.Internal.UV.System.getProcessTitle : IO String */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_get_process_title() {
    char stack_buffer[512];
    std::unique_ptr<char[]> heap_buffer;
    char* buffer = stack_buffer;
    size_t size = sizeof(stack_buffer);

    // libuv does not report the size the title needs, so the buffer doubles until it fits. The title
    // lives in the argv area, which exec limits to 1 MiB on macOS and 6 MiB on Linux. The bound ends
    // the doubling when `uv_setup_args` was never called (as in the `lean` binary), since libuv then
    // reports `UV_ENOBUFS` for every size.
    constexpr size_t max_size = 16 * 1024 * 1024;
    int result;
    while ((result = uv_get_process_title(buffer, size)) == UV_ENOBUFS && size < max_size) {
        size *= 2;
        heap_buffer.reset(new (std::nothrow) char[size]);
        if (!heap_buffer) {
            return io_result_mk_enomem();
        }
        buffer = heap_buffer.get();
    }
    if (result < 0) {
        return io_result_mk_uv_error(result);
    }
    return lean_io_result_mk_ok(lean_mk_string(buffer));
}

/* Std.Internal.UV.System.setProcessTitle : @& String → IO Unit */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_set_process_title(b_obj_arg title) {
    const char* title_str = lean_string_cstr(title);
    if (strlen(title_str) != lean_string_size(title) - 1) {
        return mk_embedded_nul_error(title);
    }
    int result = uv_set_process_title(title_str);
    if (result < 0) {
        return io_result_mk_uv_error(result);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

/* Std.Internal.UV.System.uptime : IO UInt64 */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_uptime() {
    double uptime;
    int result = uv_uptime(&uptime);
    if (result < 0) {
        return io_result_mk_uv_error(result);
    }
    return lean_io_result_mk_ok(lean_box_uint64((uint64_t)uptime));
}

/* Std.Internal.UV.System.osGetPid : IO UInt64 */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_getpid() {
    return lean_io_result_mk_ok(lean_box_uint64(uv_os_getpid()));
}

/* Std.Internal.UV.System.osGetPpid : IO UInt64 */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_getppid() {
    return lean_io_result_mk_ok(lean_box_uint64(uv_os_getppid()));
}

/* Std.Internal.UV.System.cpuInfo : IO (Array CPUInfo) */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_cpu_info() {
    uv_cpu_info_t* infos;
    int count;
    int result = uv_cpu_info(&infos, &count);
    if (result < 0) {
        return io_result_mk_uv_error(result);
    }
    uv_owned_array<uv_cpu_info_t, uv_free_cpu_info> cpus(infos, count);

    lean_object* lean_cpu_infos = lean_alloc_array(0, count);
    for (uv_cpu_info_t const & cpu : cpus) {
        lean_object* times = lean_alloc_ctor(0, 0, 40);
        lean_ctor_set_uint64(times, 0, cpu.cpu_times.user);
        lean_ctor_set_uint64(times, 8, cpu.cpu_times.nice);
        lean_ctor_set_uint64(times, 16, cpu.cpu_times.sys);
        lean_ctor_set_uint64(times, 24, cpu.cpu_times.idle);
        lean_ctor_set_uint64(times, 32, cpu.cpu_times.irq);

        lean_object* cpu_info = lean_alloc_ctor(0, 2, 8);
        lean_ctor_set(cpu_info, 0, lean_mk_string(cpu.model));
        lean_ctor_set(cpu_info, 1, times);
        lean_ctor_set_uint64(cpu_info, sizeof(void*)*2, (uint64_t)cpu.speed);

        lean_cpu_infos = lean_array_push(lean_cpu_infos, cpu_info);
    }
    return lean_io_result_mk_ok(lean_cpu_infos);
}

// A `ByteArray` holding the `size` bytes at `data`.
static lean_obj_res mk_byte_array(const char* data, size_t size) {
    lean_object* arr = lean_alloc_sarray(1, size, size);
    memcpy(lean_sarray_cptr(arr), data, size);
    return arr;
}

// Read a path out of a libuv getter that writes into a caller-supplied buffer.
//
// A path is not bounded by `PATH_MAX`: a directory nested past it is reachable by relative `chdir`,
// and the bound is 1024 on macOS against 4096 on Linux, so a fixed buffer makes the same directory
// work on one platform and fail on the other. libuv reports a buffer that is too small as
// `UV_ENOBUFS`, setting `*size` to what it needs; `uv_cwd` on POSIX instead forwards `getcwd`'s
// `UV_ERANGE` without setting `*size`, so that case grows the buffer itself.
static lean_obj_res uv_read_path(int (*get)(char*, size_t*)) {
    size_t capacity = PATH_MAX;

    // A getter that keeps asking for more stops here rather than growing without bound.
    while (capacity <= (1u << 20)) {
        std::unique_ptr<char[]> buffer(new (std::nothrow) char[capacity]);

        if (!buffer) {
            return io_result_mk_enomem();
        }

        size_t size = capacity;
        int result = get(buffer.get(), &size);

        if (result == UV_ENOBUFS || result == UV_ERANGE) {
            capacity = (result == UV_ENOBUFS && size > capacity) ? size : capacity * 2;
            continue;
        }

        if (result < 0) {
            return io_result_mk_uv_error(result);
        }

        // The getter sets `size` to the length of the path it wrote, excluding the terminating NUL.
        return lean_io_result_mk_ok(mk_byte_array(buffer.get(), size));
    }

    return io_result_mk_uv_error(UV_ENAMETOOLONG);
}

// `path` as the NUL-terminated string libuv takes. On failure returns null and sets `*err` to the
// `IO` result to return: memory ran out, or `path` holds a NUL, which every platform would read as
// its end.
static std::unique_ptr<char[]> path_cstr(b_obj_arg path, lean_obj_res* err) {
    const char* data = (const char*)lean_sarray_cptr(path);
    size_t size = lean_sarray_size(path);

    if (memchr(data, '\0', size) != nullptr) {
        lean_object* str = lean_mk_string_from_bytes(data, size);
        *err = mk_embedded_nul_error(str);
        lean_dec(str);
        return nullptr;
    }

    std::unique_ptr<char[]> out(new (std::nothrow) char[size + 1]);

    if (!out) {
        *err = io_result_mk_enomem();
        return nullptr;
    }

    memcpy(out.get(), data, size);
    out[size] = '\0';
    return out;
}

// The `IO` error for the libuv failure `result` on `path`, which it names decoded lossily.
static lean_obj_res io_result_mk_path_error(int result, b_obj_arg path) {
    const char* data = (const char*)lean_sarray_cptr(path);
    lean_object* str = lean_mk_string_from_bytes(data, lean_sarray_size(path));
    lean_obj_res err = lean_io_result_mk_error(lean_decode_uv_error(result, str));
    lean_dec(str);
    return err;
}

// Std.Internal.UV.System.cwd : IO ByteArray
extern "C" LEAN_EXPORT lean_obj_res lean_uv_cwd() {
    return uv_read_path(uv_cwd);
}

// Std.Internal.UV.System.chdir : @& ByteArray → IO Unit
extern "C" LEAN_EXPORT lean_obj_res lean_uv_chdir(b_obj_arg path) {
    lean_obj_res err;
    std::unique_ptr<char[]> path_str = path_cstr(path, &err);

    if (!path_str) {
        return err;
    }

    int result = uv_chdir(path_str.get());

    if (result < 0) {
        return io_result_mk_path_error(result, path);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

// Std.Internal.UV.System.osHomedir : IO ByteArray
extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_homedir() {
    return uv_read_path(uv_os_homedir);
}

// Std.Internal.UV.System.osTmpdir : IO ByteArray
extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_tmpdir() {
    return uv_read_path(uv_os_tmpdir);
}

/* Std.Internal.UV.System.osGetPasswd : IO PasswdInfo */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_get_passwd() {
    uv_passwd_t passwd;
    int result = uv_os_get_passwd(&passwd);
    if (result < 0) {
        return io_result_mk_uv_error(result);
    }
    // Frees the strings `passwd` points to, not `passwd` itself.
    std::unique_ptr<uv_passwd_t, decltype(&uv_os_free_passwd)> passwd_strings(&passwd, uv_os_free_passwd);

    lean_object* passwd_info = lean_alloc_ctor(0, 5, 0);
    lean_ctor_set(passwd_info, 0, lean_mk_string(passwd.username));
    lean_ctor_set(passwd_info, 1, passwd.uid != (unsigned long)(-1) ? mk_option_some(lean_box_uint64(passwd.uid)) : mk_option_none());
    lean_ctor_set(passwd_info, 2, passwd.gid != (unsigned long)(-1) ? mk_option_some(lean_box_uint64(passwd.gid)) : mk_option_none());
    lean_ctor_set(passwd_info, 3, passwd.shell ? mk_option_some(lean_mk_string(passwd.shell)) : mk_option_none());
    lean_ctor_set(passwd_info, 4, passwd.homedir ? mk_option_some(lean_mk_string(passwd.homedir)) : mk_option_none());
    return lean_io_result_mk_ok(passwd_info);
}

/* Std.Internal.UV.System.osGetGroup : @& Nat → IO (Option GroupInfo) */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_get_group(b_obj_arg gid_obj) {
#if UV_VERSION_HEX >= 0x012D00
#ifdef LEAN_WINDOWS
    (void)gid_obj;
    return lean_io_result_mk_error(lean_mk_io_error_unsupported_operation(ENOTSUP, mk_string("group lookup is not supported on Windows")));
#else
    // Checked before converting, which would wrap a larger id around to another group. On a 64-bit
    // host every 32-bit id is a scalar `Nat`.
    if (!lean_is_scalar(gid_obj) || lean_unbox(gid_obj) > std::numeric_limits<uv_uid_t>::max()) {
        return lean_io_result_mk_error(lean_mk_io_error_invalid_argument(EINVAL, mk_string("group id out of range")));
    }
    uv_uid_t gid = (uv_uid_t)lean_unbox(gid_obj);
    uv_group_t group;
    int result = uv_os_get_group(&group, gid);
    if (result == UV_ENOENT) {
        return lean_io_result_mk_ok(mk_option_none());
    }
    if (result < 0) {
        return io_result_mk_uv_error(result);
    }
    // Frees the strings `group` points to, not `group` itself.
    std::unique_ptr<uv_group_t, decltype(&uv_os_free_group)> group_strings(&group, uv_os_free_group);

    lean_object* members = lean_mk_empty_array();
    for (char ** member = group.members; member && *member != nullptr; member++) {
        members = lean_array_push(members, lean_mk_string(*member));
    }

    lean_object* group_info = lean_alloc_ctor(0, 2, 8);
    lean_ctor_set(group_info, 0, lean_mk_string(group.groupname));
    lean_ctor_set(group_info, 1, members);
    lean_ctor_set_uint64(group_info, sizeof(void*)*2, group.gid);
    return lean_io_result_mk_ok(mk_option_some(group_info));
#endif
#else
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv version at least 1.45.0 to invoke this.")
    );
#endif
}

/* Std.Internal.UV.System.osEnviron : IO (Array (String × String)) */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_environ() {
    uv_env_item_t* items;
    int count;
    int result = uv_os_environ(&items, &count);
    if (result < 0) {
        return io_result_mk_uv_error(result);
    }
    uv_owned_array<uv_env_item_t, uv_os_free_environ> env(items, count);

    lean_object* env_array = lean_mk_empty_array();
    for (uv_env_item_t const & item : env) {
        lean_object* pair = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(pair, 0, lean_mk_string(item.name));
        lean_ctor_set(pair, 1, lean_mk_string(item.value));
        env_array = lean_array_push(env_array, pair);
    }
    return lean_io_result_mk_ok(env_array);
}

// The value of the environment variable `name`, made into an object by `mk`, or `none` if it is unset
// or `name` cannot name one.
static lean_obj_res os_getenv(b_obj_arg name, lean_obj_res (*mk)(const char*, size_t)) {
    const char* name_str = lean_string_cstr(name);
    if (strlen(name_str) != lean_string_size(name) - 1 || !is_env_var_name(name_str)) {
        return lean_io_result_mk_ok(mk_option_none());
    }
    char stack_buffer[1024];
    std::unique_ptr<char[]> heap_buffer;
    char* buffer = stack_buffer;
    size_t size = sizeof(stack_buffer);

    int result = uv_os_getenv(name_str, buffer, &size);
    if (result == UV_ENOBUFS) {
        heap_buffer.reset(new (std::nothrow) char[size]);
        if (!heap_buffer) {
            return io_result_mk_enomem();
        }
        buffer = heap_buffer.get();
        result = uv_os_getenv(name_str, buffer, &size);
    }
    if (result == UV_ENOENT) {
        return lean_io_result_mk_ok(mk_option_none());
    }
    if (result < 0) {
        return io_result_mk_uv_error(result);
    }
    return lean_io_result_mk_ok(mk_option_some(mk(buffer, size)));
}

/* Std.Internal.UV.System.osGetenv : @& String → IO (Option String) */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_getenv(b_obj_arg name) {
    return os_getenv(name, lean_mk_string_from_bytes);
}

// Std.Internal.UV.System.osGetenvBytes : @& String → IO (Option ByteArray)
extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_getenv_bytes(b_obj_arg name) {
    return os_getenv(name, mk_byte_array);
}

/* Std.Internal.UV.System.osSetenv : @& String → @& String → IO Unit */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_setenv(b_obj_arg name, b_obj_arg value) {
    const char* name_str = lean_string_cstr(name);
    const char* value_str = lean_string_cstr(value);
    if (strlen(name_str) != lean_string_size(name) - 1) {
        return mk_embedded_nul_error(name);
    }
    if (strlen(value_str) != lean_string_size(value) - 1) {
        return mk_embedded_nul_error(value);
    }
    int result = uv_os_setenv(name_str, value_str);
    if (result < 0) {
        return io_result_mk_uv_error(result);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

/* Std.Internal.UV.System.osUnsetenv : @& String → IO Unit */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_unsetenv(b_obj_arg name) {
    const char* name_str = lean_string_cstr(name);
    if (strlen(name_str) != lean_string_size(name) - 1) {
        return mk_embedded_nul_error(name);
    }
    int result = uv_os_unsetenv(name_str);
    if (result < 0) {
        return io_result_mk_uv_error(result);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

/* Std.Internal.UV.System.osGetHostname : IO String */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_gethostname() {
    char hostname[UV_MAXHOSTNAMESIZE];
    size_t size = sizeof(hostname);
    int result = uv_os_gethostname(hostname, &size);
    if (result < 0) {
        return io_result_mk_uv_error(result);
    }
    return lean_io_result_mk_ok(lean_mk_string(hostname));
}

/* Std.Internal.UV.System.osGetPriority : UInt64 → IO Int64 */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_getpriority(uint64_t pid) {
    if (pid > (uint64_t)std::numeric_limits<uv_pid_t>::max()) {
        return lean_io_result_mk_error(lean_mk_io_error_invalid_argument(EINVAL, mk_string("process id out of range")));
    }
    int priority;
    int result = uv_os_getpriority(pid, &priority);
    if (result < 0) {
        return io_result_mk_uv_error(result);
    }
    return lean_io_result_mk_ok(lean_box_uint64(priority));
}

/* Std.Internal.UV.System.osSetPriority : UInt64 → Int64 → IO Unit */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_setpriority(uint64_t pid, int64_t priority) {
    if (pid > (uint64_t)std::numeric_limits<uv_pid_t>::max()) {
        return lean_io_result_mk_error(lean_mk_io_error_invalid_argument(EINVAL, mk_string("process id out of range")));
    }
    if (priority < std::numeric_limits<int>::min() || priority > std::numeric_limits<int>::max()) {
        return lean_io_result_mk_error(lean_mk_io_error_invalid_argument(EINVAL, mk_string("priority out of range")));
    }
    int result = uv_os_setpriority(pid, (int)priority);
    if (result < 0) {
        return io_result_mk_uv_error(result);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

/* Std.Internal.UV.System.osUname : IO UnameInfo */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_uname() {
    uv_utsname_t uname_info;
    int result = uv_os_uname(&uname_info);
    if (result < 0) {
        return io_result_mk_uv_error(result);
    }
    lean_object* uname = lean_alloc_ctor(0, 4, 0);
    lean_ctor_set(uname, 0, lean_mk_string(uname_info.sysname));
    lean_ctor_set(uname, 1, lean_mk_string(uname_info.release));
    lean_ctor_set(uname, 2, lean_mk_string(uname_info.version));
    lean_ctor_set(uname, 3, lean_mk_string(uname_info.machine));
    return lean_io_result_mk_ok(uname);
}

/* Std.Internal.UV.System.hrtime : IO UInt64 */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_hrtime() {
    return lean_io_result_mk_ok(lean_box_uint64(uv_hrtime()));
}

/* Std.Internal.UV.System.random : UInt64 → IO (IO.Promise (Except IO.Error ByteArray)) */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_random(uint64_t size) {
    // libuv rejects larger requests with `UV_E2BIG`; checking first avoids allocating the array.
    if (size > 0x7FFFFFFF) {
        return io_result_mk_uv_error(UV_E2BIG);
    }

    random_req_t* req = new (std::nothrow) random_req_t;
    if (req == nullptr) {
        return io_result_mk_enomem();
    }
    req->uv.data = req;
    req->byte_array = owned_ref(lean_alloc_sarray(1, 0, size));

    auto on_random = [](uv_random_t* uv, int status, void* buf, size_t buflen) {
        std::unique_ptr<random_req_t> req(static_cast<random_req_t*>(uv->data));
        req->unlink();

        if (status < 0 || req->promise.get() == nullptr) {
            resolve_with_code(status, req->promise.get());
        } else {
            lean_sarray_set_size(req->byte_array.get(), buflen);
            lean_promise_resolve(mk_except_ok(req->byte_array.release()), req->promise.get());
        }
    };

    return start_tracked(req, [&] {
        return uv_random(global_ev.m_loop, &req->uv, lean_sarray_cptr(req->byte_array.get()), size, 0, on_random);
    });
}

static inline uint64_t timeval_to_millis(uv_timeval_t t) {
        return (uint64_t)t.tv_sec * 1000 + (uint64_t)t.tv_usec / 1000;
}

/* Std.Internal.UV.System.getrusage : IO RUsage */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_getrusage() {
    uv_rusage_t usage;
    int result = uv_getrusage(&usage);
    if (result < 0) {
        return io_result_mk_uv_error(result);
    }

    lean_object* r = lean_alloc_ctor(0, 0, 16 * sizeof(uint64_t));
    lean_ctor_set_uint64(r, 0 * sizeof(uint64_t), timeval_to_millis(usage.ru_utime));
    lean_ctor_set_uint64(r, 1 * sizeof(uint64_t), timeval_to_millis(usage.ru_stime));
    lean_ctor_set_uint64(r, 2 * sizeof(uint64_t), usage.ru_maxrss);
    lean_ctor_set_uint64(r, 3 * sizeof(uint64_t), usage.ru_ixrss);
    lean_ctor_set_uint64(r, 4 * sizeof(uint64_t), usage.ru_idrss);
    lean_ctor_set_uint64(r, 5 * sizeof(uint64_t), usage.ru_isrss);
    lean_ctor_set_uint64(r, 6 * sizeof(uint64_t), usage.ru_minflt);
    lean_ctor_set_uint64(r, 7 * sizeof(uint64_t), usage.ru_majflt);
    lean_ctor_set_uint64(r, 8 * sizeof(uint64_t), usage.ru_nswap);
    lean_ctor_set_uint64(r, 9 * sizeof(uint64_t), usage.ru_inblock);
    lean_ctor_set_uint64(r, 10 * sizeof(uint64_t), usage.ru_oublock);
    lean_ctor_set_uint64(r, 11 * sizeof(uint64_t), usage.ru_msgsnd);
    lean_ctor_set_uint64(r, 12 * sizeof(uint64_t), usage.ru_msgrcv);
    lean_ctor_set_uint64(r, 13 * sizeof(uint64_t), usage.ru_nsignals);
    lean_ctor_set_uint64(r, 14 * sizeof(uint64_t), usage.ru_nvcsw);
    lean_ctor_set_uint64(r, 15 * sizeof(uint64_t), usage.ru_nivcsw);

    return lean_io_result_mk_ok(r);
}

/* Std.Internal.UV.System.exePath : IO String */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_exepath() {
    char buffer[PATH_MAX];
    size_t size = sizeof(buffer);
    int result = uv_exepath(buffer, &size);
    if (result < 0) {
        return io_result_mk_uv_error(result);
    }
    return lean_io_result_mk_ok(lean_mk_string(buffer));
}

/* Std.Internal.UV.System.freeMemory : IO UInt64 */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_get_free_memory() {
    return lean_io_result_mk_ok(lean_box_uint64(uv_get_free_memory()));
}

/* Std.Internal.UV.System.totalMemory : IO UInt64 */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_get_total_memory() {
    return lean_io_result_mk_ok(lean_box_uint64(uv_get_total_memory()));
}

/* Std.Internal.UV.System.constrainedMemory : IO UInt64 */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_get_constrained_memory() {
    return lean_io_result_mk_ok(lean_box_uint64(uv_get_constrained_memory()));
}

/* Std.Internal.UV.System.availableMemory : IO UInt64 */
extern "C" LEAN_EXPORT lean_obj_res lean_uv_get_available_memory() {
#if UV_VERSION_HEX >= 0x012D00
    return lean_io_result_mk_ok(lean_box_uint64(uv_get_available_memory()));
#else
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv version at least 1.45.0 to invoke this.")
    );
#endif
}

// Runs `fs_call` (`uv_fs_realpath` or `uv_fs_readlink`) on `path` and returns the path it yields.
static lean_obj_res uv_fs_path_result(
    b_obj_arg path, int (*fs_call)(uv_loop_t*, uv_fs_t*, const char*, uv_fs_cb)
) {
    lean_obj_res err;
    std::unique_ptr<char[]> path_str = path_cstr(path, &err);

    if (!path_str) {
        return err;
    }

    uv_fs_t req;
    int result = fs_call(nullptr, &req, path_str.get(), nullptr);

    if (result < 0) {
        uv_fs_req_cleanup(&req);
        return io_result_mk_path_error(result, path);
    }

    const char* out_str = (const char*)req.ptr;
    lean_object* out = mk_byte_array(out_str, strlen(out_str));
    uv_fs_req_cleanup(&req);
    return lean_io_result_mk_ok(out);
}

// Std.Internal.UV.System.realPath : @& ByteArray → IO ByteArray
extern "C" LEAN_EXPORT lean_obj_res lean_uv_realpath(b_obj_arg path) {
    return uv_fs_path_result(path, uv_fs_realpath);
}

// The entry kinds `readDir` and `lstatKind` report: 1 file, 2 directory, 3 symbolic link, 4 anything
// else. `readDir` reports 0 for a kind the file system did not record, `lstatKind` for a missing name.
static uint8_t entry_kind_of_mode(uint64_t mode) {
    switch (mode & S_IFMT) {
    case S_IFREG: return 1;
    case S_IFDIR: return 2;
    case S_IFLNK: return 3;
    default: return 4;
    }
}

static uint8_t entry_kind_of_dirent(uv_dirent_type_t type) {
    switch (type) {
    case UV_DIRENT_UNKNOWN: return 0;
    case UV_DIRENT_FILE: return 1;
    case UV_DIRENT_DIR: return 2;
    case UV_DIRENT_LINK: return 3;
    default: return 4;
    }
}

// Std.Internal.UV.System.readDir : @& ByteArray → IO (Array (ByteArray × UInt8))
extern "C" LEAN_EXPORT lean_obj_res lean_uv_read_dir(b_obj_arg path) {
    lean_obj_res err;
    std::unique_ptr<char[]> path_str = path_cstr(path, &err);

    if (!path_str) {
        return err;
    }

    uv_fs_t req;
    int result = uv_fs_scandir(nullptr, &req, path_str.get(), 0, nullptr);

    if (result < 0) {
        uv_fs_req_cleanup(&req);
        return io_result_mk_path_error(result, path);
    }

    // libuv leaves out `.` and `..`.
    lean_object* entries = lean_alloc_array(0, result);
    uv_dirent_t entry;

    while ((result = uv_fs_scandir_next(&req, &entry)) != UV_EOF) {
        if (result < 0) {
            lean_dec(entries);
            uv_fs_req_cleanup(&req);
            return io_result_mk_path_error(result, path);
        }
        lean_object* pair = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(pair, 0, mk_byte_array(entry.name, strlen(entry.name)));
        lean_ctor_set(pair, 1, lean_box(entry_kind_of_dirent(entry.type)));
        entries = lean_array_push(entries, pair);
    }

    uv_fs_req_cleanup(&req);
    return lean_io_result_mk_ok(entries);
}

// Std.Internal.UV.System.lstatKind : @& ByteArray → IO UInt8
extern "C" LEAN_EXPORT lean_obj_res lean_uv_lstat_kind(b_obj_arg path) {
    lean_obj_res err;
    std::unique_ptr<char[]> path_str = path_cstr(path, &err);

    if (!path_str) {
        return err;
    }

    uv_fs_t req;
    int result = uv_fs_lstat(nullptr, &req, path_str.get(), nullptr);

    if (result < 0) {
        uv_fs_req_cleanup(&req);
        if (result == UV_ENOENT) {
            return lean_io_result_mk_ok(lean_box(0));
        }
        return io_result_mk_path_error(result, path);
    }

    uint8_t kind = entry_kind_of_mode(req.statbuf.st_mode);
    uv_fs_req_cleanup(&req);
    return lean_io_result_mk_ok(lean_box(kind));
}

// Std.Internal.UV.System.readLink : @& ByteArray → IO ByteArray
extern "C" LEAN_EXPORT lean_obj_res lean_uv_readlink(b_obj_arg path) {
    return uv_fs_path_result(path, uv_fs_readlink);
}

// Std.Internal.UV.System.isExecutableFile : @& ByteArray → IO Bool
extern "C" LEAN_EXPORT lean_obj_res lean_uv_is_executable_file(b_obj_arg path) {
    lean_obj_res err;
    std::unique_ptr<char[]> path_str = path_cstr(path, &err);

    if (!path_str) {
        return err;
    }

    uv_fs_t req;
    int result = uv_fs_stat(nullptr, &req, path_str.get(), nullptr);
    bool regular = result >= 0 && (req.statbuf.st_mode & S_IFMT) == S_IFREG;
    uv_fs_req_cleanup(&req);

    if (!regular) {
        return lean_io_result_mk_ok(lean_box(false));
    }

    // On Windows libuv ignores `X_OK`, so this only asks whether the file exists.
    result = uv_fs_access(nullptr, &req, path_str.get(), X_OK, nullptr);
    uv_fs_req_cleanup(&req);
    return lean_io_result_mk_ok(lean_box(result == 0));
}

#else

// Std.Internal.UV.System.getProcessTitle : IO String
extern "C" LEAN_EXPORT lean_obj_res lean_uv_get_process_title() {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

// Std.Internal.UV.System.setProcessTitle : @& String → IO Unit
extern "C" LEAN_EXPORT lean_obj_res lean_uv_set_process_title(b_obj_arg title) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

// Std.Internal.UV.System.uptime : IO UInt64
extern "C" LEAN_EXPORT lean_obj_res lean_uv_uptime() {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

// Std.Internal.UV.System.osGetPid : IO UInt64
extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_getpid() {
    return lean_io_result_mk_ok(lean_box_uint64(static_cast<uint64_t>(getpid())));
}

// Std.Internal.UV.System.osGetPpid : IO UInt64
extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_getppid() {
    return lean_io_result_mk_ok(lean_box_uint64(static_cast<uint64_t>(getppid())));
}

// Std.Internal.UV.System.cpuInfo : IO (Array CPUInfo)
extern "C" LEAN_EXPORT lean_obj_res lean_uv_cpu_info() {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

// Std.Internal.UV.System.cwd : IO ByteArray
extern "C" LEAN_EXPORT lean_obj_res lean_uv_cwd() {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

// Std.Internal.UV.System.chdir : @& ByteArray → IO Unit
extern "C" LEAN_EXPORT lean_obj_res lean_uv_chdir(b_obj_arg path) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

// Std.Internal.UV.System.osHomedir : IO ByteArray
extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_homedir() {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

// Std.Internal.UV.System.osTmpdir : IO ByteArray
extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_tmpdir() {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

// Std.Internal.UV.System.osGetPasswd : IO PasswdInfo
extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_get_passwd() {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

// Std.Internal.UV.System.osGetGroup : @& Nat → IO (Option GroupInfo)
extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_get_group(b_obj_arg gid) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

// Std.Internal.UV.System.osEnviron : IO (Array (String × String))
extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_environ() {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

// Std.Internal.UV.System.osGetenv : @& String → IO (Option String)
extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_getenv(b_obj_arg name) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

// Std.Internal.UV.System.osGetenvBytes : @& String → IO (Option ByteArray)
extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_getenv_bytes(b_obj_arg name) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

// Std.Internal.UV.System.osSetenv : @& String → @& String → IO Unit
extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_setenv(b_obj_arg name, b_obj_arg value) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

// Std.Internal.UV.System.osUnsetenv : @& String → IO Unit
extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_unsetenv(b_obj_arg name) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

// Std.Internal.UV.System.osGetHostname : IO String
extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_gethostname() {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

// Std.Internal.UV.System.osGetPriority : UInt64 → IO Int
extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_getpriority(uint64_t pid) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

// Std.Internal.UV.System.osSetPriority : UInt64 → Int64 → IO Unit
extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_setpriority(uint64_t pid, int64_t priority) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

// Std.Internal.UV.System.osUname : IO UnameInfo
extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_uname() {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

// Std.Internal.UV.System.hrtime : IO UInt64
extern "C" LEAN_EXPORT lean_obj_res lean_uv_hrtime() {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

// Std.Internal.UV.System.random : UInt64 → IO (IO.Promise (Except IO.Error ByteArray))
extern "C" LEAN_EXPORT lean_obj_res lean_uv_random(uint64_t size) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

// Std.Internal.UV.System.getrusage : IO RUsage
extern "C" LEAN_EXPORT lean_obj_res lean_uv_getrusage() {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}
// Std.Internal.UV.System.exePath : IO String
extern "C" LEAN_EXPORT lean_obj_res lean_uv_exepath() {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}
// Std.Internal.UV.System.freeMemory : IO UInt64
extern "C" LEAN_EXPORT lean_obj_res lean_uv_get_free_memory() {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}
// Std.Internal.UV.System.totalMemory : IO UInt64
extern "C" LEAN_EXPORT lean_obj_res lean_uv_get_total_memory() {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}
// Std.Internal.UV.System.constrainedMemory : IO UInt64
extern "C" LEAN_EXPORT lean_obj_res lean_uv_get_constrained_memory() {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}
// Std.Internal.UV.System.availableMemory : IO UInt64
extern "C" LEAN_EXPORT lean_obj_res lean_uv_get_available_memory() {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

// Std.Internal.UV.System.realPath : @& ByteArray → IO ByteArray
extern "C" LEAN_EXPORT lean_obj_res lean_uv_realpath(b_obj_arg path) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

// Std.Internal.UV.System.readDir : @& ByteArray → IO (Array (ByteArray × UInt8))
extern "C" LEAN_EXPORT lean_obj_res lean_uv_read_dir(b_obj_arg path) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

// Std.Internal.UV.System.lstatKind : @& ByteArray → IO UInt8
extern "C" LEAN_EXPORT lean_obj_res lean_uv_lstat_kind(b_obj_arg path) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

// Std.Internal.UV.System.readLink : @& ByteArray → IO ByteArray
extern "C" LEAN_EXPORT lean_obj_res lean_uv_readlink(b_obj_arg path) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

// Std.Internal.UV.System.isExecutableFile : @& ByteArray → IO Bool
extern "C" LEAN_EXPORT lean_obj_res lean_uv_is_executable_file(b_obj_arg path) {
    lean_always_assert(
        false && ("Please build a version of Lean4 with libuv to invoke this.")
    );
}

#endif
}
