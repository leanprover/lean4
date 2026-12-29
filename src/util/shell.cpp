/*
Copyright (c) 2013 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#include <iostream>
#include <fstream>
#include <signal.h>
#include <cctype>
#include <cstdlib>
#include <string>
#include <utility>
#include <vector>
#include <set>
#include "runtime/stackinfo.h"
#include "runtime/interrupt.h"
#include "runtime/memory.h"
#include "runtime/thread.h"
#include "runtime/debug.h"
#include "runtime/sstream.h"
#include "runtime/array_ref.h"
#include "runtime/object_ref.h"
#include "runtime/option_ref.h"
#include "runtime/utf8.h"
#include "runtime/uv/event_loop.h"
#include "util/macros.h"
#include "util/io.h"
#include "util/options.h"
#include "util/option_declarations.h"
#include "library/elab_environment.h"
#include "kernel/kernel_exception.h"
#include "kernel/trace.h"
#include "library/dynlib.h"
#include "library/formatter.h"
#include "library/module.h"
#include "library/time_task.h"
#include "library/util.h"
#include "library/print.h"
#include "initialize/init.h"
#include "library/ir_interpreter.h"
#ifdef _MSC_VER
#include <io.h>
#define STDOUT_FILENO 1
#else
#include <getopt.h>
#include <unistd.h>
#endif
#if defined(LEAN_EMSCRIPTEN)
#include <emscripten.h>
#endif
#include "githash.h" // NOLINT

#ifdef LEAN_WINDOWS
#include <windows.h>
#endif

#ifdef _MSC_VER
// extremely simple implementation of getopt.h
enum arg_opt { no_argument, required_argument, optional_argument };

struct option {
    const char name[20];
    arg_opt has_arg;
    int *flag;
    char val;
};

static char *optarg;
static int optind = 1;

int getopt_long(int argc, char *in_argv[], const char *optstring, const option *opts, int *index) {
    optarg = nullptr;
    if (optind >= argc)
        return -1;

    char *argv = in_argv[optind];
    if (argv[0] != '-') {
        // find first -opt if any
        int i = optind;
        bool found = false;
        for (; i < argc; ++i) {
            if (in_argv[i][0] == '-') {
                found = true;
                break;
            }
        }
        if (!found)
            return -1;
        auto next = in_argv[i];
        // FIXME: this doesn't account for long options with arguments like --foo arg
        memmove(&in_argv[optind + 1], &in_argv[optind], (i - optind) * sizeof(argv));
        argv = in_argv[optind] = next;
    }
    ++optind;

    // long option
    if (argv[1] == '-') {
        auto eq = strchr(argv, '=');
        size_t sz = (eq ? (eq - argv) : strlen(argv)) - 2;
        for (auto I = opts; *I->name; ++I) {
            if (!strncmp(I->name, argv + 2, sz) && I->name[sz] == '\0') {
                assert(!I->flag);
                switch (I->has_arg) {
                case no_argument:
                    if (eq) {
                        std::cerr << in_argv[0] << ": option doesn't take an argument -- " << I->name << std::endl;
                        return '?';
                    }
                    break;
                case required_argument:
                    if (eq) {
                        optarg = eq + 1;
                    } else {
                        if (optind >= argc) {
                            std::cerr << in_argv[0] << ": option requires an argument -- " << I->name << std::endl;
                            return '?';
                        }
                        optarg = in_argv[optind++];
                    }
                    break;
                case optional_argument:
                    if (eq) {
                        optarg = eq + 1;
                    }
                    break;
                }
                if (index)
                  *index = I - opts;
                return I->val;
            }
        }
        return '?';
    } else {
        auto opt = strchr(optstring, argv[1]);
        if (!opt)
            return '?';

        if (opt[1] == ':') {
            if (argv[2] == '\0') {
                if (optind < argc) {
                    optarg = in_argv[optind++];
                } else {
                    std::cerr << in_argv[0] << ": option requires an argument -- " << *opt << std::endl;
                    return '?';
                }
            } else {
                optarg = argv + 2;
            }
        }
        return *opt;
    }
}
#endif

using namespace lean; // NOLINT

static struct option g_long_options[] = {
    {"version",      no_argument,       0, 'v'},
    {"help",         no_argument,       0, 'h'},
    {"githash",      no_argument,       0, 'g'},
    {"short-version", no_argument,      0, 'V'},
    {"run",          no_argument,       0, 'r'},
    {"o",            optional_argument, 0, 'o'},
    {"i",            optional_argument, 0, 'i'},
    {"stdin",        no_argument,       0, 'I'},
    {"root",         required_argument, 0, 'R'},
    {"memory",       required_argument, 0, 'M'},
    {"trust",        required_argument, 0, 't'},
    {"profile",      no_argument,       0, 'P'},
    {"stats",        no_argument,       0, 'a'},
    {"quiet",        no_argument,       0, 'q'},
    {"deps",         no_argument,       0, 'd'},
    {"src-deps",     no_argument,       0, 'O'},
    {"deps-json",    no_argument,       0, 'N'},
    {"timeout",      optional_argument, 0, 'T'},
    {"c",            optional_argument, 0, 'c'},
    {"bc",           optional_argument, 0, 'b'},
    {"features",     no_argument,       0, 'f'},
    {"exitOnPanic",  no_argument,       0, 'e'},
#if defined(LEAN_MULTI_THREAD)
    {"threads",      required_argument, 0, 'j'},
    {"tstack",       required_argument, 0, 's'},
    {"server",       no_argument,       0, 'S'},
    {"worker",       no_argument,       0, 'W'},
    {"build-worker", optional_argument, 0, 'K'},
#endif
    {"plugin",       required_argument, 0, 'p'},
    {"load-dynlib",  required_argument, 0, 'l'},
    {"setup",        required_argument, 0, 'u'},
    {"error",        required_argument, 0, 'E'},
    {"json",         no_argument,       0, 'J'},
    {"print-prefix", no_argument,       0, 'x'},
    {"print-libdir", no_argument,       0, 'L'},
    {"incr-save",    required_argument, 0, 'Y'},
    {"incr-load",    required_argument, 0, 'Z'},
    {"incr-header-save", required_argument, 0, 'H'},
#ifdef LEAN_DEBUG
    {"debug",        required_argument, 0, 'B'},
#endif
    {0, 0, 0, 0}
};

static char const * g_opt_str =
    "PdD:o:i:b:c:C:qgvVht:012j:012rR:M:012T:012ap:eE:Y:Z:H:"
#if defined(LEAN_MULTI_THREAD)
    "s:012"
#endif
; // NOLINT

namespace lean {
extern "C" obj_res lean_shell_main(obj_arg args, obj_arg shell_opts);
int run_shell_main(int argc, char* argv[], object_ref const & shell_opts) {
    list_ref<string_ref> args;
    while (argc > 0) {
        argc--;
        args = list_ref<string_ref>(string_ref(argv[argc]), args);
    }
    return get_io_uint32_result(lean_shell_main(
        args.steal(),
        shell_opts.to_obj_arg()
    ));
}

extern "C" object* lean_init_search_path();
void init_search_path() {
    consume_io_result(lean_init_search_path());
}

extern "C" obj_res lean_shell_options_mk(obj_arg);
object_ref mk_shell_options() {
    return object_ref(lean_shell_options_mk(box(0)));
}

extern "C" obj_res lean_shell_options_process(obj_arg shell_opts, uint32 opt, obj_arg opt_arg);
bool process_shell_option(object_ref & shell_opts, int opt, char const * optarg, int & rc) {
    auto optarg_ref = optarg ? mk_option_some(mk_string(optarg)) : mk_option_none();
    auto r = lean_shell_options_process(shell_opts.steal(), opt, optarg_ref);
    if (io_result_is_ok(r)) {
        shell_opts = object_ref(io_result_get_value(r), true);
        dec_ref(r);
        return false;
    } else {
        rc = unbox_uint32(io_result_get_error(r));
        dec_ref(r);
        return true;
    }
}

extern "C" uint8 lean_shell_options_get_run(obj_arg shell_opts);
bool get_shell_run(object_ref const & shell_opts) {
    return lean_shell_options_get_run(shell_opts.to_obj_arg());
}

extern "C" uint8 lean_shell_options_get_profiler(obj_arg shell_opts);
bool get_shell_profiler(object_ref const & shell_opts) {
    return lean_shell_options_get_profiler(shell_opts.to_obj_arg());
}

extern "C" uint32 lean_shell_options_get_num_threads(obj_arg shell_opts);
unsigned get_shell_num_threads(object_ref const & shell_opts) {
    return lean_shell_options_get_num_threads(shell_opts.to_obj_arg());
}
}

extern "C" object * lean_enable_initializer_execution();

namespace lean {
extern void (*g_lean_report_task_get_blocked_time)(std::chrono::nanoseconds);
}
static bool trace_task_get_blocked = getenv("LEAN_TRACE_TASK_GET_BLOCKED") != nullptr;
static void report_task_get_blocked_time(std::chrono::nanoseconds d) {
    if (has_no_block_profiling_task()) {
        report_profiling_time("blocked (unaccounted)", d);
        exclude_profiling_time_from_current_task(d);
        if (trace_task_get_blocked) {
            sstream ss;
            ss << "Task.get blocked for " << std::chrono::duration_cast<std::chrono::duration<float, std::milli>>(d).count() << "ms";
            // using a panic for reporting is a bit of a hack, but good enough for this
            // `lean`-specific use case
            lean_panic(ss.str().c_str(), /* force stderr */ true);
        }
    }
}

namespace lean {
/* PROTOTYPE (shared build process): build sessions.

   A build tool that promises that no existing `.olean` file changes for some time sets
   `LEAN_BUILD_SESSION=<dir>` for the `lean` processes of the build and holds an exclusive lock on
   `<dir>/session.lock` for that time. A `lean` process that sees the variable forwards its
   command line to a long-lived `lean --build-worker=<dir>/w<i>.sock` process of the session,
   which it starts if needed, and relays the result. If anything goes wrong, or the worker
   declines, the process continues as a regular `lean` process. `LEAN_BUILD_WORKERS` is the
   number of workers of a session. A worker exits when the lock is released.

   Request: cwd and arguments as length-prefixed strings after a count.
   Response: status (0 done, 1 declined), exit code, stdout, stderr. */
#if !defined(LEAN_WINDOWS) && !defined(LEAN_EMSCRIPTEN)
}
#include <poll.h>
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

static int connect_unix(std::string const & path) {
    if (build_session_tcp()) {
        FILE * f = fopen(path.c_str(), "r");
        if (!f) return -1;
        int port = 0;
        int n = fscanf(f, "%d", &port);
        fclose(f);
        if (n != 1) return -1;
        int fd = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
        if (fd < 0) return -1;
        struct sockaddr_in addr;
        memset(&addr, 0, sizeof(addr));
        addr.sin_family = AF_INET;
        addr.sin_port = htons(static_cast<uint16_t>(port));
        addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
        if (connect(fd, reinterpret_cast<struct sockaddr *>(&addr), sizeof(addr)) != 0) {
            close(fd);
            return -1;
        }
        return fd;
    }
    struct sockaddr_un addr;
    if (path.size() >= sizeof(addr.sun_path)) return -1;
    int fd = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0);
    if (fd < 0) return -1;
    memset(&addr, 0, sizeof(addr));
    addr.sun_family = AF_UNIX;
    strcpy(addr.sun_path, path.c_str());
    if (connect(fd, reinterpret_cast<struct sockaddr *>(&addr), sizeof(addr)) != 0) {
        close(fd);
        return -1;
    }
    return fd;
}

/* Connects to the worker at `sock`, starting it first if it does not run. */
static int connect_or_spawn_build_worker(std::string const & sock) {
    int fd = connect_unix(sock);
    if (fd >= 0) return fd;
    // one client starts the worker; the others wait here
    int lock_fd = open((sock + ".lock").c_str(), O_CREAT | O_RDWR | O_CLOEXEC, 0600);
    if (lock_fd < 0) return -1;
    if (flock(lock_fd, LOCK_EX) != 0) { close(lock_fd); return -1; }
    fd = connect_unix(sock);
    if (fd < 0) {
        unlink(sock.c_str());
        pid_t pid = fork();
        if (pid == 0) {
            // The worker outlives this client. `lock_fd` is closed on exec.
            setsid();
            int null_fd = open("/dev/null", O_RDONLY);
            int log_fd = open((sock + ".log").c_str(), O_CREAT | O_WRONLY | O_APPEND, 0600);
            if (null_fd >= 0) dup2(null_fd, 0);
            if (log_fd >= 0) { dup2(log_fd, 1); dup2(log_fd, 2); }
            // In particular, the worker must not inherit the session lock of the build tool.
            for (int i = 3; i < 4096; i++) close(i);
            std::string arg = "--build-worker=" + sock;
            char * const args[] = { const_cast<char *>("lean"), const_cast<char *>(arg.c_str()), nullptr };
            char exe[4096];
            ssize_t n = readlink("/proc/self/exe", exe, sizeof(exe) - 1);
            if (n <= 0) _exit(127);
            exe[n] = 0;
            execv(exe, args);
            _exit(127);
        }
        if (pid > 0) {
            // wait until the worker listens, which takes as long as its initialization
            for (unsigned i = 0; i < 4000 && fd < 0; i++) {
                usleep(2500);
                fd = connect_unix(sock);
                int status;
                if (fd < 0 && waitpid(pid, &status, WNOHANG) == pid) break;
            }
        }
    }
    flock(lock_fd, LOCK_UN);
    close(lock_fd);
    return fd;
}

/* Runs this command line in a worker of the build session, if there is one and it accepts the
   request. Returns false if this process has to do the work itself. Must not have written any
   output in that case. */
static bool run_in_build_session(int argc, char ** argv, int & rc) {
    char const * dir = getenv("LEAN_BUILD_SESSION");
    if (!dir || !*dir || argc < 2) return false;
    // only elaborations of a file from disk
    static char const * const unsupported_long[] = {
        "--server", "--worker", "--build-worker", "--run", "--stdin", "--deps", "--src-deps",
        "--version", "--help", "--githash", "--short-version", "--features", "--print-",
        "--incr-", "--plugin", "--load-dynlib", "--threads", "--tstack", "--memory", "--timeout",
        "--profile", "--stats", "--debug", "--exitOnPanic"
    };
    static char const * unsupported_short = "vhgVfrIdjsMTPapleYZHBON";
    uint64_t h = 1469598103934665603ULL;
    for (int i = 1; i < argc; i++) {
        char const * arg = argv[i];
        if (arg[0] == '-' && arg[1] == '-') {
            for (char const * u : unsupported_long)
                if (strncmp(arg, u, strlen(u)) == 0)
                    return false;
        } else if (arg[0] == '-' && arg[1] != 0 && strchr(unsupported_short, arg[1])) {
            return false;
        }
        for (char const * c = arg; *c; c++) { h ^= static_cast<unsigned char>(*c); h *= 1099511628211ULL; }
    }
    unsigned num_workers = 1;
    if (char const * n = getenv("LEAN_BUILD_WORKERS")) {
        int v = atoi(n);
        if (v > 1) num_workers = v;
    }
    size_t worker = h % num_workers;
    if (char const * e = getenv("LEAN_BUILD_WORKERS_EXCLUSIVE")) {
        // A worker serves one request at a time: take the first free one, and hold it until this
        // process exits. With as many workers as parallel build steps, one is always free.
        if (*e) {
            bool found = false;
            for (unsigned i = 0; i < num_workers && !found; i++) {
                std::string busy = std::string(dir) + "/w" + std::to_string(i) + ".busy";
                int busy_fd = open(busy.c_str(), O_CREAT | O_RDWR | O_CLOEXEC, 0600);
                if (busy_fd < 0) continue;
                if (flock(busy_fd, LOCK_EX | LOCK_NB) == 0) {
                    worker = i;
                    found = true;
                } else {
                    close(busy_fd);
                }
            }
            if (!found) {
                std::string busy = std::string(dir) + "/w" + std::to_string(worker) + ".busy";
                int busy_fd = open(busy.c_str(), O_CREAT | O_RDWR | O_CLOEXEC, 0600);
                if (busy_fd >= 0) flock(busy_fd, LOCK_EX);
            }
        }
    }
    std::string sock = std::string(dir) + "/w" + std::to_string(worker) + ".sock";
    int fd = connect_or_spawn_build_worker(sock);
    if (fd < 0) return false;
    char cwd[4096];
    bool ok = getcwd(cwd, sizeof(cwd)) != nullptr
        && write_u32(fd, static_cast<uint32_t>(argc))
        && write_str(fd, cwd, strlen(cwd));
    for (int i = 1; ok && i < argc; i++)
        ok = write_str(fd, argv[i], strlen(argv[i]));
    uint32_t status = 1, code = 1;
    std::string out, err;
    ok = ok && read_u32(fd, status) && read_u32(fd, code) && read_str(fd, out) && read_str(fd, err);
    close(fd);
    if (!ok || status != 0) return false;
    write_all(1, out.data(), out.size());
    write_all(2, err.data(), err.size());
    rc = static_cast<int>(code);
    return true;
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
#else
static bool run_in_build_session(int, char **, int &) { return false; }
extern "C" LEAN_EXPORT obj_res lean_build_worker_listen(b_obj_arg) { return io_result_mk_error("build worker: unsupported platform"); }
extern "C" LEAN_EXPORT obj_res lean_build_worker_accept(uint32_t) { return io_result_mk_error("build worker: unsupported platform"); }
extern "C" LEAN_EXPORT obj_res lean_build_worker_recv(uint32_t) { return io_result_mk_error("build worker: unsupported platform"); }
extern "C" LEAN_EXPORT obj_res lean_build_worker_send(uint32_t, uint32_t, uint32_t, b_obj_arg, b_obj_arg) { return io_result_mk_error("build worker: unsupported platform"); }
#endif
}

extern "C" LEAN_EXPORT int lean_main(int argc, char ** argv) {
#ifdef LEAN_EMSCRIPTEN
    // When running in command-line mode under Node.js, we make system directories available in the virtual filesystem.
    // This mode is used to compile 32-bit oleans.
    EM_ASM(
        if ((typeof process === "undefined") || (process.release.name !== "node")) {
            throw new Error("The Lean command-line driver can only run under Node.js. For the embeddable WASM library, see lean_wasm.cpp.");
        }

        var lean_path = process.env["LEAN_PATH"];
        if (lean_path) {
            ENV["LEAN_PATH"] = lean_path;
        }

        // We cannot mount /, see https://github.com/emscripten-core/emscripten/issues/2040
        FS.mount(NODEFS, { root: "/home" }, "/home");
        FS.mount(NODEFS, { root: "/tmp" }, "/tmp");
        FS.chdir(process.cwd());
    );
#elif defined(LEAN_WINDOWS)
    // "best practice" according to https://docs.microsoft.com/en-us/windows/win32/api/errhandlingapi/nf-errhandlingapi-seterrormode
    SetErrorMode(SEM_FAILCRITICALERRORS);
    // properly formats Unicode characters on the Windows console
    // see https://github.com/leanprover/lean4/issues/4291
    SetConsoleOutputCP(CP_UTF8);
#endif
    {
        // before any initialization: a client of a build session is as cheap as possible
        int session_rc;
        if (lean::run_in_build_session(argc, argv, session_rc))
            return session_rc;
    }
    auto init_start = std::chrono::steady_clock::now();
    lean::initializer init;
    second_duration init_time = std::chrono::steady_clock::now() - init_start;

    try {
        // Remark: This currently runs under `IO.initializing = true`.
        init_search_path();
    } catch (lean::throwable & ex) {
        std::cerr << "error: " << ex.what() << std::endl;
        return 1;
    }
    lean_enable_initializer_execution();

    int rc;
    object_ref shell_opts;
    try {
        shell_opts = mk_shell_options();
        for (;;) {
            int c = getopt_long(argc, argv, g_opt_str, g_long_options, NULL);
            if (c == -1)
                break; // end of command line
            if (process_shell_option(shell_opts, c, optarg, rc))
                return rc; // option processing triggered an early exit
            if (get_shell_run(shell_opts))
                break; // stop consuming arguments after `--run`
        }
    } catch (lean::throwable & ex) {
        std::cerr << "error: " << ex.what() << std::endl;
        return 1;
    }

    lean::io_mark_end_initialization();

    if (get_shell_profiler(shell_opts)) {
        g_lean_report_task_get_blocked_time = report_task_get_blocked_time;
        report_profiling_time("initialization", init_time);
    }

    scoped_task_manager scope_task_man(get_shell_num_threads(shell_opts));

    int shell_rc = 1;
    // Do not rely on OS thread stack size, as for Lean executables
    run_with_thread_stack([&]() {
        try {
            shell_rc = run_shell_main(argc - optind, argv + optind, shell_opts);
        } catch (lean::throwable & ex) {
            std::cerr << ex.what() << "\n";
        } catch (std::bad_alloc & ex) {
            std::cerr << "out of memory" << std::endl;
        }
    });
    // The stop gave up on a continuation, so it and tasks still use what returning would
    // finalize: the process ends without unwinding, as with `IO.Process.exit`.
    if (!lean_uv_stop()) lean_finalize_for_exit_with_code(shell_rc);
    return shell_rc;
}
