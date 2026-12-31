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
/* Build sessions.

   A build tool that promises that no existing `.olean` file changes for some time sets
   `LEAN_BUILD_SESSION=<dir>` for the `lean` processes of the build and holds an exclusive lock on
   `<dir>/session.lock` for that time. A `lean` process that sees the variable forwards its
   command line to a long-lived `lean --build-worker=<dir>/w<i>.sock` process of the session,
   which it starts if needed, and relays the result. If the command line is not one a worker
   takes, or the worker declines, the process continues as a regular `lean` process. If the
   worker cannot be reached or dies, the process fails. A session has at most
   `LEAN_BUILD_WORKERS` workers, by default one per CPU; each starts when a process first needs
   it. A worker exits when the lock is released. Linux only.

   Request: the context of the process (see `lean_build_session_context`) and its arguments as
   length-prefixed strings after a count.
   Response: status (0 done, 1 declined), exit code, stdout, stderr. */
#if defined(__linux__) && defined(LEAN_MIMALLOC)
}
#include <poll.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <fcntl.h>
#include <thread>
extern "C" void lean_build_session_context(std::string & out);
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


static bool write_u32(int fd, uint32_t v) { return write_all(fd, &v, sizeof(v)); }

/* Transport: named pipes in the session directory, which need nothing but the file system and so
   also work where a sandbox forbids sockets. A worker reads requests from the pipe `<sock>` and
   holds a lock on `<sock>.alive` while it lives. A client holds the lock `w<i>.busy` of its worker
   until it exits, so a worker has one client at a time. The request names a pipe of the client,
   to which the worker writes the response. */

/* Opens the request pipe of the worker at `sock`. Fails if no worker reads from it. */
static int open_request_pipe(std::string const & sock) {
    int fd = open(sock.c_str(), O_WRONLY | O_NONBLOCK | O_CLOEXEC);
    if (fd < 0) return -1;
    fcntl(fd, F_SETFL, fcntl(fd, F_GETFL) & ~O_NONBLOCK);
    return fd;
}

static bool build_worker_alive(std::string const & sock) {
    int fd = open((sock + ".alive").c_str(), O_RDONLY | O_CLOEXEC);
    if (fd < 0) return false;
    bool dead = flock(fd, LOCK_SH | LOCK_NB) == 0;
    close(fd);
    return !dead;
}

/* Reads from the response pipe. This process holds the pipe open for writing too, so that it does
   not see an end of file before the worker opens it; it therefore has to notice by itself when
   the worker dies. */
static bool read_all_from_worker(int fd, void * buf, size_t n, std::string const & sock) {
    char * p = static_cast<char *>(buf);
    while (n > 0) {
        struct pollfd pfd = { fd, POLLIN, 0 };
        int r = poll(&pfd, 1, 250);
        if (r < 0 && errno != EINTR) return false;
        if (r <= 0) {
            if (!build_worker_alive(sock)) return false;
            continue;
        }
        ssize_t k = read(fd, p, n);
        if (k < 0 && errno == EINTR) continue;
        if (k <= 0) return false;
        p += k; n -= static_cast<size_t>(k);
    }
    return true;
}

/* Starts `lean <arg>` as a process that outlives this one, with its output in `log`. */
static pid_t spawn_lean(std::string const & arg, std::string const & log) {
    pid_t pid = fork();
    if (pid != 0) return pid;
    setsid();
    int null_fd = open("/dev/null", O_RDONLY);
    int log_fd = open(log.c_str(), O_CREAT | O_WRONLY | O_APPEND, 0600);
    if (null_fd >= 0) dup2(null_fd, 0);
    if (log_fd >= 0) { dup2(log_fd, 1); dup2(log_fd, 2); }
    // In particular, the process must not inherit the session lock of the build tool.
    for (int i = 3; i < 4096; i++) close(i);
    char * const args[] = { const_cast<char *>("lean"), const_cast<char *>(arg.c_str()), nullptr };
    char exe[4096];
    ssize_t n = readlink("/proc/self/exe", exe, sizeof(exe) - 1);
    if (n <= 0) _exit(127);
    exe[n] = 0;
    execv(exe, args);
    _exit(127);
}

/* Asks the template of the session to
   fork a worker for `sock`, starting the template first if it does not run. */
static bool fork_build_worker(std::string const & sock) {
    std::string dir = sock.substr(0, sock.find_last_of('/'));
    std::string req = dir + "/template.req";
    int fd = open(req.c_str(), O_WRONLY | O_NONBLOCK | O_CLOEXEC);
    if (fd < 0) {
        // one client starts the template; the others wait here
        int lock_fd = open((dir + "/template.lock").c_str(), O_CREAT | O_RDWR | O_CLOEXEC, 0600);
        if (lock_fd < 0 || flock(lock_fd, LOCK_EX) != 0) return false;
        fd = open(req.c_str(), O_WRONLY | O_NONBLOCK | O_CLOEXEC);
        if (fd < 0) {
            pid_t pid = spawn_lean("--build-worker=template:" + dir, dir + "/template.log");
            for (unsigned i = 0; pid > 0 && i < 48000 && fd < 0; i++) {
                usleep(2500);
                fd = open(req.c_str(), O_WRONLY | O_NONBLOCK | O_CLOEXEC);
                int status;
                if (fd < 0 && waitpid(pid, &status, WNOHANG) == pid) break;
            }
        }
        close(lock_fd);
    }
    if (fd < 0) return false;
    // one `write` of less than `PIPE_BUF` bytes does not mix with those of other clients
    std::string msg;
    uint32_t len = static_cast<uint32_t>(sock.size());
    msg.append(reinterpret_cast<char const *>(&len), sizeof(len));
    msg.append(sock);
    bool ok = msg.size() < 4096 && write(fd, msg.data(), msg.size()) == static_cast<ssize_t>(msg.size());
    close(fd);
    return ok;
}

/* Connects to the worker at `sock`, starting it first if it does not run. */
static int connect_or_spawn_build_worker(std::string const & sock) {
    int fd = open_request_pipe(sock);
    if (fd >= 0) return fd;
    // one client starts the worker; the others wait here
    int lock_fd = open((sock + ".lock").c_str(), O_CREAT | O_RDWR | O_CLOEXEC, 0600);
    if (lock_fd < 0) return -1;
    if (flock(lock_fd, LOCK_EX) != 0) { close(lock_fd); return -1; }
    fd = open_request_pipe(sock);
    if (fd < 0) {
        unlink(sock.c_str());
        // workers are forked from the template of the session; `LEAN_BUILD_WORKER_FORK=0` starts
        // each one as a process of its own
        char const * fork_env = getenv("LEAN_BUILD_WORKER_FORK");
        pid_t pid = -1;
        bool started;
        if (!fork_env || strcmp(fork_env, "0") != 0) {
            started = fork_build_worker(sock);
        } else {
            pid = spawn_lean("--build-worker=" + sock, sock + ".log");
            started = pid > 0;
        }
        if (started) {
            // wait until the worker reads requests, which takes as long as its initialization
            for (unsigned i = 0; i < 48000 && fd < 0; i++) {
                usleep(2500);
                fd = open_request_pipe(sock);
                int status;
                if (fd < 0 && pid > 0 && waitpid(pid, &status, WNOHANG) == pid) break;
            }
        }
    }
    flock(lock_fd, LOCK_UN);
    close(lock_fd);
    return fd;
}

/* Reports that the worker at `sock` cannot serve this process, with the end of the worker's log.
   A session that the build tool asked for and that does not work is an error, not a reason to
   do the work in this process: the build would pass, slower, with nothing to show for it. */
static bool build_session_failure(std::string const & sock, char const * what, int & rc) {
    fprintf(stderr, "lean: build session: %s (worker '%s')\n", what, sock.c_str());
    auto show_log = [](std::string const & path, char const * title) {
        FILE * f = fopen(path.c_str(), "r");
        if (!f) return;
        std::vector<std::string> lines;
        char line[4096];
        while (fgets(line, sizeof(line), f)) lines.push_back(line);
        fclose(f);
        if (!lines.empty()) fprintf(stderr, "end of %s:\n", title);
        for (size_t i = lines.size() > 20 ? lines.size() - 20 : 0; i < lines.size(); i++)
            fputs(lines[i].c_str(), stderr);
    };
    show_log(sock + ".log", "the worker's log");
    show_log(sock.substr(0, sock.find_last_of('/')) + "/template.log", "the log of the worker template");
    rc = 1;
    return true;
}

/* Runs this command line in a worker of the build session. Returns false if this process has to
   do the work itself: the command line is not one a worker takes, or the worker declined the
   request. Must not have written any output in that case. A worker that cannot be reached or
   that dies during the request is an error. */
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
    for (int i = 1; i < argc; i++) {
        char const * arg = argv[i];
        if (arg[0] == '-' && arg[1] == '-') {
            for (char const * u : unsupported_long)
                if (strncmp(arg, u, strlen(u)) == 0)
                    return false;
        } else if (arg[0] == '-' && arg[1] != 0 && strchr(unsupported_short, arg[1])) {
            return false;
        }
    }
    unsigned num_workers = std::max(1u, std::thread::hardware_concurrency());
    if (char const * n = getenv("LEAN_BUILD_WORKERS")) {
        int v = atoi(n);
        if (v >= 1) num_workers = v;
    }
    /* A worker serves one request at a time: take the first free one, and hold it until this
       process exits. With as many workers as parallel build steps, one is always free; with
       fewer, wait for the first one. */
    size_t worker = 0;
    bool found = false;
    int busy_fd = -1;
    for (unsigned i = 0; i < num_workers && !found; i++) {
        std::string busy = std::string(dir) + "/w" + std::to_string(i) + ".busy";
        busy_fd = open(busy.c_str(), O_CREAT | O_RDWR | O_CLOEXEC, 0600);
        if (busy_fd < 0) continue;
        if (flock(busy_fd, LOCK_EX | LOCK_NB) == 0) {
            worker = i;
            found = true;
        } else {
            close(busy_fd);
        }
    }
    if (!found) {
        std::string busy = std::string(dir) + "/w0.busy";
        busy_fd = open(busy.c_str(), O_CREAT | O_RDWR | O_CLOEXEC, 0600);
        if (busy_fd < 0 || flock(busy_fd, LOCK_EX) != 0)
            return build_session_failure(std::string(dir) + "/w0.sock", "cannot wait for a free worker", rc);
    }
    std::string sock = std::string(dir) + "/w" + std::to_string(worker) + ".sock";
    int fd = connect_or_spawn_build_worker(sock);
    if (fd < 0) return build_session_failure(sock, "cannot reach or start the worker", rc);
    struct timespec now;
    clock_gettime(CLOCK_MONOTONIC, &now);
    std::string resp = sock + ".r" + std::to_string(getpid()) + "." + std::to_string(now.tv_sec) + "." + std::to_string(now.tv_nsec);
    int resp_fd = -1;
    if (mkfifo(resp.c_str(), 0600) == 0)
        resp_fd = open(resp.c_str(), O_RDWR | O_CLOEXEC);
    bool ok = resp_fd >= 0;
    if (ok) {
        std::string context;
        lean_build_session_context(context);
        std::string body;
        auto put_u32 = [&](uint32_t v) { body.append(reinterpret_cast<char const *>(&v), sizeof(v)); };
        auto put_str = [&](char const * str, size_t n) { put_u32(static_cast<uint32_t>(n)); body.append(str, n); };
        put_u32(static_cast<uint32_t>(argc + 1));
        put_str(resp.data(), resp.size());
        put_str(context.data(), context.size());
        for (int i = 1; i < argc; i++)
            put_str(argv[i], strlen(argv[i]));
        // this process holds the worker's `busy` lock, so no other request is in the pipe
        ok = write_u32(fd, static_cast<uint32_t>(body.size())) && write_all(fd, body.data(), body.size());
    }
    close(fd);
    uint32_t status = 1, code = 1;
    std::string out, err;
    auto get_u32 = [&](uint32_t & v) { return read_all_from_worker(resp_fd, &v, sizeof(v), sock); };
    auto get_str = [&](std::string & str) {
        uint32_t n;
        if (!get_u32(n)) return false;
        str.resize(n);
        return n == 0 || read_all_from_worker(resp_fd, &str[0], n, sock);
    };
    if (!ok) {
        if (resp_fd >= 0) close(resp_fd);
        unlink(resp.c_str());
        return build_session_failure(sock, "cannot send the request to the worker", rc);
    }
    uint64_t instructions = 0;
    ok = get_u32(status) && get_u32(code) && get_str(out) && get_str(err)
        && read_all_from_worker(resp_fd, &instructions, sizeof(instructions), sock);
    close(resp_fd);
    unlink(resp.c_str());
    if (!ok) return build_session_failure(sock, "the worker died during the request", rc);
    // the worker declined, for example because this process has another working directory
    if (status != 0) {
        // this process does the work itself, which can take long: the worker is free meanwhile
        close(busy_fd);
        return false;
    }
    write_all(1, out.data(), out.size());
    write_all(2, err.data(), err.size());
    /* `LEAN_BUILD_REQUEST_STATS=<file>`: write what the request cost in the worker to the file,
       for tools that measure the `lean` process of each module, which is only a client here. */
    if (char const * stats = getenv("LEAN_BUILD_REQUEST_STATS")) {
        if (FILE * f = fopen(stats, "w")) {
            fprintf(f, "{\"instructions\": %llu}\n", static_cast<unsigned long long>(instructions));
            fclose(f);
        }
    }
    rc = static_cast<int>(code);
    return true;
}

#else
static bool run_in_build_session(int, char **, int &) { return false; }
#endif
}

extern "C" void lean_request_record_init_refs();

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
    for (int i = 1; i < argc; i++) {
        // a build worker needs the reference cells of the initialization, see `buildWorkerMain`
        if (strncmp(argv[i], "--build-worker", strlen("--build-worker")) == 0)
            lean_request_record_init_refs();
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
