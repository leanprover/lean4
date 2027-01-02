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

/* The server side of a build session. See `util/shell.cpp` for
   the protocol and the client side. */
// Build workers need request heaps, see `LEAN_REQUEST_HEAPS` in `object.cpp`.
#if defined(__linux__) && defined(LEAN_MIMALLOC)
#include <poll.h>
#include <unistd.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <sched.h>
#if defined(__GLIBC__)
#include <malloc.h>
#endif
#if defined(__linux__)
#include <linux/perf_event.h>
#include <sys/syscall.h>
#endif
#include <dirent.h>
#include <climits>
#include <algorithm>
#include <signal.h>
#include <mutex>
#include <atomic>
#include <vector>
#include <unordered_map>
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

}

extern "C" void lean_shared_region_cache_counts(size_t * hits, size_t * misses);
extern "C" void lean_request_counts(size_t * started, size_t * destroyed);
extern "C" void lean_request_return_idle_memory();

namespace lean {
#if defined(__linux__)
/* Parses a CPU list such as `0-11,48-59`. */
static bool parse_cpu_list(char const * str, cpu_set_t & set) {
    CPU_ZERO(&set);
    bool any = false;
    while (*str && *str != '\n') {
        char * end;
        long lo = strtol(str, &end, 10);
        if (end == str) return false;
        long hi = lo;
        if (*end == '-') { str = end + 1; hi = strtol(str, &end, 10); if (end == str) return false; }
        for (long c = lo; c <= hi && c < CPU_SETSIZE; c++) { CPU_SET(c, &set); any = true; }
        str = *end == ',' ? end + 1 : end;
    }
    return any;
}

/* Binds all threads of this process to the CPUs of one NUMA node, chosen by the index of the
   worker. A worker lives for the whole build, and its memory stays on the node where it was first
   used. Without the binding, the scheduler moves the worker's threads to other nodes over time,
   and they then work on memory that is far away; a process per module does not live long enough
   for that. */
static void bind_worker_to_numa_node(std::string const & sock) {
    cpu_set_t allowed;
    if (sched_getaffinity(0, sizeof(allowed), &allowed) != 0) return;
    // the nodes that have CPUs this process may use
    std::vector<cpu_set_t> nodes;
    for (unsigned n = 0; n < 1024; n++) {
        std::string path = "/sys/devices/system/node/node" + std::to_string(n) + "/cpulist";
        FILE * f = fopen(path.c_str(), "r");
        if (!f) break;
        char buf[4096];
        cpu_set_t set;
        bool ok = fgets(buf, sizeof(buf), f) && parse_cpu_list(buf, set);
        fclose(f);
        if (!ok) continue;
        CPU_AND(&set, &set, &allowed);
        if (CPU_COUNT(&set) > 0) nodes.push_back(set);
    }
    if (nodes.size() < 2) return;
    // `sock` is `<dir>/w<i>.sock`
    size_t slash = sock.find_last_of('/');
    unsigned index = static_cast<unsigned>(atoi(sock.c_str() + (slash == std::string::npos ? 0 : slash + 1) + 1));
    cpu_set_t const & set = nodes[index % nodes.size()];
    if (DIR * d = opendir("/proc/self/task")) {
        while (struct dirent * e = readdir(d)) {
            int tid = atoi(e->d_name);
            if (tid > 0) sched_setaffinity(tid, sizeof(set), &set);
        }
        closedir(d);
    }
}
#else
static void bind_worker_to_numa_node(std::string const &) {}
#endif

#if defined(__linux__)
/* Counters of user instructions, one per thread that existed when the worker started; each also
   counts the threads its thread creates later. A worker serves one request at a time, so the
   difference between the end and the start of a request is the cost of that request. */
static std::vector<int> g_instruction_fds;

static void open_instruction_counters() {
    struct perf_event_attr attr;
    memset(&attr, 0, sizeof(attr));
    attr.size = sizeof(attr);
    attr.type = PERF_TYPE_HARDWARE;
    attr.config = PERF_COUNT_HW_INSTRUCTIONS;
    attr.exclude_kernel = 1;
    attr.exclude_hv = 1;
    attr.inherit = 1;
    if (DIR * d = opendir("/proc/self/task")) {
        while (struct dirent * e = readdir(d)) {
            int tid = atoi(e->d_name);
            if (tid <= 0) continue;
            int fd = static_cast<int>(syscall(SYS_perf_event_open, &attr, tid, -1, -1, PERF_FLAG_FD_CLOEXEC));
            if (fd >= 0) g_instruction_fds.push_back(fd);
        }
        closedir(d);
    }
}

static uint64_t read_instructions() {
    uint64_t total = 0;
    for (int fd : g_instruction_fds) {
        uint64_t v = 0;
        if (read(fd, &v, sizeof(v)) == sizeof(v)) total += v;
    }
    return total;
}
#else
static void open_instruction_counters() {}
static uint64_t read_instructions() { return 0; }
#endif

static uint64_t g_request_start_instructions = 0;

static std::string g_worker_sock;
static std::string g_worker_context;

/* Reports what this worker did and holds, removes its pipe, and ends the process. The first
   caller wins; a second one waits for the end of the process. */
[[noreturn]] static void finish_worker(std::string const & sock, char const * why) {
    static std::atomic<bool> finishing(false);
    if (finishing.exchange(true)) { while (true) pause(); }
    size_t hits = 0, misses = 0;
    lean_shared_region_cache_counts(&hits, &misses);
    size_t started = 0, destroyed = 0;
    lean_request_counts(&started, &destroyed);
    fprintf(stderr, "build worker: %s; region cache hits %zu, misses %zu; request heaps %zu, destroyed %zu\n",
            why, hits, misses, started, destroyed);
    lean_request_return_idle_memory();
    /* What the worker holds now that it has returned its idle memory: anonymous memory
       without the pages it gave up lazily, which the system takes when it needs them. Unlike
       the size of the worker during the build, this does not depend on which requests ran
       when. The build tool reads the file after the worker has removed its pipe. */
    size_t anon_kb = 0, lazy_kb = 0;
    bool has_pss = false;
    if (FILE * f = fopen("/proc/self/smaps_rollup", "r")) {
        char line[256];
        while (fgets(line, sizeof(line), f)) {
            size_t kb;
            // `Pss_Anon` counts a page that several processes share by this process's share
            if (sscanf(line, "Pss_Anon: %zu kB", &kb) == 1) { anon_kb = kb; has_pss = true; }
            else if (!has_pss && sscanf(line, "Anonymous: %zu kB", &kb) == 1) anon_kb = kb;
            else if (sscanf(line, "LazyFree: %zu kB", &kb) == 1) lazy_kb = kb;
        }
        fclose(f);
    }
    if (FILE * f = fopen((sock + "." + std::to_string(getpid()) + ".stats").c_str(), "w")) {
        fprintf(f, "{\"requests\": %zu, \"heldKB\": %zu, \"lazyFreeKB\": %zu, \"atSessionEnd\": %s}\n",
                started, anon_kb - (lazy_kb < anon_kb ? lazy_kb : anon_kb), lazy_kb,
                strcmp(why, "session ended") == 0 ? "true" : "false");
        fclose(f);
    }
    unlink(sock.c_str());
    _exit(0);
}

extern "C" void lean_finalize_task_manager();
extern "C" void lean_init_task_manager();
extern "C" void lean_uv_after_fork();

/* buildWorkerTemplate (dir : @& String) : IO String

   Makes this process the template of the build session in `dir`: it
   has run the builtin initialization and now stops its threads and forks one child for each
   request it reads from the pipe `<dir>/template.req`. The function returns in each child, with
   the path of the request pipe that the child serves as a worker; it never returns in the
   template. The memory that the initialization filled is not written afterwards, so the workers
   share it, where each worker that starts as a process of its own has a copy. The template exits
   when the session lock is released. */
extern "C" LEAN_EXPORT obj_res lean_build_worker_template(b_obj_arg odir) {
    std::string dir(lean_string_cstr(odir));
    signal(SIGPIPE, SIG_IGN);
    // the template does not wait for its children
    signal(SIGCHLD, SIG_IGN);
    int alive_fd = open((dir + "/template.alive").c_str(), O_CREAT | O_RDWR | O_CLOEXEC, 0600);
    if (alive_fd < 0 || flock(alive_fd, LOCK_EX | LOCK_NB) != 0)
        return io_result_mk_error("build worker template: another template serves this session");
    std::string req = dir + "/template.req";
    unlink(req.c_str());
    int fd = mkfifo(req.c_str(), 0600) == 0 ? open(req.c_str(), O_RDWR | O_CLOEXEC) : -1;
    if (fd < 0)
        return io_result_mk_error((sstream() << "build worker template: cannot create the pipe '" << req << "': " << strerror(errno)).str());
    int lock_fd = open((dir + "/session.lock").c_str(), O_RDONLY | O_CLOEXEC);
    // a process may only fork while it has one thread
    lean_finalize_task_manager();
    {
        /* The shell runs on a thread with a large stack, and the initial thread of the process
           only waits for it; it holds no lock, so it does not count. A helper thread of the event
           loop's shutdown may take a moment to end. */
        unsigned others = 1;
        for (unsigned tries = 0; tries < 400 && others != 0; tries++) {
            if (tries > 0) usleep(5000);
            others = 0;
            if (DIR * d = opendir("/proc/self/task")) {
                while (struct dirent * e = readdir(d)) {
                    int tid = atoi(e->d_name);
                    if (tid > 0 && tid != getpid() && tid != static_cast<int>(syscall(SYS_gettid))) others++;
                }
                closedir(d);
            }
        }
        if (others != 0) {
            // the clients report this line with their own error
            fprintf(stderr, "build worker template: %u other threads are left after stopping the task manager; cannot fork\n", others);
            unlink(req.c_str());
            _exit(1);
        }
    }
    while (true) {
        struct pollfd pfd = { fd, POLLIN, 0 };
        int r = poll(&pfd, 1, 500);
        if (r == 0 || (r < 0 && errno == EINTR)) {
            // The build tool holds the session lock exclusively; if it is free, the session is over.
            if (lock_fd < 0 || flock(lock_fd, LOCK_SH | LOCK_NB) == 0) {
                unlink(req.c_str());
                _exit(0);
            }
            continue;
        }
        if (r < 0) _exit(1);
        // a request is the path of a worker's pipe, written in one piece
        uint32_t len;
        std::string sock;
        if (!read_u32(fd, len) || len > 4000) continue;
        sock.resize(len);
        if (!read_all(fd, &sock[0], len)) continue;
        pid_t pid = fork();
        if (pid != 0) continue;
        // the worker
        setsid();
        close(fd);
        close(alive_fd);
        if (lock_fd >= 0) close(lock_fd);
        int log_fd = open((sock + ".log").c_str(), O_CREAT | O_WRONLY | O_APPEND, 0600);
        if (log_fd >= 0) { dup2(log_fd, 1); dup2(log_fd, 2); close(log_fd); }
        signal(SIGCHLD, SIG_DFL);
        lean_uv_after_fork();
        lean_init_task_manager();
        return lean_io_result_mk_ok(lean_mk_string_from_bytes(sock.data(), sock.size()));
    }
}

/* buildWorkerResetThreads : BaseIO Unit

   Ends the threads of the task manager and of the event loop and lets them start again
   on demand, so that a worker between two requests has the threads of a fresh process. Each
   thread of the pool keeps a stack and pages of its own in the main heap, and a worker otherwise
   keeps as many threads as its most parallel request needed. The size limit of the pool does not
   change, so a request can use as many threads as before. Must be called when no task runs. */
extern "C" LEAN_EXPORT obj_res lean_build_worker_reset_threads() {
    lean_finalize_task_manager();
    lean_init_task_manager();
    return box(0);
}

/* buildWorkerListen (sock : @& String) : IO UInt32
   Creates the request pipe `sock` and exits the process once the session lock next to it is released. */
extern "C" uint8_t lean_uv_event_loop_alive();
extern "C" void lean_io_set_exit_hook(void (*hook)(uint8_t));
extern "C" uint8_t lean_uv_event_loop_has_handles();
extern "C" bool lean_request_tasks_done(unsigned ms);

/* What a `lean` process takes from its surroundings besides its command line: the working
   directory and the environment. A worker serves a request only if the client's context is its
   own. The variables of the session mechanism itself are left out; they may differ by client. */
extern "C" LEAN_EXPORT void lean_build_session_context(std::string & out) {
    char cwd[PATH_MAX];
    out = getcwd(cwd, sizeof(cwd)) ? cwd : "";
    std::vector<std::string> vars;
    for (char ** e = environ; e && *e; e++)
        if (strncmp(*e, "LEAN_BUILD_", strlen("LEAN_BUILD_")) != 0)
            vars.push_back(*e);
    std::sort(vars.begin(), vars.end());
    for (std::string const & v : vars) {
        out.push_back('\0');
        out += v;
    }
}

/* buildWorkerContext : BaseIO String */
extern "C" LEAN_EXPORT obj_res lean_build_worker_context() {
    std::string context;
    lean_build_session_context(context);
    return lean_mk_string_from_bytes(context.data(), context.size());
}

/* buildWorkerContextDiff (client : @& String) : BaseIO String
   Names what differs between the context of a client and that of this worker, for the log:
   the working directory, and the names of the environment variables, without their values. */
extern "C" LEAN_EXPORT obj_res lean_build_worker_context_diff(b_obj_arg client) {
    auto split = [](std::string const & context) {
        std::vector<std::string> parts;
        size_t start = 0;
        while (true) {
            size_t end = context.find('\0', start);
            parts.push_back(context.substr(start, end == std::string::npos ? end : end - start));
            if (end == std::string::npos) break;
            start = end + 1;
        }
        return parts;
    };
    std::vector<std::string> theirs = split(std::string(lean_string_cstr(client), lean_string_size(client) - 1));
    std::vector<std::string> ours = split(g_worker_context);
    std::string out;
    auto add = [&](std::string const & name) {
        if (out.find(name) != std::string::npos) return;
        if (!out.empty()) out += ", ";
        out += name;
    };
    if (theirs[0] != ours[0]) add("the working directory");
    auto only_in = [&](std::vector<std::string> const & a, std::vector<std::string> const & b) {
        for (size_t i = 1; i < a.size(); i++)
            if (std::find(b.begin() + 1, b.end(), a[i]) == b.end())
                add(a[i].substr(0, a[i].find('=')));
    };
    only_in(theirs, ours);
    only_in(ours, theirs);
    return lean_mk_string_from_bytes(out.data(), out.size());
}

/* buildWorkerRetire : BaseIO Bool
   Called at the end of a request, before its response is sent. A request can leave state behind
   that the end of a process would discard and that a worker cannot take back: tasks that still
   run, handles and requests of the event loop, another working directory, and a changed
   environment. The worker then serves no further request, and its exit ends what is left, as
   the exit of a process does. It removes its pipe here, while the client still holds the `busy`
   lock: the next client finds no pipe and starts a new worker. */
extern "C" LEAN_EXPORT uint8_t lean_build_worker_retire() {
    char const * why = nullptr;
    std::string context;
    lean_build_session_context(context);
    /* Tasks that nobody waits for often end right after the request, for example canceled
       ones. Waiting a moment for them is cheaper than a new worker, which has to map the
       `.olean` files again. */
    if (!lean_request_tasks_done(100))
        why = "the request left running tasks";
    else if (lean_uv_event_loop_alive() || lean_uv_event_loop_has_handles())
        why = "the request left handles or requests in the event loop";
    else if (context != g_worker_context)
        why = "the request changed the working directory or the environment";
    if (!why) return 0;
    fprintf(stderr, "build worker: %s; the worker retires\n", why);
    unlink(g_worker_sock.c_str());
    return 1;
}

/* An exit of the process inside a request ends the request of the client with that exit code
   and the output so far, and then the worker. */
static std::mutex g_exit_handler_mutex;
static object * g_exit_handler = nullptr;
// whether the response of the current request was sent
static std::atomic<bool> g_responded(false);

/* buildWorkerSetExitHandler (handler : Option (UInt8 → BaseIO Unit)) : BaseIO Unit
   The handler sends the response of the current request. */
extern "C" LEAN_EXPORT obj_res lean_build_worker_set_exit_handler(obj_arg handler) {
    object * h = nullptr;
    if (!lean_is_scalar(handler)) {
        h = lean_ctor_get(handler, 0);
        // threads of tasks call it
        lean_mark_mt(h);
        lean_inc(h);
        lean_dec(handler);
    }
    object * old;
    {
        std::lock_guard<std::mutex> lock(g_exit_handler_mutex);
        old = g_exit_handler;
        g_exit_handler = h;
    }
    if (old) lean_dec(old);
    return box(0);
}

[[noreturn]] static void exit_in_request(uint8_t code) {
    static std::atomic<bool> exiting(false);
    if (exiting.exchange(true)) { while (true) pause(); }
    object * h;
    {
        std::lock_guard<std::mutex> lock(g_exit_handler_mutex);
        h = g_exit_handler;
        if (h) lean_inc(h);
    }
    // as in `lean_build_worker_retire`: no client may find the pipe once the response is sent
    unlink(g_worker_sock.c_str());
    if (h) lean_dec(lean_apply_2(h, box(code), lean_io_mk_world()));
    finish_worker(g_worker_sock, "a request ended the process");
}

/* buildWorkerFinish : BaseIO Unit */
extern "C" LEAN_EXPORT obj_res lean_build_worker_finish() {
    finish_worker(g_worker_sock, "retired");
}

extern "C" LEAN_EXPORT obj_res lean_build_worker_listen(b_obj_arg osock) {
    std::string sock(lean_string_cstr(osock));
    g_worker_sock = sock;
    lean_io_set_exit_hook(exit_in_request);
    /* A `lean` process that a request starts does its work itself, as it does when a process
       starts it: as a client, it could wait for the worker that waits for it. */
    unsetenv("LEAN_BUILD_SESSION");
    lean_build_session_context(g_worker_context);
#if defined(__GLIBC__)
    /* The C library gives each thread a heap of its own, up to eight per CPU, and each keeps some
       memory that it cannot return. C++ code of the kernel and the runtime allocates from them.
       A worker serves one module at a time, so it limits the number of these heaps. */
    mallopt(M_ARENA_MAX, 4);
#endif
    bind_worker_to_numa_node(sock);
    open_instruction_counters();
    // a client that went away must not end the worker
    signal(SIGPIPE, SIG_IGN);
    // held for the lifetime of the process: clients use it to notice that the worker died
    int alive_fd = open((sock + ".alive").c_str(), O_CREAT | O_RDWR | O_CLOEXEC, 0600);
    // a retired worker of this pipe may still be on its way out
    bool locked = false;
    for (unsigned tries = 0; alive_fd >= 0 && !locked && tries < 4000; tries++) {
        if (tries > 0) usleep(2500);
        locked = flock(alive_fd, LOCK_EX | LOCK_NB) == 0;
    }
    if (!locked)
        return io_result_mk_error((sstream() << "build worker: cannot lock '" << sock << ".alive': " << strerror(errno)).str());
    unlink(sock.c_str());
    // opened for reading and writing, so that the pipe never reports an end of file
    int fd = mkfifo(sock.c_str(), 0600) == 0 ? open(sock.c_str(), O_RDWR | O_CLOEXEC) : -1;
    if (fd < 0)
        return io_result_mk_error((sstream() << "build worker: cannot create the pipe '" << sock << "': " << strerror(errno)).str());
    std::string dir = sock.substr(0, sock.find_last_of('/'));
    std::thread([=]() {
        int lock_fd = open((dir + "/session.lock").c_str(), O_RDONLY | O_CLOEXEC);
        // The build tool holds the lock exclusively; if the file is gone, so is the session.
        if (lock_fd >= 0) {
            while (flock(lock_fd, LOCK_SH) != 0 && errno == EINTR) {}
        }
        finish_worker(sock, "session ended");
    }).detach();
    return lean_io_result_mk_ok(lean_box_uint32(static_cast<uint32_t>(fd)));
}

// the arguments of accepted requests that `lean_build_worker_recv` did not take yet, by connection
static std::mutex g_pending_mutex;
static std::unordered_map<int, std::vector<std::string>> g_pending;

/* buildWorkerAccept (listenFd : UInt32) : IO UInt32
   Reads the next request and returns the connection for its response. */
extern "C" LEAN_EXPORT obj_res lean_build_worker_accept(uint32_t listen_fd) {
    int in = static_cast<int>(listen_fd);
    /* A worker that got no request for `LEAN_BUILD_WORKER_IDLE_EXIT` ms (default 30000, 0 for
       never) exits, so that a build holds only as many workers as it has parallel steps at the
       time. It first takes its own `busy` lock: a client holds that lock from before it writes
       its request until it exits, so with the lock held no request is on its way, and a client
       that takes the lock afterwards finds no pipe and starts a new worker. */
    static const char * exit_env = getenv("LEAN_BUILD_WORKER_IDLE_EXIT");
    static int exit_ms = exit_env ? atoi(exit_env) : 30000;
    while (exit_ms > 0) {
        struct pollfd pfd = { in, POLLIN, 0 };
        int r = poll(&pfd, 1, exit_ms);
        if (r > 0 || (r < 0 && errno != EINTR)) break;
        if (r < 0) continue;
        std::string busy = g_worker_sock.substr(0, g_worker_sock.size() - strlen(".sock")) + ".busy";
        int busy_fd = open(busy.c_str(), O_CREAT | O_RDWR | O_CLOEXEC, 0600);
        if (busy_fd < 0) break;
        if (flock(busy_fd, LOCK_EX | LOCK_NB) == 0) {
            struct pollfd again = { in, POLLIN, 0 };
            if (poll(&again, 1, 0) == 0)
                finish_worker(g_worker_sock, "idle");
            flock(busy_fd, LOCK_UN);
        }
        close(busy_fd);
    }
    while (true) {
        uint32_t len;
        std::string body;
        if (!read_u32(in, len) || len > (1u << 28))
            return io_result_mk_error("build worker: invalid request");
        body.resize(len);
        if (!read_all(in, &body[0], len))
            return io_result_mk_error("build worker: truncated request");
        std::vector<std::string> strs;
        size_t pos = 0;
        auto get_u32 = [&](uint32_t & v) {
            if (pos + sizeof(v) > body.size()) return false;
            memcpy(&v, body.data() + pos, sizeof(v)); pos += sizeof(v);
            return true;
        };
        uint32_t n = 0;
        bool ok = get_u32(n);
        for (uint32_t i = 0; ok && i < n; i++) {
            uint32_t k;
            ok = get_u32(k) && pos + k <= body.size();
            if (ok) { strs.emplace_back(body.data() + pos, k); pos += k; }
        }
        if (!ok || strs.empty())
            return io_result_mk_error("build worker: malformed request");
        g_request_start_instructions = read_instructions();
        g_responded = false;
        // the first string is the response pipe; the client has it open unless it went away
        int fd = open(strs[0].c_str(), O_WRONLY | O_NONBLOCK | O_CLOEXEC);
        if (fd < 0) continue;
        fcntl(fd, F_SETFL, fcntl(fd, F_GETFL) & ~O_NONBLOCK);
        strs.erase(strs.begin());
        {
            std::lock_guard<std::mutex> lock(g_pending_mutex);
            g_pending[fd] = std::move(strs);
        }
        return lean_io_result_mk_ok(lean_box_uint32(static_cast<uint32_t>(fd)));
    }
}

/* buildWorkerRecv (fd : UInt32) : IO (Array String)
   Returns the working directory of the client followed by its arguments. */
extern "C" LEAN_EXPORT obj_res lean_build_worker_recv(uint32_t fd) {
    std::vector<std::string> strs;
    {
        std::lock_guard<std::mutex> lock(g_pending_mutex);
        auto it = g_pending.find(static_cast<int>(fd));
        if (it == g_pending.end())
            return io_result_mk_error("build worker: no request for this connection");
        strs = std::move(it->second);
        g_pending.erase(it);
    }
    object * arr = lean_alloc_array(0, strs.size());
    for (std::string const & str : strs)
        arr = lean_array_push(arr, lean_mk_string_from_bytes(str.data(), str.size()));
    return lean_io_result_mk_ok(arr);
}

/* buildWorkerSend (fd status exitCode : UInt32) (out err : @& ByteArray) : IO Unit
   Sends the response and closes the connection. */
extern "C" LEAN_EXPORT obj_res lean_build_worker_send(uint32_t fd, uint32_t status, uint32_t code, b_obj_arg out, b_obj_arg err) {
    int f = static_cast<int>(fd);
    // a request that ends the process and one that returns at the same time: one response
    if (g_responded.exchange(true)) return lean_io_result_mk_ok(lean_box(0));
    bool ok = write_u32(f, status) && write_u32(f, code)
        && write_str(f, reinterpret_cast<char const *>(lean_sarray_cptr(out)), lean_sarray_size(out))
        && write_str(f, reinterpret_cast<char const *>(lean_sarray_cptr(err)), lean_sarray_size(err));
    // the user instructions of the request, or 0 if the system does not allow counting them
    uint64_t instructions = read_instructions() - g_request_start_instructions;
    ok = ok && write_all(f, &instructions, sizeof(instructions));
    close(f);
    (void)ok; // the client has gone away
    return lean_io_result_mk_ok(lean_box(0));
}
}
#else
namespace lean {
extern "C" LEAN_EXPORT obj_res lean_build_worker_template(b_obj_arg) { return io_result_mk_error("build worker: unsupported platform"); }
extern "C" LEAN_EXPORT obj_res lean_build_worker_listen(b_obj_arg) { return io_result_mk_error("build worker: unsupported platform"); }
extern "C" LEAN_EXPORT uint8_t lean_build_worker_retire() { return 0; }
extern "C" LEAN_EXPORT obj_res lean_build_worker_context() { return lean_mk_string(""); }
extern "C" LEAN_EXPORT obj_res lean_build_worker_finish() { return box(0); }
extern "C" LEAN_EXPORT obj_res lean_build_worker_context_diff(b_obj_arg) { return lean_mk_string(""); }
extern "C" LEAN_EXPORT obj_res lean_build_worker_set_exit_handler(obj_arg) { return box(0); }
extern "C" LEAN_EXPORT obj_res lean_build_worker_reset_threads() { return box(0); }
extern "C" LEAN_EXPORT obj_res lean_build_worker_accept(uint32_t) { return io_result_mk_error("build worker: unsupported platform"); }
extern "C" LEAN_EXPORT obj_res lean_build_worker_recv(uint32_t) { return io_result_mk_error("build worker: unsupported platform"); }
extern "C" LEAN_EXPORT obj_res lean_build_worker_send(uint32_t, uint32_t, uint32_t, b_obj_arg, b_obj_arg) { return io_result_mk_error("build worker: unsupported platform"); }
}
#endif
