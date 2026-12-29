/*
Copyright (c) 2018 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#include <atomic>
#include <bit>
#include <cstdint>
#include <string>
#include <algorithm>
#include <vector>
#if defined(__GLIBC__)
#include <malloc.h>
#endif
#include <deque>
#include <unordered_map>
#include <mutex>
#include <signal.h>
#include <sys/mman.h>
#include <cmath>
#include <lean/lean.h>
#include "runtime/object.h"
#include "runtime/thread.h"
#include "runtime/utf8.h"
#include "runtime/alloc.h"
#include "runtime/debug.h"
#include "runtime/hash.h"
#include "runtime/flet.h"
#include "runtime/interrupt.h"
#include "runtime/buffer.h"
#include "runtime/io.h"
#include "runtime/uv/event_loop.h"
#include "runtime/hash.h"

#if defined(__GLIBC__) || defined(__APPLE__)
    #define LEAN_SUPPORTS_BACKTRACE 1
#else
    #define LEAN_SUPPORTS_BACKTRACE 0
#endif

#if LEAN_SUPPORTS_BACKTRACE
#include <execinfo.h>
#include <unistd.h>
// Lean-exported demangler from Lean.Compiler.NameDemangling.
// Declared as a weak symbol so leanrt doesn't require libLean at link time.
// When the Lean demangler is linked in, it overrides this stub.
extern "C" __attribute__((weak)) lean_obj_res lean_demangle_bt_line_cstr(lean_obj_arg s) {
    lean_dec(s);
    return lean_mk_string("");
}
#endif

// HACK: for unknown reasons, std::isnan(x) fails on msys64 because math.h
// is imported and isnan(x) looks like a macro. On the other hand, isnan(x)
// fails on linux because <cmath> doesn't define it (as expected).
// So we declare isnan(x) as a macro for std::isnan(x) if it doesn't already exist.
#ifndef isnan
#define isnan(x) std::isnan(x)
#endif
#ifndef isfinite
#define isfinite(x) std::isfinite(x)
#endif
#ifndef isinf
#define isinf(x) std::isinf(x)
#endif

#if !defined(__STDC_VERSION_STDLIB_H__) || __STDC_VERSION_STDLIB_H__ < 202311L
extern "C" LEAN_EXPORT
#if defined(__GLIBC__) && (defined(__GNUC__) || defined(__clang__))
// glibc tacks on `__attribute__((nothrow))` to its declarations. In C++ this requires either
// `__attribute__((nothrow))` to be present or `noexcept`.
__attribute__((nothrow))
#endif
__attribute__((weak)) void free_sized(void *ptr, size_t) {
    free(ptr);
}
#endif

// see `Task.Priority.max`
#define LEAN_MAX_PRIO 8
#define LEAN_SYNC_PRIO std::numeric_limits<unsigned>::max()

namespace lean {

static bool should_abort_on_panic() {
#ifdef LEAN_EMSCRIPTEN
    return false;
#else
    return std::getenv("LEAN_ABORT_ON_PANIC");
#endif
}

static void abort_on_panic() {
    if (should_abort_on_panic()) {
        abort();
    }
}

FILE * g_saved_stderr = stderr;

extern "C" LEAN_EXPORT void lean_internal_panic(char const * msg) {
    fprintf(g_saved_stderr, "INTERNAL PANIC: %s\n", msg);
    abort_on_panic();
    exit_without_finalization(1);
}

extern "C" LEAN_EXPORT void lean_internal_panic_out_of_memory() {
    lean_internal_panic("out of memory");
}

extern "C" LEAN_EXPORT void lean_internal_panic_unreachable() {
    lean_internal_panic("unreachable code has been reached");
}

extern "C" LEAN_EXPORT void lean_internal_panic_rc_overflow() {
    lean_internal_panic("reference counter overflowed");
}

extern "C" LEAN_EXPORT void lean_internal_panic_overflow() {
    lean_internal_panic("integer overflow in runtime computation");
}

bool g_exit_on_panic = false;
bool g_panic_messages = true;

extern "C" LEAN_EXPORT void lean_set_exit_on_panic(bool flag) {
    g_exit_on_panic = flag;
}

/* setExitOnPanic (exit : Bool) : BaseIO Unit */
extern "C" LEAN_EXPORT obj_res lean_internal_set_exit_on_panic(uint8 exit) {
    g_exit_on_panic = exit;
    return box(0);
}

extern "C" LEAN_EXPORT void lean_set_panic_messages(bool flag) {
    g_panic_messages = flag;
}

static void panic_eprintln(char const * line, size_t size, bool force_stderr) {
    if (force_stderr || g_exit_on_panic || should_abort_on_panic()) {
        // If we are about to kill the process, we should skip the Lean stderr buffer
        std::cerr.write(line, size) << "\n";
    } else {
        io_eprintln(lean_mk_string_from_bytes(line, size));
    }
}

static void panic_eprintln(char const * line, bool force_stderr) {
    panic_eprintln(line, strlen(line), force_stderr);
}

static void print_backtrace(bool force_stderr) {
#if LEAN_SUPPORTS_BACKTRACE
    void * bt_buf[100];
    int nptrs = backtrace(bt_buf, sizeof(bt_buf) / sizeof(void *));
    if (char ** symbols = backtrace_symbols(bt_buf, nptrs)) {
        bool raw = getenv("LEAN_BACKTRACE_RAW");
        for (int i = 0; i < nptrs; i++) {
            if (!raw) {
                lean_object * line_obj = lean_mk_string(symbols[i]);
                lean_object * result = lean_demangle_bt_line_cstr(line_obj);
                char const * result_str = lean_string_cstr(result);
                if (result_str[0] != '\0') {
                    panic_eprintln(result_str, force_stderr);
                    lean_dec(result);
                    continue;
                }
                lean_dec(result);
            }
            panic_eprintln(symbols[i], force_stderr);
        }
        // According to `man backtrace`, each `symbols[i]` should NOT be freed
        free(symbols);
        if (nptrs == sizeof(bt_buf)) {
            panic_eprintln("...", force_stderr);
        }
    }
#else
    panic_eprintln("(stack trace unavailable)", force_stderr);
#endif
}

static void lean_panic_print_backtrace(bool force_stderr) {
#if LEAN_SUPPORTS_BACKTRACE
        char * bt_env = getenv("LEAN_BACKTRACE");
        if (!bt_env || strcmp(bt_env, "0") != 0) {
            panic_eprintln("backtrace:", force_stderr);
            print_backtrace(force_stderr);
        }
#endif
}

// Morally, `{msg, size}` is an `std::string_view`.
static void lean_panic_impl(char const * msg, size_t size, bool force_stderr = false) {
    if (g_panic_messages) {
        panic_eprintln(msg, size, force_stderr);
        lean_panic_print_backtrace(force_stderr);
    }

    abort_on_panic();
    if (g_exit_on_panic) {
        lean_io_exit(1, g_exit_grace_period_ms);
    }
}

extern "C" LEAN_EXPORT void lean_panic(char const * msg, bool force_stderr = false) {
    lean_panic_impl(msg, strlen(msg), force_stderr);
}

extern "C" LEAN_EXPORT object * lean_panic_fn(object * default_val, object * msg) {
    lean_panic_impl(lean_string_cstr(msg), lean_string_size(msg) - 1);  // remove the null terminator
    lean_dec(msg);
    return default_val;
}

extern "C" LEAN_EXPORT object * lean_panic_fn_borrowed(b_obj_arg default_val, object * msg) {
    lean_inc(default_val);
    return lean_panic_fn(default_val, msg);
}

extern "C" LEAN_EXPORT object * lean_sorry(uint8) {
    lean_internal_panic("executed 'sorry'");
    lean_unreachable();
}

extern "C" LEAN_EXPORT size_t lean_object_byte_size(lean_object * o) {
    switch (lean_ptr_tag(o)) {
    case LeanArray:       return lean_array_byte_size(o);
    case LeanScalarArray: return lean_sarray_byte_size(o);
    case LeanString:      return lean_string_byte_size(o);
    case LeanClosure:     return lean_closure_byte_size(o);
    default:              return small_object_byte_size(o);
    }
}

extern "C" LEAN_EXPORT size_t lean_object_data_byte_size(lean_object * o) {
    return object_data_byte_size(o);
}

extern "C" LEAN_EXPORT void lean_dealloc(void * o, size_t sz) {
#ifdef LEAN_MIMALLOC
    mi_free_size(o, sz);
#else
    free_sized(o, sz);
#endif
}

extern "C" LEAN_EXPORT void lean_free_object(lean_object * o) {
    switch (lean_ptr_tag(o)) {
    case LeanArray:       return lean_dealloc(o, lean_array_byte_size(o));
    case LeanScalarArray: return lean_dealloc(o, lean_sarray_byte_size(o));
    case LeanString:      return lean_dealloc(o, lean_string_byte_size(o));
    case LeanClosure:     return lean_dealloc(o, lean_closure_byte_size(o));
    default:              return lean_free_small_object(o);
    }
}

static inline lean_object * get_next(lean_object * o) {
    if (sizeof(void*) == 8) {
        size_t header = ((size_t*)o)[0];
        LEAN_BYTE(header, 7) = 0;
        LEAN_BYTE(header, 6) = 0;
        return (lean_object*)(header);
    } else {
        // 32-bit version
        return ((lean_object**)o)[0];
    }
}

// See the docstring on `lean_object*` for details about pointer packing.
#if defined(__has_feature)
    #if __has_feature(hwaddress_sanitizer)
        #define LEAN_HAS_HWASAN 1
    #endif
#endif
#if defined(LEAN_HAS_HWASAN) || defined(__SANITIZE_HWADDRESS__) || \
    defined(__ARM_FEATURE_MEMORY_TAGGING)
    #define LEAN_PTR_PACKING_SAFE false
#else
    #define LEAN_PTR_PACKING_SAFE true
#endif

static_assert(sizeof(void*) != 8 || LEAN_PTR_PACKING_SAFE,
    "Cannot compile with HWASAN or ARM MTE enabled; on 64-bit machines, "
    "the pointer packing in `set_next` truncates the top byte used by these features.\n"
    "See https://github.com/leanprover/lean4/issues/13113.");

static inline void set_next(lean_object * o, lean_object * n) {
    if (sizeof(void*) == 8) {
        uint16_t hi;
        memcpy(&hi, (char*)o + 6, 2);
        size_t header = ((size_t)hi << 48) | (size_t)n;
        memcpy(o, &header, 8);
    } else {
        // 32-bit version
        ((lean_object**)o)[0] = n;
    }
}

static inline void push_back(lean_object * & todo, lean_object * v) {
    set_next(v, todo);
    todo = v;
}

static inline lean_object * pop_back(lean_object * & todo) {
    lean_object * r = todo;
    todo = get_next(todo);
    return r;
}

static inline void dec(lean_object * o, lean_object* & todo) {
    if (lean_is_scalar(o))
        return;
    if (LEAN_LIKELY(lean_internal_get_rc(o) > 1)) {
        lean_internal_sub_rc(o, 1);
    } else if (lean_internal_get_rc(o) == 1) {
        push_back(todo, o);
    } else if (lean_is_never_freed(o)) {
        return;
    } else if (std::atomic_fetch_add_explicit(lean_get_rc_mt_addr(o), 1, std::memory_order_acq_rel) == -1) {
        push_back(todo, o);
    }
}

extern "C" LEAN_EXPORT void * lean_alloc_memory(size_t sz) {
#ifdef LEAN_MIMALLOC
    void * r = mi_malloc(sz);
    if (r == nullptr) lean_internal_panic_out_of_memory();
    return r;
#else
    void * r = malloc(sz);
    if (r == nullptr) lean_internal_panic_out_of_memory();
    return r;
#endif
}

// PROTOTYPE (request heaps): the request this thread currently works for, see below
struct lean_request;
LEAN_THREAD_PTR(lean_request, g_request);
/* Whether this process ever started a request. The hooks on hot paths test this flag first, so
   that a process without requests pays one load and one branch for them and no access to
   thread-local state. */
extern "C" { LEAN_EXPORT bool lean_g_request_heaps = false; }
static lean_request * request_enter(lean_request * r);
static bool request_owns(lean_request * r, void * p);
extern "C" size_t lean_request_suspend();
extern "C" lean_object * lean_request_resume(size_t token);
/* Suspends the request of this thread for a scope, also if the scope is left by an exception. */
struct request_suspension {
    size_t m_token;
    request_suspension(bool active): m_token(active ? lean_request_suspend() : 0) {}
    ~request_suspension() { lean_request_resume(m_token); }
};

extern "C" LEAN_EXPORT lean_object * lean_alloc_object(size_t sz) {
#ifdef LEAN_MIMALLOC
    // PROTOTYPE (request heaps): big objects go to the heap of the request as well
    void * r = LEAN_UNLIKELY(lean_g_request_heaps) && g_request ? mi_theap_malloc(lean_g_tls.mi_theap_default, sz) : mi_malloc(sz);
    if (r == nullptr) lean_internal_panic_out_of_memory();
    lean_object * o = (lean_object*)r;
    // not a small object
    o->m_cs_sz = 0;
    return o;
#else
    void * r = malloc(sz);
    if (r == nullptr) lean_internal_panic_out_of_memory();
    return (lean_object*)r;
#endif
}

#if defined(__GNUC__) || defined(__clang__)
#define LEAN_NOINLINE __attribute__((noinline))
#elif defined(_MSC_VER)
#define LEAN_NOINLINE __declspec(noinline)
#else
#define LEAN_NOINLINE
#endif

static void deactivate_task(lean_task_object * t);
static void deactivate_promise(lean_promise_object * t);

/* The deletion worklist is passed by value and returned rather than by reference so that it can
   live in a register across the constructor loop, which is by far the hottest deletion path. */
static inline LEAN_ALWAYS_INLINE object * lean_del_core_other(object * o, uint8 tag, object * todo) {
    switch (tag) {
    case LeanClosure: {
        object ** it  = lean_closure_arg_cptr(o);
        object ** end = it + lean_closure_num_fixed(o);
        for (; it != end; ++it) dec(*it, todo);
        lean_dealloc(o, lean_closure_byte_size(o));
        break;
    }
    case LeanArray: {
        object ** it  = lean_array_cptr(o);
        object ** end = it + lean_array_size(o);
        for (; it != end; ++it) dec(*it, todo);
        lean_dealloc(o, lean_array_byte_size(o));
        break;
    }
    case LeanScalarArray:
        lean_dealloc(o, lean_sarray_byte_size(o));
        break;
    case LeanString:
        lean_dealloc(o, lean_string_byte_size(o));
        break;
    case LeanThunk:
        if (object * c = lean_to_thunk(o)->m_closure) dec(c, todo);
        if (object * v = lean_to_thunk(o)->m_value) dec(v, todo);
        lean_free_small_object(o);
        break;
    case LeanRef:
        if (object * v = lean_to_ref(o)->m_value) dec(v, todo);
        lean_free_small_object(o);
        break;
    case LeanTask:
        deactivate_task(lean_to_task(o));
        break;
    case LeanPromise:
        deactivate_promise(lean_to_promise(o));
        break;
    case LeanExternal:
        lean_to_external(o)->m_class->m_finalize(lean_to_external(o)->m_data);
        lean_free_small_object(o);
        break;
    default:
        lean_unreachable();
    }
    return todo;
}

static inline LEAN_ALWAYS_INLINE object * lean_dec_ctor_fields(object * o, object * todo) {
    object ** fields = lean_ctor_obj_cptr(o);
    unsigned n = lean_ctor_num_objs(o);
    // Keep the common two-field case separate to avoid the loop exit check.
    if (n == 2) {
        dec(fields[0], todo);
        dec(fields[1], todo);
    } else if (n > 2) {
        dec(fields[0], todo);
        dec(fields[1], todo);
        for (unsigned i = 2; i < n; ++i) dec(fields[i], todo);
    } else if (n == 1) {
        dec(fields[0], todo);
    }
    return todo;
}

LEAN_NOINLINE
static void lean_del_worklist(object * todo) {
    do {
        object * o = pop_back(todo);
        uint8 tag = lean_ptr_tag(o);
        if (LEAN_LIKELY(tag <= LeanMaxCtorTag)) {
            todo = lean_dec_ctor_fields(o, todo);
            // set_next may have overwritten the size needed by lean_free_ctor.
            lean_free_small_object(o);
        } else {
            todo = lean_del_core_other(o, tag, todo);
        }
    } while (todo != nullptr);
}

// Free the root here so the single-object case can tail-call the allocator
// without saving the worklist across the call.
LEAN_NOINLINE
static void lean_del_ctor_and_children(object * o, object * todo) {
    lean_free_ctor(o);
    lean_del_worklist(todo);
}

LEAN_NOINLINE
static void lean_del_other_root(object * o) {
    object * todo = lean_del_core_other(o, lean_ptr_tag(o), nullptr);
    if (todo != nullptr)
        lean_del_worklist(todo);
}

// sync with tests/verif/Verif/runtime/RC.lean (`incRefHugeN`)
extern "C" LEAN_EXPORT void lean_inc_ref_huge_n(lean_object * o, size_t n) {
    // `n` is above what `lean_inc_ref_n` adjusts by inline. Only `lean_mk_array` gets here.
    if (lean_is_st(o)) {
        int rc = lean_internal_get_rc(o);
        if (n > (size_t)(INT_MAX - rc))
            lean_internal_set_rc(o, LEAN_RC_STUCK_ST);
        else
            lean_internal_set_rc(o, rc + (int)n);
    } else {
        // The loop condition is the sticky test `lean_inc_ref_n` makes before its own
        // `fetch_sub`, so each iteration is one ordinary increment of at most `LEAN_RC_INC_MAX`,
        // and re-reading the count stops the loop once the count freezes.
        while (n > 0 && lean_is_unstuck_mt(o)) {
            size_t chunk = std::min(n, LEAN_RC_INC_MAX);
            std::atomic_fetch_sub_explicit(lean_get_rc_mt_addr(o), (int)chunk,
                                           std::memory_order_relaxed);
            n -= chunk;
        }
    }
}

// sync with tests/verif/Verif/runtime/RC.lean (`decRefCold`)
extern "C" LEAN_EXPORT void lean_dec_ref_cold(lean_object * o) {
    // `rc == 1` is the hot single-threaded free path and can never be sticky, so the sticky check
    // is kept out of it.
    if (lean_internal_get_rc(o) != 1) {
        if (LEAN_UNLIKELY(lean_is_never_freed(o)))
            return;
        if (std::atomic_fetch_add_explicit(lean_get_rc_mt_addr(o), 1, std::memory_order_acq_rel) != -1)
            return;
    }
    if (LEAN_UNLIKELY(!lean_is_ctor(o)))
        return lean_del_other_root(o);
    object * todo = lean_dec_ctor_fields(o, nullptr);
    if (LEAN_LIKELY(todo == nullptr))
        return lean_free_ctor(o);
    lean_del_ctor_and_children(o, todo);
}


// =======================================
// Closures

typedef object * (*lean_cfun2)(object *, object *); // NOLINT
typedef object * (*lean_cfun3)(object *, object *, object *); // NOLINT

static obj_res mk_closure_2_1(lean_cfun2 fn, obj_arg a) {
    object * c = lean_alloc_closure((void*)fn, 2, 1);
    lean_closure_set(c, 0, a);
    return c;
}

static obj_res mk_closure_3_2(lean_cfun3 fn, obj_arg a1, obj_arg a2) {
    object * c = lean_alloc_closure((void*)fn, 3, 2);
    lean_closure_set(c, 0, a1);
    lean_closure_set(c, 1, a2);
    return c;
}

// =======================================
// Arrays
static object * g_array_empty = nullptr;

object * array_mk_empty() {
    return g_array_empty;
}

extern "C" object * lean_list_to_array(object *, object *);
extern "C" object * lean_array_to_list_impl(object *, object *);

extern "C" LEAN_EXPORT object * lean_array_mk(lean_obj_arg lst) {
    return lean_list_to_array(lean_box(0), lst);
}

extern "C" LEAN_EXPORT lean_object * lean_array_to_list(lean_obj_arg a) {
    return lean_array_to_list_impl(lean_box(0), a);
}

extern "C" LEAN_EXPORT lean_obj_res lean_array_get_panic(lean_obj_arg def_val) {
    return lean_panic_fn(def_val, lean_mk_ascii_string_unchecked("Error: index out of bounds"));
}

extern "C" LEAN_EXPORT b_lean_obj_res lean_array_get_borrowed_panic(b_lean_obj_arg def_val) {
    lean_panic("Error: index out of bounds");
    return def_val;
}

extern "C" LEAN_EXPORT lean_obj_res lean_array_set_panic(lean_obj_arg a, lean_obj_arg v) {
    lean_dec(v);
    return lean_panic_fn(a, lean_mk_ascii_string_unchecked("Error: index out of bounds"));
}

// =======================================
// Thunks

// Whether `o` is owned by one thread: its count is single-threaded or overflowed from one.
// sync with tests/verif/Verif/runtime/RC.lean (`isUnshared`)
static inline bool is_unshared(object * o) {
    int rc = lean_internal_get_rc(o);
    return rc > 0 || rc <= LEAN_RC_STUCK_ST;
}

extern "C" LEAN_EXPORT b_obj_res lean_thunk_get_core(b_obj_arg t) {
    object * c = lean_to_thunk(t)->m_closure.exchange(nullptr);
    if (c != nullptr) {
        /* Recall that a closure uses the standard calling convention.
           `thunk_get` "consumes" the result `r` by storing it at `to_thunk(t)->m_value`.
           Then, it returns a reference to this result to the caller.
           The behavior is compatible with `cnstr_obj` with also returns a reference
           to be object stored in the constructor object.

           Recall that `apply_1` also consumes `c`'s RC. */
        bool shared = !is_unshared(t);
        // Which thread first forces a shared thunk depends on scheduling, so its evaluation must not
        // count toward that thread's heartbeats.
        uint64_t heartbeats = shared ? get_num_heartbeats() : 0;
        // PROTOTYPE (request heaps): the value of a thunk that does not belong to the request of
        // this thread, such as one of the main heap, outlives the request
        lean_request * req = LEAN_UNLIKELY(lean_g_request_heaps) ? g_request : nullptr;
        bool foreign = req && !request_owns(req, t);
        object * r;
        {
            request_suspension suspension(foreign);
            r = lean_apply_1(c, lean_box(0));
        }
        lean_assert(r != nullptr); /* Closure must return a valid lean object */
        lean_assert(lean_to_thunk(t)->m_value == nullptr);
        // Marking `t` later also marks its value, so the value only needs marking now if `t` is
        // shared already, possibly only since the start of the evaluation. The value of a thunk
        // that is never freed is never freed either, so it is made persistent to spare its readers
        // reference counting. It may share objects with other threads.
        if (!lean_is_st(t) && lean_is_never_freed(t))
            lean_mark_persistent_shared(r);
        else if (!is_unshared(t))
            mark_mt(r);
        if (shared)
            set_heartbeats(heartbeats);
        lean_to_thunk(t)->m_value = r;
        return r;
    } else {
        lean_assert(c == nullptr);
        /* There is another thread executing the closure. We keep waiting for the m_value to be
           set by another thread. */
        while (!lean_to_thunk(t)->m_value) {
            this_thread::yield();
        }
        return lean_to_thunk(t)->m_value;
    }
}

// =======================================
// Mark Persistent

extern "C" void lean_mark_persistent(object * o);
extern "C" void lean_mark_persistent_shared(object * o);

static obj_res mark_persistent_fn(obj_arg o) {
    lean_mark_persistent(o);
    return lean_box(0);
}

static obj_res mark_persistent_shared_fn(obj_arg o) {
    lean_mark_persistent_shared(o);
    return lean_box(0);
}

#if defined(__has_feature)
#if __has_feature(address_sanitizer)
#include <sanitizer/lsan_interface.h>
#endif
#endif

/* Count that `lean_mark_persistent_shared` gives to thread-shared objects: the middle of the sticky
   range, so that adjustments other threads have in flight cannot move it back out of the range. */
#define LEAN_RC_FROZEN (INT_MIN + 0x08000000)

/* Stops reference counting of `o`, which no other thread uses. Returns false if that was already
   the case. */
static bool zero_rc(object * o) {
    if (!lean_has_rc(o))
        return false;
    lean_internal_set_rc(o, 0);
    return true;
}

/* Stops reference counting of `o`, which other threads may use. Returns false if that was already
   the case. */
static bool freeze_rc(object * o) {
    if (lean_is_st(o)) {
        // Only this thread can reach the object.
        lean_internal_set_rc(o, 0);
        return true;
    } else if (lean_is_unstuck_mt(o)) {
        // Other threads may be adjusting the count, so it cannot be set to zero: an adjustment in
        // flight would land on top of the zero and revive the object with a wrong count.
        std::atomic_store_explicit(lean_get_rc_mt_addr(o), LEAN_RC_FROZEN, std::memory_order_relaxed);
        return true;
    } else {
        return false;
    }
}

// Whether `o` can hold child object pointers to traverse. Reads only the 8-byte object header
// already touched when updating `m_rc`, so leaves (`LeanString`, `LeanScalarArray`, 0-object
// constructors) are marked in place without entering the worklist.
static inline bool mark_has_children(object * o) {
    uint8_t tag = lean_ptr_tag(o);
    if (tag <= LeanMaxCtorTag)
        return lean_ctor_num_objs(o) != 0;
    return tag != LeanString && tag != LeanScalarArray;
}

// Marks `o` as persistent (or frozen when `SHARED` and thread-shared) and returns whether its
// children must be traversed. Marking before pushing keeps scalars, already-marked objects,
// duplicate DAG children, leaves, and thread-shared references off the worklist.
template<bool SHARED>
static inline bool mark_persistent_rc_and_has_children(object * o) {
    // Capture thread-sharing before `freeze_rc` overwrites `m_rc`, because other threads may
    // replace and free the contents of a thread-shared reference or thunk.
    bool shared = SHARED && !lean_is_st(o);
    if (!(SHARED ? freeze_rc(o) : zero_rc(o)))
        return false;
#if defined(__has_feature)
#if __has_feature(address_sanitizer)
    // do not report as leak
    // NOTE: Most persistent objects are actually reachable from global
    // variables up to the end of the process. However, this is *not*
    // true for closures inside of persistent thunks, which are
    // "orphaned" after being evaluated.
    __lsan_ignore_object(o);
#endif
#endif
    if (shared && lean_ptr_tag(o) == LeanRef)
        return false;
    return mark_has_children(o);
}

// Outlined from the exported entry points so early exits on scalars, already-marked objects, and
// leaves avoid setting up the `buffer<object*> todo` stack frame and callee-saved register spills.
template<bool SHARED>
LEAN_NOINLINE
static void mark_persistent_core(object * cur) {
    buffer<object*> todo;
    while (true) {
        // Follow the first traversable child directly in `next` rather than pushing and
        // immediately popping it, avoiding worklist traffic on chains such as `List` and `Name`.
        object * next = nullptr;
        auto visit = [&](object * c) {
            if (!lean_is_scalar(c) && mark_persistent_rc_and_has_children<SHARED>(c)) {
                if (next == nullptr) {
                    next = c;
                } else {
                    todo.push_back(c);
                }
            }
        };
        uint8_t tag = lean_ptr_tag(cur);
        if (tag <= LeanMaxCtorTag) {
            object ** it  = lean_ctor_obj_cptr(cur);
            object ** end = it + lean_ctor_num_objs(cur);
            for (; it != end; ++it) visit(*it);
        } else {
            switch (tag) {
            case LeanExternal: {
                object * fn = lean_alloc_closure(SHARED ? (void*)mark_persistent_shared_fn : (void*)mark_persistent_fn, 1, 0);
                lean_to_external(cur)->m_class->m_foreach(lean_to_external(cur)->m_data, fn);
                lean_dec(fn);
                break;
            }
            case LeanTask:
                // Do not wait for unfinished tasks; `resolve_core` marks their values
                // multi-threaded, and an object that is never freed may point to
                // multi-threaded objects.
                if (object * v = lean_to_task(cur)->m_value)
                    visit(v);
                break;
            case LeanPromise:
                visit((lean_object *)lean_to_promise(cur)->m_result);
                break;
            case LeanClosure: {
                object ** it  = lean_closure_arg_cptr(cur);
                object ** end = it + lean_closure_num_fixed(cur);
                for (; it != end; ++it) visit(*it);
                break;
            }
            case LeanArray: {
                object ** it  = lean_array_cptr(cur);
                object ** end = it + lean_array_size(cur);
                for (; it != end; ++it) visit(*it);
                break;
            }
            case LeanThunk: {
                // The thread that forces a shared thunk frees its closure, but its value, once
                // set, stays. `freeze_rc` wrote 0 for unshared objects and `LEAN_RC_FROZEN` for
                // thread-shared ones, so `lean_has_rc(cur)` recovers whether `cur` was shared.
                bool shared = SHARED && lean_has_rc(cur);
                if (!shared)
                    if (object * c = lean_to_thunk(cur)->m_closure) visit(c);
                if (object * v = lean_to_thunk(cur)->m_value) visit(v);
                break;
            }
            case LeanRef:
                // Thread-shared references were already filtered out by `mark_persistent_rc_and_has_children`.
                lean_assert(!SHARED || !lean_has_rc(cur));
                if (object * v = lean_to_ref(cur)->m_value) visit(v);
                break;
            default:
                lean_unreachable();
                break;
            }
        }
        if (next != nullptr) {
            cur = next;
        } else if (!todo.empty()) {
            cur = todo.back();
            todo.pop_back();
        } else {
            break;
        }
    }
}

/* Marks all that `o` reaches as persistent. The caller ensures that no other thread uses these
   objects. */
extern "C" LEAN_EXPORT void lean_mark_persistent(object * o) {
    if (lean_is_scalar(o) || !mark_persistent_rc_and_has_children<false>(o))
        return;
    mark_persistent_core<false>(o);
}

/* Like `lean_mark_persistent`, but other threads may use the objects. Objects they share get a
   frozen count instead of 0: they are never freed and no longer counted, but `lean_is_persistent`
   does not report them, and later reference count operations on them stay out of line. The
   contents of thread-shared references and the closures of thread-shared thunks, which other threads
   may replace and free, are left as they are. */
extern "C" LEAN_EXPORT void lean_mark_persistent_shared(object * o) {
    if (lean_is_scalar(o) || !mark_persistent_rc_and_has_children<true>(o))
        return;
    mark_persistent_core<true>(o);
}

// =======================================
// Mark MT

extern "C" void lean_mark_mt(object * o);

static obj_res mark_mt_fn(obj_arg o) {
    lean_mark_mt(o);
    lean_dec(o);
    return lean_box(0);
}

// Marks an unshared heap object `o` as thread-shared and returns whether its children must be
// traversed. Marking before pushing keeps scalars, already-shared objects, duplicate DAG children,
// and leaves off the worklist.
static inline bool mark_mt_rc_and_has_children(object * o) {
    // A count that overflowed, or is too large for the live thread-shared range, freezes at
    // `LEAN_RC_STICKY`, where no later `lean_mark_mt` takes it for an unshared one.
    // sync with tests/verif/Verif/runtime/RC.lean (`markMtRc`)
    int rc = lean_internal_get_rc(o);
    lean_internal_set_rc(o, rc < 0 || -rc <= LEAN_RC_STICKY_DROP ? LEAN_RC_STICKY : -rc);
    return mark_has_children(o);
}

// Outlined from `lean_mark_mt` so early exits on scalars, already-shared objects, and leaves avoid
// setting up the `buffer<object*> todo` stack frame and callee-saved register spills.
LEAN_NOINLINE
static void mark_mt_core(object * cur) {
    buffer<object*> todo;
    while (true) {
        // Follow the first traversable child directly in `next` rather than pushing and
        // immediately popping it, avoiding worklist traffic on chains such as `List` and `Name`.
        object * next = nullptr;
        auto visit = [&](object * c) {
            if (!lean_is_scalar(c) && is_unshared(c) && mark_mt_rc_and_has_children(c)) {
                if (next == nullptr) {
                    next = c;
                } else {
                    todo.push_back(c);
                }
            }
        };
        uint8_t tag = lean_ptr_tag(cur);
        if (tag <= LeanMaxCtorTag) {
            object ** it  = lean_ctor_obj_cptr(cur);
            object ** end = it + lean_ctor_num_objs(cur);
            for (; it != end; ++it) visit(*it);
        } else {
            switch (tag) {
            case LeanExternal: {
                object * fn = lean_alloc_closure((void*)mark_mt_fn, 1, 0);
                lean_to_external(cur)->m_class->m_foreach(lean_to_external(cur)->m_data, fn);
                lean_dec(fn);
                break;
            }
            case LeanTask:
                visit(lean_task_get(cur));
                break;
            case LeanPromise:
                visit((lean_object *)lean_to_promise(cur)->m_result);
                break;
            case LeanClosure: {
                object ** it  = lean_closure_arg_cptr(cur);
                object ** end = it + lean_closure_num_fixed(cur);
                for (; it != end; ++it) visit(*it);
                break;
            }
            case LeanArray: {
                object ** it  = lean_array_cptr(cur);
                object ** end = it + lean_array_size(cur);
                for (; it != end; ++it) visit(*it);
                break;
            }
            case LeanThunk:
                if (object * c = lean_to_thunk(cur)->m_closure) visit(c);
                if (object * v = lean_to_thunk(cur)->m_value) visit(v);
                break;
            case LeanRef:
                if (object * v = lean_to_ref(cur)->m_value) visit(v);
                break;
            default:
                lean_unreachable();
                break;
            }
        }
        if (next != nullptr) {
            cur = next;
        } else if (!todo.empty()) {
            cur = todo.back();
            todo.pop_back();
        } else {
            break;
        }
    }
}

extern "C" LEAN_EXPORT void lean_mark_mt(object * o) {
#ifndef LEAN_MULTI_THREAD
    return;
#endif
    if (lean_is_scalar(o) || !is_unshared(o) || !mark_mt_rc_and_has_children(o))
        return;
    mark_mt_core(o);
}


// =======================================
// PROTOTYPE: request heaps
//
// In a shared build process, the Lean objects of one elaboration ("request") can live in a heap of
// their own that is destroyed as a whole when the request and all its tasks have finished. The
// request then does not free its data, like a `lean` process that elaborates one file.
// A thread allocates Lean objects from the heap of the request it currently works for. C++ data
// always lives in the main heap. No object of the main heap may point into a request heap when
// that heap is destroyed.

struct lean_request {
    mi_heap_t *           m_heap = nullptr;
    // the request thread plus the queued and running tasks of the request
    std::atomic<size_t>   m_refs{1};
    // an environment that contains all imports, for closures created by initializers
    std::atomic<object *> m_env{nullptr};
    std::atomic<object *> m_opts{nullptr};
    // the idle interpreter caches of this request, one per thread as in a process that elaborates
    // one file; freed with the request
    std::mutex            m_pool_mutex;
    std::unordered_map<pthread_t, void *> m_pool;
    void               (* m_pool_free)(void *) = nullptr;
    // C++ resources owned by objects of the request, which are never finalized: freed with it
    std::unordered_map<void *, void (*)(void *)> m_on_end;
    // debugging (`LEAN_REQUEST_HEAP_DEBUG`): the heap is not freed; its blocks are overwritten, so
    // that a use of an object of a finished request sees invalid pointers and crashes
    bool                  m_debug = false;
    bool                  m_debug_destroy = false;
};

static void request_debug_segv(int, siginfo_t * info, void *) {
    // no allocation here: the fault may have happened inside the allocator
    char msg[160];
    int n = snprintf(msg, sizeof(msg), "request heaps: invalid memory access at %p, possibly an object of a finished request\n", info->si_addr);
    if (write(2, msg, n) < 0) {}
    void * frames[64];
    int count = backtrace(frames, 64);
    backtrace_symbols_fd(frames, count, 2);
    _exit(139);
}

static bool request_debug_poison(const mi_heap_t *, const mi_heap_area_t *, void * block, size_t block_size, void *) {
    if (block) memset(block, 0xDD, block_size);
    return true;
}

// the request of this thread while it runs code that must allocate in the main heap
LEAN_THREAD_PTR(lean_request, g_suspended_request);
static std::atomic<size_t> g_num_requests(0);
static std::atomic<size_t> g_num_destroyed_requests(0);

static lean_request * request_enter(lean_request * r) {
    lean_request * prev = g_request;
    g_request = r;
    lean_g_tls.mi_theap_default = r ? mi_heap_theap(r->m_heap) : mi_theap_get_default();
    return prev;
}

static bool request_owns(lean_request * r, void * p) {
    return mi_heap_contains(r->m_heap, p);
}

static size_t rss_anon_kb() {
    size_t kb = 0;
    if (FILE * f = fopen("/proc/self/status", "r")) {
        char line[256];
        while (fgets(line, sizeof(line), f))
            if (sscanf(line, "RssAnon: %zu kB", &kb) == 1) break;
        fclose(f);
    }
    return kb;
}

struct heap_area_sums {
    size_t m_committed = 0;
    size_t m_used = 0;
};

static bool heap_area_visit(const mi_heap_t *, const mi_heap_area_t * area, void * block, size_t, void * arg) {
    if (!block) {
        heap_area_sums * s = static_cast<heap_area_sums *>(arg);
        s->m_committed += area->committed;
        s->m_used += area->used * area->full_block_size;
    }
    return true;
}

static std::atomic<bool> g_idle_memory(false);

/* Returns idle memory to the system: free ranges of the allocator's arenas, and free pages of the
   C library's heaps, which C++ code of the runtime and the kernel uses. */
static void return_idle_memory() {
    // only the free ranges of the arenas; a full collection would also empty the caches of the threads
    static bool full = getenv("LEAN_BUILD_WORKER_PURGE_FULL") != nullptr;
    if (full) mi_collect(true); else mi_arenas_purge();
#if defined(__GLIBC__)
    static bool no_trim = getenv("LEAN_BUILD_WORKER_NO_TRIM") != nullptr;
    if (!no_trim) malloc_trim(0);
#endif
}

extern "C" void lean_request_restore_globals();
static std::atomic<size_t> g_request_generation(0);
static void request_wake_idle_workers();
// constructed on first use: other translation units register from their static initializers
static std::vector<void (*)()> & request_resets() {
    static std::vector<void (*)()> * resets = new std::vector<void (*)()>();
    return *resets;
}

/* Registers a function that returns process-wide C++ state to that of a fresh process when a
   request ends, before the heap of the request is destroyed. */
extern "C" LEAN_EXPORT void lean_request_register_reset(void (*reset)()) {
    request_resets().push_back(reset);
}

static void request_release(lean_request * r) {
    while (true) {
        if (r->m_refs.fetch_sub(1) != 1)
            return;
        lean_assert(g_request == nullptr);
        // Free what the request owns outside its heap while its objects are valid. This drops
        // objects of the request, which can run Lean code and enqueue tasks of the request, e.g.
        // those that wait for a promise that is dropped. So the request stays alive and current
        // meanwhile, and is only destroyed if nothing new came up.
        r->m_refs++;
        request_enter(r);
        std::unordered_map<pthread_t, void *> pool;
        std::unordered_map<void *, void (*)(void *)> on_end;
        {
            std::lock_guard<std::mutex> lock(r->m_pool_mutex);
            pool.swap(r->m_pool);
            on_end.swap(r->m_on_end);
        }
        for (auto const & p : pool)
            r->m_pool_free(p.second);
        for (auto const & p : on_end)
            p.second(p.first);
        g_suspended_request = nullptr;
        request_enter(nullptr);
        if (r->m_refs.fetch_sub(1) != 1)
            return; // a task of the request is pending; it releases the request again
        bool empty;
        {
            std::lock_guard<std::mutex> lock(r->m_pool_mutex);
            empty = r->m_pool.empty() && r->m_on_end.empty();
        }
        if (empty)
            break;
        // the cleanup left new caches behind: go around again
        r->m_refs++;
    }
    static const char * purge_env = getenv("LEAN_BUILD_WORKER_PURGE");
    static bool heap_log = getenv("LEAN_BUILD_WORKER_HEAP_LOG") != nullptr;
    heap_area_sums sums;
    if ((purge_env && atol(purge_env) > 0) || heap_log)
        mi_heap_visit_blocks(r->m_heap, false, heap_area_visit, &sums);
    // back to the state of a fresh process, while the objects of the request still exist
    for (void (*reset)() : request_resets()) reset();
    lean_request_restore_globals();
    if (r->m_debug)
        mi_heap_visit_blocks(r->m_heap, true, request_debug_poison, nullptr);
    // level 1 keeps the heap, so that its blocks stay overwritten for the rest of the process
    if (!r->m_debug || r->m_debug_destroy)
        mi_heap_destroy(r->m_heap);
    delete r;
    g_num_destroyed_requests++;
    // this thread and the idle pool threads release their empty pages of the main heap
    static bool collect_threads = getenv("LEAN_BUILD_WORKER_NO_THREAD_COLLECT") == nullptr;
    if (collect_threads) {
        mi_collect(false);
        g_request_generation++;
        request_wake_idle_workers();
    }
    /* The worker returns idle memory to the system after each request.
       `LEAN_BUILD_WORKER_PURGE=<MB>` does so only if the heap had at least that much committed,
       and `LEAN_BUILD_WORKER_PURGE=off` never. */
    static bool purge_off = purge_env && strcmp(purge_env, "off") == 0;
    static size_t purge_min = purge_env ? static_cast<size_t>(atol(purge_env)) << 20 : 0;
    bool purged = !purge_off && sums.m_committed >= purge_min;
    /* `LEAN_BUILD_WORKER_PURGE_INTERVAL=<ms>`: at most one return per interval. In between, a
       worker keeps at most the largest amount that its requests in the interval used. */
    static const char * interval_env = getenv("LEAN_BUILD_WORKER_PURGE_INTERVAL");
    static long interval_ms = interval_env ? atol(interval_env) : 0;
    static std::atomic<long> last_purge_ms(0);
    if (purged && interval_ms > 0) {
        long now = std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now().time_since_epoch()).count();
        long last = last_purge_ms.load();
        if (now - last < interval_ms || !last_purge_ms.compare_exchange_strong(last, now))
            purged = false;
    }
    if (purged) return_idle_memory();
    else g_idle_memory = true;
    if (heap_log) {
        // the main heap cannot be visited here: other threads may allocate in it
        heap_area_sums main_sums;
        fprintf(stderr, "build worker: heap log: request committed %zu KB used %zu KB; main committed %zu KB used %zu KB; process %zu KB; purged %d\n",
                sums.m_committed >> 10, sums.m_used >> 10, main_sums.m_committed >> 10, main_sums.m_used >> 10, rss_anon_kb(), purged ? 1 : 0);
    }
}

/* Returns idle memory of the allocator to the system if a request ended since the last return. */
extern "C" LEAN_EXPORT void lean_request_purge_idle() {
    if (g_idle_memory.exchange(false))
        return_idle_memory();
}


/* Sums the anonymous memory of the process by kind of mapping, in kB: private copies of pages of
   mapped module files (`.olean*`, `.ir*`), and everything else. */
extern "C" LEAN_EXPORT void lean_request_memory_by_mapping(size_t * files_kb, size_t * other_kb, size_t * num_file_mappings) {
    *files_kb = 0; *other_kb = 0; *num_file_mappings = 0;
    FILE * f = fopen("/proc/self/smaps", "r");
    if (!f) return;
    char line[4352];
    bool is_file = false;
    while (fgets(line, sizeof(line), f)) {
        size_t kb;
        // a mapping line starts with an address range in lower-case hex
        if (isxdigit(static_cast<unsigned char>(line[0])) && !isupper(static_cast<unsigned char>(line[0]))) {
            is_file = strstr(line, ".olean") != nullptr || strstr(line, ".ir") != nullptr;
            if (is_file) (*num_file_mappings)++;
        } else if (sscanf(line, "Anonymous: %zu kB", &kb) == 1) {
            if (is_file) *files_kb += kb; else *other_kb += kb;
        }
    }
    fclose(f);
}

struct main_heap_histogram {
    std::unordered_map<size_t, size_t> m_by_size;
    // bytes by kind of Lean object (constructor, closure, ...) and by reference count state
    // (0 persistent, 1 shared between threads, 2 owned by one thread)
    size_t m_kinds[12][3] = {};
    // per block size: number of pages, committed bytes, used bytes
    std::unordered_map<size_t, std::array<size_t, 3>> m_areas;
    size_t m_total = 0;
    size_t m_blocks = 0;
};

static bool main_heap_visit(const mi_heap_t *, const mi_heap_area_t * area, void * block, size_t block_size, void * arg) {
    if (block) {
        main_heap_histogram * h = static_cast<main_heap_histogram *>(arg);
        h->m_by_size[block_size]++;
        h->m_total += block_size;
        h->m_blocks++;
        lean_object * o = static_cast<lean_object *>(block);
        unsigned tag = lean_ptr_tag(o);
        unsigned kind = tag <= LeanMaxCtorTag ? 0 : tag - LeanMaxCtorTag;
        if (kind < 12) h->m_kinds[kind][o->m_rc == 0 ? 0 : o->m_rc < 0 ? 1 : 2] += block_size;
    } else {
        main_heap_histogram * h = static_cast<main_heap_histogram *>(arg);
        auto & a = h->m_areas[area->block_size];
        a[0]++; a[1] += area->committed; a[2] += area->used * area->full_block_size;
    }
    return true;
}

/* Prints the mappings with the most anonymous memory, and the statistics of the allocator. */
extern "C" LEAN_EXPORT void lean_request_mappings_report() {
    struct row { size_t m_anon; size_t m_size; std::string m_name; };
    std::vector<row> rows;
    if (FILE * f = fopen("/proc/self/smaps", "r")) {
        char line[4352];
        while (fgets(line, sizeof(line), f)) {
            size_t kb; unsigned long lo, hi; int off = 0;
            if (isxdigit(static_cast<unsigned char>(line[0])) && !isupper(static_cast<unsigned char>(line[0]))
                && sscanf(line, "%lx-%lx %*s %*s %*s %*s %n", &lo, &hi, &off) >= 2) {
                std::string name = off > 0 ? std::string(line + off) : std::string();
                while (!name.empty() && (name.back() == '\n' || name.back() == ' ')) name.pop_back();
                rows.push_back({0, (hi - lo) >> 10, name.empty() ? std::string("(no name)") : name});
            } else if (!rows.empty() && sscanf(line, "Anonymous: %zu kB", &kb) == 1) {
                rows.back().m_anon = kb;
            }
        }
        fclose(f);
    }
    std::sort(rows.begin(), rows.end(), [](row const & a, row const & b) { return a.m_anon > b.m_anon; });
    for (size_t i = 0; i < rows.size() && i < 12; i++)
        fprintf(stderr, "build worker: mapping: anonymous %zu MB of %zu MB: %s\n",
                rows[i].m_anon >> 10, rows[i].m_size >> 10, rows[i].m_name.c_str());
    mi_stats_print(nullptr);
    // `LEAN_BUILD_WORKER_SMAPS_DIR`: keep the full mapping table for offline analysis
    if (const char * dir = getenv("LEAN_BUILD_WORKER_SMAPS_DIR")) {
        std::string arenas = std::string(dir) + "/arenas." + std::to_string(getpid());
        if (FILE * o = fopen(arenas.c_str(), "w")) {
            mi_register_output([](const char * msg, void * arg) { fputs(msg, static_cast<FILE *>(arg)); }, o);
            mi_arenas_print();
            mi_register_output(nullptr, nullptr);
            fclose(o);
        }
        std::string out = std::string(dir) + "/smaps." + std::to_string(getpid());
        if (FILE * in = fopen("/proc/self/smaps", "r")) {
            if (FILE * o = fopen(out.c_str(), "w")) {
                char buf[65536]; size_t n;
                while ((n = fread(buf, 1, sizeof(buf), in)) > 0) fwrite(buf, 1, n, o);
                fclose(o);
            }
            fclose(in);
        }
    }
}

/* Prints the live blocks of the main heap by block size, largest total first. */
extern "C" LEAN_EXPORT void lean_request_main_heap_report() {
    main_heap_histogram h;
    mi_heap_visit_blocks(mi_heap_main(), true, main_heap_visit, &h);
    std::vector<std::pair<size_t, size_t>> rows;
    for (auto const & p : h.m_by_size)
        rows.push_back({p.first * p.second, p.first});
    std::sort(rows.begin(), rows.end(), [](std::pair<size_t, size_t> const & a, std::pair<size_t, size_t> const & b) { return a.first > b.first; });
    fprintf(stderr, "build worker: main heap: %zu MB in %zu live blocks\n", h.m_total >> 20, h.m_blocks);
    for (size_t i = 0; i < rows.size() && i < 14; i++)
        fprintf(stderr, "build worker: main heap:   block size %zu: %zu blocks, %zu MB\n",
                rows[i].second, h.m_by_size[rows[i].second], rows[i].first >> 20);
    static char const * const kind_names[12] = { "constructor", "promise", "closure", "array", "struct array", "scalar array", "string", "big number", "thunk", "task", "reference", "external" };
    for (unsigned k = 0; k < 12; k++)
        if (h.m_kinds[k][0] + h.m_kinds[k][1] + h.m_kinds[k][2] > 0)
            fprintf(stderr, "build worker: main kinds: %s: persistent %zu KB, shared %zu KB, thread-owned %zu KB\n",
                    kind_names[k], h.m_kinds[k][0] >> 10, h.m_kinds[k][1] >> 10, h.m_kinds[k][2] >> 10);
    for (auto const & p : h.m_areas)
        fprintf(stderr, "build worker: main pages: block size %zu: %zu pages, committed %zu KB, used %zu KB\n",
                p.first, p.second[0], p.second[1] >> 10, p.second[2] >> 10);
}

/* Reports the anonymous memory of the process now and after returning idle memory of the
   allocator to the system; the difference is memory that no object uses. */
extern "C" LEAN_EXPORT void lean_request_memory_report(size_t * before_kb, size_t * after_kb) {
    *before_kb = rss_anon_kb();
    return_idle_memory();
    *after_kb = rss_anon_kb();
}

extern "C" LEAN_EXPORT void * lean_request_current() {
    return g_request ? g_request : g_suspended_request;
}

/* Whether `p` is an object of the heap of this thread's request. */
extern "C" LEAN_EXPORT bool lean_request_owns(void * p) {
    lean_request * r = g_request ? g_request : g_suspended_request;
    return r && mi_heap_contains(r->m_heap, p);
}

extern "C" LEAN_EXPORT bool lean_request_active() {
    return g_request != nullptr;
}

/* Whether this thread runs code of a request in the main heap, such as initializers. */
extern "C" LEAN_EXPORT bool lean_request_is_suspended() {
    return g_suspended_request != nullptr;
}

/* The environment and options of the current request for closures of initializers, borrowed. */
extern "C" LEAN_EXPORT bool lean_request_get_env(object ** env, object ** opts) {
    lean_request * r = g_request ? g_request : g_suspended_request;
    if (!r || !r->m_env.load()) return false;
    *env = r->m_env.load();
    *opts = r->m_opts.load();
    return true;
}

/* Takes the idle caches of this thread for the current request if `matches` accepts them. */
extern "C" LEAN_EXPORT void * lean_request_pool_take(bool (*matches)(void *, void *), void * arg) {
    lean_request * r = g_request ? g_request : g_suspended_request;
    if (!r) return nullptr;
    std::lock_guard<std::mutex> lock(r->m_pool_mutex);
    auto it = r->m_pool.find(pthread_self());
    if (it == r->m_pool.end() || !matches(it->second, arg))
        return nullptr;
    void * c = it->second;
    r->m_pool.erase(it);
    return c;
}

/* Makes `c` the idle caches of this thread for the current request, and frees the previous ones. */
extern "C" LEAN_EXPORT void lean_request_pool_put(void * c, void (*free_fn)(void *)) {
    lean_request * r = g_request ? g_request : g_suspended_request;
    lean_assert(r);
    void * old = nullptr;
    {
        std::lock_guard<std::mutex> lock(r->m_pool_mutex);
        r->m_pool_free = free_fn;
        auto it = r->m_pool.find(pthread_self());
        if (it != r->m_pool.end()) {
            old = it->second;
            it->second = c;
        } else {
            r->m_pool[pthread_self()] = c;
        }
    }
    // dropping cached values can run Lean code
    if (old) free_fn(old);
}

/* Frees the C++ resource `p` with `fn` when the current request ends, unless
   `lean_request_cancel_on_end` is called first. Returns false if there is no request. */
extern "C" LEAN_EXPORT bool lean_request_on_end(void * p, void (*fn)(void *)) {
    lean_request * r = g_request ? g_request : g_suspended_request;
    if (!r) return false;
    std::lock_guard<std::mutex> lock(r->m_pool_mutex);
    r->m_on_end[p] = fn;
    return true;
}

extern "C" LEAN_EXPORT void lean_request_cancel_on_end(void * p) {
    lean_request * r = g_request ? g_request : g_suspended_request;
    if (!r) return;
    std::lock_guard<std::mutex> lock(r->m_pool_mutex);
    r->m_on_end.erase(p);
}

/* requestBegin : BaseIO Unit -- the calling thread starts a request */
extern "C" LEAN_EXPORT obj_res lean_request_begin() {
    lean_request * r = new lean_request();
    lean_g_request_heaps = true;
    static bool debug = getenv("LEAN_REQUEST_HEAP_DEBUG") != nullptr;
    if (debug) {
        static bool installed = []() {
            struct sigaction sa;
            memset(&sa, 0, sizeof(sa));
            sa.sa_sigaction = request_debug_segv;
            sa.sa_flags = SA_SIGINFO;
            sigaction(SIGSEGV, &sa, nullptr);
            return true;
        }();
        (void)installed;
        r->m_debug = true;
        // level 2 frees the heap after overwriting it, which finds less but needs no extra memory
        r->m_debug_destroy = getenv("LEAN_REQUEST_HEAP_DEBUG")[0] == '2';
    }
    if (!r->m_heap) {
        /* For experiments, `LEAN_BUILD_WORKER_ARENA=<GiB>` puts request heaps into their own
           address range. It did not lower the memory further once the worker returned free ranges
           smaller than a huge page, and a request cannot grow past the range. */
        // a function-local static, not `std::call_once`: that one needs a thread-local of
        // libstdc++, which does not link into static executables
        static mi_arena_id_t arena;
        static bool has_arena = [&]() {
            bool has_arena = false;
            const char * gb = getenv("LEAN_BUILD_WORKER_ARENA");
            size_t size = gb ? static_cast<size_t>(atol(gb)) : 0;
            if (size > 0)
                has_arena = mi_reserve_os_memory_ex(size << 30, getenv("LEAN_BUILD_WORKER_ARENA_COMMIT") != nullptr, false, true, &arena) == 0;
            if (!getenv("LEAN_BUILD_WORKER_KEEP_ALLOCATOR_OPTIONS")) {
                /* The worker returns memory itself when a request ends. It gives the pages up
                   lazily (`MADV_FREE`): the system takes them only when it is short of memory, so
                   the next request reuses them without page faults. Free ranges smaller than a
                   huge page count too, because objects of the main heap sit between them. */
                mi_option_set(mi_option_purge_decommits, 0);
                mi_option_set(mi_option_purge_delay, 100000);
                mi_option_set(mi_option_arena_purge_min_size, 64);
            }
            return has_arena;
        }();
        r->m_heap = has_arena ? mi_heap_new_in_arena(arena) : mi_heap_new();
    }
    g_num_requests++;
    request_enter(r);
    return box(0);
}

/* requestEnd : BaseIO Unit -- the calling thread ends its request */
extern "C" LEAN_EXPORT obj_res lean_request_end() {
    lean_request * r = g_request;
    if (r) {
        request_enter(nullptr);
        request_release(r);
    }
    return box(0);
}

/* requestSetEnv (env : @& Environment) (opts : @& Options) : BaseIO Unit */
extern "C" LEAN_EXPORT obj_res lean_request_set_env(b_obj_arg env, b_obj_arg opts) {
    if (lean_request * r = g_request) {
        // never released: the objects die with the heap
        lean_inc(env);
        lean_inc(opts);
        r->m_env.store(env);
        r->m_opts.store(opts);
    }
    return box(0);
}

/* requestSuspend : BaseIO USize -- allocate in the main heap until `requestResume` */
extern "C" LEAN_EXPORT size_t lean_request_suspend() {
    lean_request * r = request_enter(nullptr);
    if (r) g_suspended_request = r;
    // zero if there is no request or it is suspended already
    return reinterpret_cast<size_t>(r);
}

/* requestResume (token : USize) : BaseIO Unit */
extern "C" LEAN_EXPORT obj_res lean_request_resume(size_t token) {
    if (lean_request * r = reinterpret_cast<lean_request *>(token)) {
        g_suspended_request = nullptr;
        request_enter(r);
    }
    return box(0);
}

/* requestStats : BaseIO (Nat × Nat) -- requests started and heaps destroyed */
extern "C" LEAN_EXPORT obj_res lean_request_stats() {
    object * r = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(r, 0, lean_usize_to_nat(g_num_requests.load()));
    lean_ctor_set(r, 1, lean_usize_to_nat(g_num_destroyed_requests.load()));
    return r;
}

extern "C" LEAN_EXPORT void lean_request_counts(size_t * started, size_t * destroyed) {
    *started = g_num_requests.load();
    *destroyed = g_num_destroyed_requests.load();
}

// =======================================
// Tasks

LEAN_THREAD_PTR(lean_task_object, g_current_task_object);

static lean_task_imp * alloc_task_imp(obj_arg c, unsigned prio, bool keep_alive) {
    lean_task_imp * imp = (lean_task_imp*)lean_alloc_small_object(sizeof(lean_task_imp));
    imp->m_closure     = c;
    imp->m_head_dep    = nullptr;
    imp->m_next_dep    = nullptr;
    imp->m_prio        = prio;
    imp->m_canceled    = false;
    imp->m_keep_alive  = keep_alive;
    imp->m_deleted     = false;
    // a task created while the request is suspended still belongs to it
    imp->m_request     = !LEAN_UNLIKELY(lean_g_request_heaps) ? nullptr : g_request ? g_request : g_suspended_request;
    return imp;
}

static void free_task_imp(lean_task_imp * imp) {
    lean_free_small_object((lean_object*)imp);
}

static void free_task(lean_task_object * t) {
    lean_task_imp* imp = t->m_imp.load(std::memory_order_relaxed);
    if (imp) free_task_imp(imp);
    lean_free_small_object((lean_object*)t);
}

struct scoped_current_task_object : flet<lean_task_object *> {
    scoped_current_task_object(lean_task_object * t):flet(g_current_task_object, t) {}
};

class task_manager {
    mutex                                         m_mutex;
    std::vector<std::unique_ptr<lthread>>         m_std_workers;
    unsigned                                      m_idle_std_workers{0};
    // Workers that left their loop during shutdown; they stay in `m_std_workers` until joined.
    unsigned                                      m_exited_std_workers{0};
    unsigned                                      m_max_std_workers{0};
    unsigned                                      m_num_dedicated_workers{0};
    // Threads running a task that wait for another task.
    unsigned                                      m_num_waiting_workers{0};
    std::deque<lean_task_object *>                m_queues[LEAN_MAX_PRIO+1];
    unsigned                                      m_queues_size{0};
    unsigned                                      m_max_prio{0};
    condition_variable                            m_queue_cv;
    condition_variable                            m_task_finished_cv;
    /* PROTOTYPE (shared build process): `wait_for` waits on one of several condition variables,
       chosen by the task's address, so that a finished task does not wake all waiting threads of
       the process. `m_task_finished_cv` remains for `wait_any`. */
    static constexpr size_t                       c_num_task_cvs = 64;
    condition_variable                            m_task_finished_cvs[c_num_task_cvs];
    unsigned                                      m_num_wait_any{0};
    condition_variable & task_finished_cv(lean_task_object * t) {
        return m_task_finished_cvs[(reinterpret_cast<uintptr_t>(t) >> 6) % c_num_task_cvs];
    }
    condition_variable                            m_dedicated_finished_cv;
    bool                                          m_shutting_down{false};

    lean_task_object * dequeue() {
        lean_assert(m_queues_size != 0);
        std::deque<lean_task_object *> & q = m_queues[m_max_prio];
        lean_assert(!q.empty());
        lean_task_object * result      = q.front();
        q.pop_front();
        m_queues_size--;
        if (q.empty()) {
            while (m_max_prio > 0) {
                --m_max_prio;
                if (!m_queues[m_max_prio].empty())
                    break;
            }
        }
        return result;
    }

    void enqueue_core(unique_lock<mutex> & lock, lean_task_object * t) {
        lean_task_imp* imp = t->m_imp.load(std::memory_order_relaxed);
        lean_assert(imp);
        unsigned prio = imp->m_prio;
        if (prio == LEAN_SYNC_PRIO) {
            run_task(lock, t);
            return;
        }
        if (imp->m_request)
            static_cast<lean_request *>(imp->m_request)->m_refs++;
        if (prio > LEAN_MAX_PRIO) {
            spawn_dedicated_worker(t);
            return;
        }
        if (prio > m_max_prio)
            m_max_prio = prio;
        m_queues[prio].push_back(t);
        m_queues_size++;
        if (!m_idle_std_workers && m_std_workers.size() - m_exited_std_workers < m_max_std_workers)
            spawn_worker();
        else
            m_queue_cv.notify_one();
    }

    void deactivate_task_core(unique_lock<mutex> & lock, lean_task_object * t) {
        lean_task_imp* imp = t->m_imp.load(std::memory_order_relaxed);
        object * c              = imp->m_closure;
        lean_task_object * it   = imp->m_head_dep;
        imp->m_closure     = nullptr;
        imp->m_head_dep    = nullptr;
        imp->m_deleted     = true;
        imp->m_canceled.store(true, std::memory_order_relaxed);
        lock.unlock();
        while (it) {
            lean_task_imp* imp = it->m_imp.load(std::memory_order_relaxed);
            lean_assert(imp->m_deleted);
            lean_task_object * next_it = imp->m_next_dep;
            free_task(it);
            it = next_it;
        }
        if (c) dec_ref(c);
        lock.lock();
    }

    // During shutdown too: a task that finishes then (a dedicated one, or one waiting for another) may
    // enqueue a task after every worker has exited. The destructor joins workers added meanwhile.
    void spawn_worker() {
        m_std_workers.emplace_back(new lthread([this]() {
            save_stack_info(false);
            unique_lock<mutex> lock(m_mutex);
            m_idle_std_workers++;
            while (true) {
                if (m_queues_size == 0) {
                    if (m_shutting_down) {
                        // We're done
                        break;
                    }
                    /* PROTOTYPE (request heaps): when a request ended since this thread last
                       looked, give the pages of the main heap that this thread holds and that
                       are empty back to the allocator. Each thread has pages of its own for each
                       object size, so a worker with many threads otherwise keeps many pages that
                       hold nothing. */
                    static thread_local size_t seen_generation = 0;
                    size_t generation = g_request_generation.load(std::memory_order_relaxed);
                    if (seen_generation != generation) {
                        seen_generation = generation;
                        lock.unlock();
                        mi_collect(false);
                        lock.lock();
                        continue;
                    }
                    // Wait for new tasks
                    m_queue_cv.wait(lock);
                    continue;
                }

                // There's work to be done.
                // If we have reached the maximum number of standard workers (because the
                // maximum was decreased by `task_get`), wait for someone else to become
                // idle before picking up new work.
                // But during shutdown, we skip this throttling:
                // because the finalizer might have called m_queue_cv.notify_all() for the last
                // time, we don't want to get stuck behind the wait().
                if (!m_shutting_down &&
                    m_std_workers.size() - m_idle_std_workers >= m_max_std_workers) {
                    m_queue_cv.wait(lock);
                    continue;
                }

                lean_task_object * t = dequeue();
                m_idle_std_workers--;
                lean_request * r = static_cast<lean_request *>(t->m_imp.load(std::memory_order_relaxed)->m_request);
                request_enter(r);
                run_task(lock, t);
                // An idle worker works for no request, whatever the task left behind, e.g. when a
                // C++ exception skipped the end of a suspension.
                g_suspended_request = nullptr;
                request_enter(nullptr);
                if (r) {
                    // may destroy the heap; this thread holds no object of the request any more
                    lock.unlock();
                    request_release(r);
                    lock.lock();
                }
                m_idle_std_workers++;
                reset_heartbeat();
            }
            m_idle_std_workers--;
            m_exited_std_workers++;
        }));
    }

    void spawn_dedicated_worker(lean_task_object * t) {
        m_num_dedicated_workers++;
        lthread([this, t]() {
            save_stack_info(false);
            unique_lock<mutex> lock(m_mutex);
            lean_request * r = static_cast<lean_request *>(t->m_imp.load(std::memory_order_relaxed)->m_request);
            request_enter(r);
            run_task(lock, t);
            g_suspended_request = nullptr;
            request_enter(nullptr);
            // The thread finalizers can free Lean objects. They must finish before `~task_manager`
            // stops waiting for this worker, which can be right before the process exits.
            lock.unlock();
            run_thread_finalizers();
            if (r) request_release(r);
            lock.lock();
            m_num_dedicated_workers--;
            m_dedicated_finished_cv.notify_all();
        });
        // `lthread` will be implicitly freed, which frees up its control resources but does not terminate the thread
    }

    void run_task(unique_lock<mutex> & lock, lean_task_object * t) {
        lean_task_imp* imp = t->m_imp.load(std::memory_order_relaxed);
        lean_assert(imp);
        if (imp->m_deleted) {
            free_task(t);
            return;
        }
        reset_heartbeat();
        object * v = nullptr;
        {
            scoped_current_task_object scope_cur_task(t);
            object * c = imp->m_closure;
            imp->m_closure = nullptr;
            lock.unlock();
            v = lean_apply_1(c, box(0));
            // If deactivation was delayed by `m_keep_alive`, deactivate after the final execution (`v != nulltpr`)
            if (v != nullptr && imp->m_keep_alive) {
                lean_dec_ref((lean_object*)t);
            }
            lock.lock();
        }
        lean_assert(imp);
        if (imp->m_deleted) {
            lock.unlock();
            if (v) lean_dec(v);
            free_task(t);
            lock.lock();
        } else if (v != nullptr) {
            lean_assert(imp->m_closure == nullptr);
            resolve_core(lock, t, v);
        } else {
            // `bind` task has not finished yet, re-add as dependency of nested task
            // NOTE: closure MUST be extracted before unlocking the mutex as otherwise
            // another thread could deactivate the task and empty `m_clousure` in
            // between.
            object * c = imp->m_closure;
            lock.unlock();
            add_dep(lean_to_task(closure_arg_cptr(c)[0]), t);
            lock.lock();
        }
    }

    void resolve_core(unique_lock<mutex> & lock, lean_task_object * t, object * v) {
        mark_mt(v);
        /* Extract everything from `t` before setting m_value.  Once m_value
           is set, lock-free readers (lean_task_get) can observe the result,
           drop their last ref, and free `t` — so `t` must not be accessed
           after the store.  This is safe because handle_finished only uses
           `imp`, never `t`. */
        lean_task_imp * imp = t->m_imp;
        t->m_imp   = nullptr;
        t->m_value = v;
        /* `t` may be freed at any point after this line. */
        handle_finished(lock, imp);
        free_task_imp(imp);
        // only the address of `t` is used
        task_finished_cv(t).notify_all();
        if (m_num_wait_any > 0)
            m_task_finished_cv.notify_all();
    }

    void handle_finished(unique_lock<mutex> & lock, lean_task_imp * imp) {
        lean_task_object * it = imp->m_head_dep;
        imp->m_head_dep = nullptr;
        while (it) {
            lean_task_imp* it_imp = it->m_imp.load(std::memory_order_relaxed);
            if (imp->m_canceled.load(std::memory_order_relaxed))
                it_imp->m_canceled.store(true, std::memory_order_relaxed);
            lean_task_object * next_it = it_imp->m_next_dep;
            it_imp->m_next_dep = nullptr;
            if (it_imp->m_deleted) {
                free_task(it);
            } else {
                enqueue_core(lock, it);
            }
            it = next_it;
        }
    }

    object * wait_any_check(object * task_list) {
        object * it = task_list;
        while (!is_scalar(it)) {
            object * head = lean_ctor_get(it, 0);
            if (lean_to_task(head)->m_value)
                return head;
            it = cnstr_get(it, 1);
        }
        return nullptr;
    }

public:
    /* Wakes the idle workers, so that they notice that a request ended. */
    void wake_idle_workers() {
        unique_lock<mutex> lock(m_mutex);
        m_queue_cv.notify_all();
    }

    task_manager(unsigned max_std_workers):
        m_max_std_workers(max_std_workers) {
    }

    ~task_manager() {
        unique_lock<mutex> lock(m_mutex);
        m_shutting_down = true;
        m_queue_cv.notify_all();
#ifndef LEAN_EMSCRIPTEN
        // Joins every worker, including those that running tasks spawn meanwhile; indices stay valid
        // as `m_std_workers` grows.
        size_t joined = 0;
        while (true) {
            if (joined < m_std_workers.size()) {
                lthread * t = m_std_workers[joined++].get();
                lock.unlock();
                t->join();
                lock.lock();
            } else if (m_num_dedicated_workers > 0) {
                m_dedicated_finished_cv.wait(lock);
            } else {
                break;
            }
        }
        // never seems to terminate under Emscripten
#endif
    }

    void enqueue(lean_task_object * t) {
        unique_lock<mutex> lock(m_mutex);
        enqueue_core(lock, t);
    }

    // A `(sync := true)` continuation counts only if the thread that runs it inline is a task's.
    // Unless `waiting`, a task that waits for another task does not count.
    bool has_work(bool waiting) {
        unique_lock<mutex> lock(m_mutex);
        size_t running = m_std_workers.size() - m_exited_std_workers - m_idle_std_workers + m_num_dedicated_workers;
        return m_queues_size > 0 || running > (waiting ? 0 : m_num_waiting_workers);
    }

    void resolve(lean_task_object * t, object * v) {
        if (t->m_value) {
            dec(v);
            return;
        }
        unique_lock<mutex> lock(m_mutex);
        if (t->m_value) {
            lock.unlock(); // `dec(v)` could lead to `deactivate_task` trying to take the lock
            dec(v);
            return;
        }
        resolve_core(lock, t, v);
    }

    void add_dep(lean_task_object * t1, lean_task_object * t2) {
        lean_assert(t2->m_value == nullptr);
        if (t1->m_value) {
            enqueue(t2);
            return;
        }
        unique_lock<mutex> lock(m_mutex);
        lean_assert(t2->m_value == nullptr);
        if (t1->m_value) {
            enqueue_core(lock, t2);
            return;
        }
        t2->m_imp.load(std::memory_order_relaxed)->m_next_dep = t1->m_imp.load(std::memory_order_relaxed)->m_head_dep;
        t1->m_imp.load(std::memory_order_relaxed)->m_head_dep = t2;
    }

    void wait_for(lean_task_object * t) {
        if (t->m_value)
            return;
        unique_lock<mutex> lock(m_mutex);
        if (t->m_value)
            return;
        // see `Task.get`
        bool in_pool = g_current_task_object && g_current_task_object->m_imp.load(std::memory_order_relaxed)->m_prio <= LEAN_MAX_PRIO;
        if (g_current_task_object && g_current_task_object->m_imp.load(std::memory_order_relaxed)->m_prio == LEAN_SYNC_PRIO) {
            lean_panic("`Task.get` called from a `(sync := true)` task");
        }
        if (in_pool) {
            m_max_std_workers++;
            if (m_idle_std_workers == 0)
                spawn_worker();
            else
                m_queue_cv.notify_one();
        }
        bool worker = g_current_task_object != nullptr;
        if (worker) m_num_waiting_workers++;
        task_finished_cv(t).wait(lock, [&]() { return t->m_value != nullptr; });
        if (worker) m_num_waiting_workers--;
        if (in_pool) {
            m_max_std_workers--;
        }
    }

    object * wait_any(object * task_list) {
        if (object * t = wait_any_check(task_list))
            return t;
        unique_lock<mutex> lock(m_mutex);
        // A `(sync := true)` task may run inline on a thread that is not a worker.
        bool worker = g_current_task_object != nullptr
            && g_current_task_object->m_imp.load(std::memory_order_relaxed)->m_prio != LEAN_SYNC_PRIO;
        if (worker) m_num_waiting_workers++;
        m_num_wait_any++;
        while (true) {
            if (object * t = wait_any_check(task_list)) {
                if (worker) m_num_waiting_workers--;
                m_num_wait_any--;
                return t;
            }
            m_task_finished_cv.wait(lock);
        }
    }

    void deactivate_task(lean_task_object * t) {
        /* Fast path for finished tasks (incl. Task.pure): m_value is set
           atomically and m_imp is cleared before m_value is stored in
           resolve_core, so no lock is needed. */
        if (object * v = t->m_value) {
            lean_assert(t->m_imp == nullptr);
            lean_dec(v);
            free_task(t);
            return;
        }
        unique_lock<mutex> lock(m_mutex);
        if (object * v = t->m_value) {
            lean_assert(t->m_imp.load(std::memory_order_relaxed) == nullptr);
            lock.unlock();
            lean_dec(v);
            free_task(t);
            return;
        } else {
            lean_assert(t->m_imp.load(std::memory_order_relaxed));
            deactivate_task_core(lock, t);
        }
    }

    void cancel(lean_task_object * t) {
        unique_lock<mutex> lock(m_mutex);
        lean_task_imp* imp = t->m_imp.load(std::memory_order_relaxed);
        if (imp)
            imp->m_canceled.store(true, std::memory_order_relaxed);
    }

    bool shutting_down() const {
        return m_shutting_down;
    }

    uint8_t get_task_state(lean_task_object * t) {
        unique_lock<mutex> lock(m_mutex);
        lean_task_imp* imp = t->m_imp.load(std::memory_order_relaxed);
        if (imp) {
            if (imp->m_closure) {
                return 0; // waiting (waiting/queued)
            } else {
                return 1; // running (running/promised)
            }
        } else {
            return 2; // finished
        }
    }
};

static task_manager * g_task_manager = nullptr;

static void request_wake_idle_workers() {
    if (g_task_manager) g_task_manager->wake_idle_workers();
}

extern "C" LEAN_EXPORT void lean_init_task_manager_using(unsigned num_workers) {
#if defined(LEAN_MULTI_THREAD)
    // A finalization that gave up on a continuation kept the task manager.
    if (num_workers > 0 && g_task_manager == nullptr) {
        g_task_manager = new task_manager(num_workers);
    }
#endif
    // Last, since the restarted loop runs callbacks, which resolve promises through the task manager.
    lean_uv_restart();
}

static unsigned get_lean_num_threads() {
#ifndef LEAN_EMSCRIPTEN
    if (char const * num_threads = std::getenv("LEAN_NUM_THREADS")) {
        return atoi(num_threads);
    }
#endif
    return hardware_concurrency();
}

/* getHardwareConcurrency (_ : Unit) : UInt32 */
extern "C" LEAN_EXPORT uint32 lean_internal_get_hardware_concurrency(obj_arg) {
    return hardware_concurrency();
}

bool task_manager_has_work(bool waiting) {
    return g_task_manager != nullptr && g_task_manager->has_work(waiting);
}

static std::atomic<bool> g_finishing{false};
void task_manager_set_finishing(bool finishing) { g_finishing.store(finishing, std::memory_order_relaxed); }

extern "C" LEAN_EXPORT void lean_init_task_manager() {
    lean_init_task_manager_using(get_lean_num_threads());
}

extern "C" LEAN_EXPORT void lean_finalize_task_manager() {
    // First, since libuv callbacks resolve promises through the task manager, which a continuation
    // that the stop gave up on still needs.
    if (!lean_uv_stop()) return;
    if (g_task_manager) {
        delete g_task_manager;
        g_task_manager = nullptr;
    }
    lean_uv_free_closed();
}

scoped_task_manager::scoped_task_manager(unsigned num_workers) {
    lean_init_task_manager_using(num_workers);
}

scoped_task_manager::~scoped_task_manager() {
    lean_finalize_task_manager();
}

void deactivate_task(lean_task_object * t) {
    if (g_task_manager) {
        g_task_manager->deactivate_task(t);
    } else {
        lean_assert(t->m_value != nullptr);
        lean_dec(t->m_value);
        free_task(t);
    }
}

static inline void lean_set_task_header(lean_object * o) {
    lean_internal_set_rc(o, -1);
    o->m_tag      = LeanTask;
    o->m_other    = 0;
    o->m_cs_sz    = 0;
}

static lean_task_object * alloc_task(obj_arg c, unsigned prio, bool keep_alive) {
    lean_mark_mt(c);
    lean_task_object * o = (lean_task_object*)lean_alloc_small_object(sizeof(lean_task_object));
    lean_set_task_header((lean_object*)o);
    o->m_value = nullptr;
    o->m_imp   = alloc_task_imp(c, prio, keep_alive);
    if (keep_alive)
        lean_inc_ref((lean_object*)o);
    return o;
}

static lean_task_object * alloc_task(obj_arg v) {
    lean_task_object * o = (lean_task_object*)lean_alloc_small_object(sizeof(lean_task_object));
    lean_set_st_header((lean_object*)o, LeanTask, 0);
    o->m_value = v;
    o->m_imp   = nullptr;
    return o;
}


extern "C" LEAN_EXPORT obj_res lean_task_spawn_core(obj_arg c, unsigned prio, bool keep_alive) {
    if (!g_task_manager) {
        return lean_task_pure(apply_1(c, box(0)));
    } else {
        lean_task_object * new_task = alloc_task(c, prio, keep_alive);
        g_task_manager->enqueue(new_task);
        return (lean_object*)new_task;
    }
}

extern "C" LEAN_EXPORT obj_res lean_task_pure(obj_arg a) {
    return (lean_object*)alloc_task(a);
}

static obj_res task_map_fn(obj_arg f, obj_arg t, obj_arg w) {
    b_obj_res v = lean_to_task(t)->m_value;
    lean_assert(v != nullptr);
    lean_inc(v);
    lean_dec_ref(t);
    return lean_apply_1(f, v);
}

extern "C" LEAN_EXPORT obj_res lean_task_map_core(obj_arg f, obj_arg t, unsigned prio,
      bool sync, bool keep_alive) {
    if (!g_task_manager || (sync && lean_to_task(t)->m_value)) {
        return lean_task_pure(apply_1(f, lean_task_get_own(t)));
    } else {
        lean_task_object * new_task = alloc_task(mk_closure_3_2(task_map_fn, f, t), sync ? LEAN_SYNC_PRIO : prio, keep_alive);
        g_task_manager->add_dep(lean_to_task(t), new_task);
        return (lean_object*)new_task;
    }
}

// We don't use `time_task` here as it's outside runtime/, and we wouldn't have access to `options`
// anyway
LEAN_EXPORT void (*g_lean_report_task_get_blocked_time)(std::chrono::nanoseconds) = nullptr;

extern "C" LEAN_EXPORT b_obj_res lean_task_get(b_obj_arg t) {
    if (object * v = lean_to_task(t)->m_value)
        return v;
    if (g_lean_report_task_get_blocked_time) {
        std::chrono::steady_clock::time_point start = std::chrono::steady_clock::now();
        g_task_manager->wait_for(lean_to_task(t));
        std::chrono::steady_clock::time_point end = std::chrono::steady_clock::now();
        g_lean_report_task_get_blocked_time(std::chrono::nanoseconds(end - start));
    } else {
        g_task_manager->wait_for(lean_to_task(t));
    }
    lean_assert(lean_to_task(t)->m_value != nullptr);
    object * r = lean_to_task(t)->m_value;
    return r;
}

static obj_res task_bind_fn2(obj_arg t, obj_arg) {
    lean_assert(lean_to_task(t)->m_value);
    b_obj_res v = lean_to_task(t)->m_value;
    lean_inc(v);
    lean_dec_ref(t);
    return v;
}

static obj_res task_bind_fn1(obj_arg x, obj_arg f, obj_arg) {
    b_obj_res v = lean_to_task(x)->m_value;
    lean_assert(v != nullptr);
    lean_inc(v);
    lean_dec_ref(x);
    obj_res new_task = lean_apply_1(f, v);
    lean_assert(lean_is_task(new_task));
    v = lean_to_task(new_task)->m_value;
    if (v) {
        lean_inc(v);
        lean_dec_ref(new_task);
        return v;
    } else {
        lean_task_imp* imp = g_current_task_object->m_imp.load(std::memory_order::relaxed);
        lean_assert(imp);
        lean_assert(imp->m_closure == nullptr);
        obj_res c = mk_closure_2_1(task_bind_fn2, new_task);
        mark_mt(c);
        imp->m_closure = c;
        return nullptr; /* notify queue that task did not finish yet. */
    }
}

extern "C" LEAN_EXPORT obj_res lean_task_bind_core(obj_arg x, obj_arg f, unsigned prio,
      bool sync, bool keep_alive) {
    if (!g_task_manager || (sync && lean_to_task(x)->m_value)) {
        return apply_1(f, lean_task_get_own(x));
    } else {
        lean_task_object * new_task = alloc_task(mk_closure_3_2(task_bind_fn1, x, f), sync ? LEAN_SYNC_PRIO : prio, keep_alive);
        g_task_manager->add_dep(lean_to_task(x), new_task);
        return (lean_object*)new_task;
    }
}

extern "C" LEAN_EXPORT bool lean_io_check_canceled_core() {
    if (lean_task_object * t = g_current_task_object) {
        lean_task_imp* imp = t->m_imp.load(std::memory_order_relaxed);
        lean_assert(imp); // task is being executed
        return imp->m_canceled.load(std::memory_order_relaxed) || g_finishing.load(std::memory_order_relaxed);
    }
    return false;
}

extern "C" LEAN_EXPORT void lean_io_cancel_core(b_obj_arg t) {
    if (lean_to_task(t)->m_value)
        return;
    g_task_manager->cancel(lean_to_task(t));
}

extern "C" LEAN_EXPORT uint8_t lean_io_get_task_state_core(b_obj_arg t) {
    lean_task_object * o = lean_to_task(t);
    if (!o->m_imp.load(std::memory_order::relaxed))
        return 2; // finished
    return g_task_manager->get_task_state(o);
}

extern "C" LEAN_EXPORT b_obj_res lean_io_wait_any_core(b_obj_arg task_list) {
    return g_task_manager->wait_any(task_list);
}

obj_res lean_promise_new() {
    if (!g_task_manager) {
        lean_internal_panic(
            "`IO.Promise.new` called before the task manager is running; this typically "
            "happens when called (directly or transitively, e.g. via `IO.CancelToken.new`) "
            "from an `initialize` block. Construct lazily on first use instead.");
    }

    bool keep_alive = false;
    unsigned prio = 0;
    object * closure = nullptr;
    lean_task_object * t = (lean_task_object*)lean_alloc_small_object(sizeof(lean_task_object));
    lean_set_task_header((lean_object*)t);
    t->m_value = nullptr;
    t->m_imp   = alloc_task_imp(closure, prio, keep_alive);

    lean_promise_object * o = (lean_promise_object *)lean_alloc_small_object(sizeof(lean_promise_object));
    lean_set_st_header((lean_object *)o, LeanPromise, 0);
    o->m_result = t; // the promise takes ownership of one task token

    return (lean_object *) o;
}

void lean_promise_resolve(obj_arg value, b_obj_arg promise) {
    g_task_manager->resolve(lean_to_promise(promise)->m_result, mk_option_some(value));
}

extern "C" LEAN_EXPORT obj_res lean_io_promise_new() {
    lean_object * o = lean_promise_new();
    return o;
}

extern "C" LEAN_EXPORT obj_res lean_io_promise_resolve(obj_arg value, b_obj_arg promise) {
    lean_promise_resolve(value, promise);
    return box(0);
}

extern "C" LEAN_EXPORT obj_res lean_io_promise_result_opt(b_obj_arg promise) {
    lean_object * t = (lean_object *)lean_to_promise(promise)->m_result;
    lean_inc_ref(t);
    return t;
}

void deactivate_promise(lean_promise_object * promise) {
    g_task_manager->resolve(promise->m_result, mk_option_none());
    lean_dec_ref((lean_object *)promise->m_result);
    lean_free_small_object((lean_object *)promise);
}

// =======================================
// Natural numbers and integers

/* Big numbers are implemented in Lean (`Init.Data.Nat.BigRuntime`), which exports most primitives
   under their own names, borrowing the arguments that `lean.h` declares as borrowed. The primitives
   below wrap its `lean_bignum_*` exports where they convert arguments or results, or take shortcuts
   in C. */

extern "C" LEAN_EXPORT obj_res lean_bignum_nat_of_decimal(obj_arg s);
extern "C" LEAN_EXPORT obj_res lean_bignum_int_of_decimal(obj_arg s);
extern "C" LEAN_EXPORT obj_res lean_bignum_big_int_to_int(uint32_t n);
extern "C" LEAN_EXPORT obj_res lean_bignum_big_int64_to_int(uint64_t n);
extern "C" LEAN_EXPORT uint8_t lean_bignum_nat_big_eq(b_obj_arg a1, b_obj_arg a2);
extern "C" LEAN_EXPORT uint8_t lean_bignum_nat_big_le(b_obj_arg a1, b_obj_arg a2);
extern "C" LEAN_EXPORT uint8_t lean_bignum_nat_big_lt(b_obj_arg a1, b_obj_arg a2);

extern "C" LEAN_EXPORT LEAN_NORETURN lean_object * lean_bignum_panic_out_of_memory(lean_object *) {
    lean_internal_panic_out_of_memory();
}

extern "C" LEAN_EXPORT LEAN_NORETURN lean_object * lean_bignum_panic_invalid_numeral(lean_object *) {
    lean_internal_panic("lean_cstr_to_nat/lean_cstr_to_int: not a decimal numeral");
}

/* `op` is `0` for `Nat.shiftLeft` and `1` for `Nat.pow`. */
extern "C" LEAN_EXPORT LEAN_NORETURN lean_object * lean_bignum_panic_exponent_too_big(uint8_t op) {
    lean_internal_panic(op == 0 ? "Nat.shiftl exponent is too big" : "Nat.pow exponent is too big");
}

extern "C" LEAN_EXPORT object * lean_cstr_to_nat(char const * n) {
    return lean_bignum_nat_of_decimal(lean_mk_string(n));
}

// A big `Nat` is larger than every scalar, so comparisons with one scalar side need no magnitudes.
extern "C" LEAN_EXPORT uint8_t lean_nat_big_eq(b_obj_arg a1, b_obj_arg a2) {
    if (lean_is_scalar(a1) || lean_is_scalar(a2)) return false;
    return lean_bignum_nat_big_eq(a1, a2);
}

extern "C" LEAN_EXPORT uint8_t lean_nat_big_le(b_obj_arg a1, b_obj_arg a2) {
    if (lean_is_scalar(a1)) return true;
    if (lean_is_scalar(a2)) return false;
    return lean_bignum_nat_big_le(a1, a2);
}

extern "C" LEAN_EXPORT uint8_t lean_nat_big_lt(b_obj_arg a1, b_obj_arg a2) {
    if (lean_is_scalar(a1)) return true;
    if (lean_is_scalar(a2)) return false;
    return lean_bignum_nat_big_lt(a1, a2);
}

/* Splits the magnitude into 64-bit words `w₀, …, wₖ` with `wₖ ≠ 0`, and returns `w₀` if `k = 0`,
   and `mix(… mix(mix(w₀, w₁), w₂) …, wₖ)` otherwise. */
extern "C" LEAN_EXPORT uint64_t lean_nat_big_hash(b_lean_obj_arg a) {
    uint8_t const * p = lean_sarray_cptr(a);
    size_t n = lean_sarray_size(a);
    while (n > 0 && p[n - 1] == 0) n--;
    // The digits are little-endian, as are all supported platforms.
    uint64_t h = 0;
    if (n < 8) {
        memcpy(&h, p, n);
        return h;
    }
    memcpy(&h, p, 8);
    size_t i = 8;
    for (; i + 8 <= n; i += 8) {
        uint64_t w;
        memcpy(&w, p + i, 8);
        h = lean_uint64_mix_hash(h, w);
    }
    if (i < n) {
        uint64_t w = 0;
        memcpy(&w, p + i, n - i);
        h = lean_uint64_mix_hash(h, w);
    }
    return h;
}

extern "C" LEAN_EXPORT object * lean_cstr_to_int(char const * n) {
    return lean_bignum_int_of_decimal(lean_mk_string(n));
}

extern "C" LEAN_EXPORT object * lean_big_int_to_int(int n) {
    return lean_bignum_big_int_to_int(static_cast<uint32_t>(n));
}

extern "C" LEAN_EXPORT object * lean_big_int64_to_int(int64_t n) {
    return lean_bignum_big_int64_to_int(static_cast<uint64_t>(n));
}

// =======================================
// IntX

// The Lean exports return the two's complement bits as unsigned integers.
extern "C" LEAN_EXPORT uint8 lean_bignum_int8_of_big_int(b_obj_arg a);
extern "C" LEAN_EXPORT uint16 lean_bignum_int16_of_big_int(b_obj_arg a);
extern "C" LEAN_EXPORT uint32 lean_bignum_int32_of_big_int(b_obj_arg a);
extern "C" LEAN_EXPORT uint64 lean_bignum_int64_of_big_int(b_obj_arg a);
extern "C" LEAN_EXPORT usize lean_bignum_isize_of_big_int(b_obj_arg a);

extern "C" LEAN_EXPORT int8 lean_int8_of_big_int(b_obj_arg a) {
    return static_cast<int8>(lean_bignum_int8_of_big_int(a));
}

extern "C" LEAN_EXPORT int16 lean_int16_of_big_int(b_obj_arg a) {
    return static_cast<int16>(lean_bignum_int16_of_big_int(a));
}

extern "C" LEAN_EXPORT int32 lean_int32_of_big_int(b_obj_arg a) {
    return static_cast<int32>(lean_bignum_int32_of_big_int(a));
}

extern "C" LEAN_EXPORT int64 lean_int64_of_big_int(b_obj_arg a) {
    return static_cast<int64>(lean_bignum_int64_of_big_int(a));
}

extern "C" LEAN_EXPORT isize lean_isize_of_big_int(b_obj_arg a) {
    return static_cast<isize>(lean_bignum_isize_of_big_int(a));
}

// =======================================
// Float

extern "C" LEAN_EXPORT lean_obj_res lean_float_to_string(double a) {
    if (isnan(a))
        // override NaN because we don't want NaNs to be distinguishable
        // because the sign bit / payload bits can be architecture-dependent
        return mk_ascii_string_unchecked("NaN");
    else
        return mk_ascii_string_unchecked(std::to_string(a));
}

extern "C" LEAN_EXPORT double lean_float_scaleb(double a, b_lean_obj_arg b) {
   if (lean_is_scalar(b)) {
     return scalbn(a, lean_scalar_to_int(b));
   } else if (a == 0 || !lean_int_big_nonneg(b)) {
     return 0;
   } else {
     return a * (1.0 / 0.0);
   }
}

extern "C" LEAN_EXPORT uint8_t lean_float_isnan(double a) { return (bool) isnan(a); }
extern "C" LEAN_EXPORT uint8_t lean_float_isfinite(double a) { return (bool) isfinite(a); }
extern "C" LEAN_EXPORT uint8_t lean_float_isinf(double a) { return (bool) isinf(a); }
extern "C" LEAN_EXPORT obj_res lean_float_frexp(double a) {
    object* r = lean_alloc_ctor(0, 2, 0);
    int exp;
    lean_ctor_set(r, 0, lean_box_float(frexp(a, &exp)));
    lean_ctor_set(r, 1, isfinite(a) ? lean_int_to_int(exp) : lean_box(0));
    return r;
}

// We use a specific bit pattern instead of `std::numeric_limits<double>::quiet_NaN()` because
// the returned bit pattern needs to match exactly with what we return in the logical model and
// the exact value of `quiet_NaN` is implementation-defined.
constexpr uint64_t quietNaN64 = 0x7ff8000000000000;

extern "C" LEAN_EXPORT uint64_t lean_float_to_bits(double d)
{
    if (isnan(d)) return quietNaN64;
    return std::bit_cast<uint64_t>(d);
}

// =======================================
// Float32

extern "C" LEAN_EXPORT lean_obj_res lean_float32_to_string(float a) {
    if (isnan(a))
        // override NaN because we don't want NaNs to be distinguishable
        // because the sign bit / payload bits can be architecture-dependent
        return mk_ascii_string_unchecked("NaN");
    else
        return mk_ascii_string_unchecked(std::to_string(a));
}

extern "C" LEAN_EXPORT float lean_float32_scaleb(float a, b_lean_obj_arg b) {
   if (lean_is_scalar(b)) {
     return scalbn(a, lean_scalar_to_int(b));
   } else if (a == 0 || !lean_int_big_nonneg(b)) {
     return 0;
   } else {
     return a * (1.0 / 0.0);
   }
}

extern "C" LEAN_EXPORT uint8_t lean_float32_isnan(float a) { return (bool) isnan(a); }
extern "C" LEAN_EXPORT uint8_t lean_float32_isfinite(float a) { return (bool) isfinite(a); }
extern "C" LEAN_EXPORT uint8_t lean_float32_isinf(float a) { return (bool) isinf(a); }
extern "C" LEAN_EXPORT obj_res lean_float32_frexp(float a) {
    object* r = lean_alloc_ctor(0, 2, 0);
    int exp;
    lean_ctor_set(r, 0, lean_box_float32(frexp(a, &exp)));
    lean_ctor_set(r, 1, isfinite(a) ? lean_int_to_int(exp) : lean_box(0));
    return r;
}

// We use a specific bit pattern instead of `std::numeric_limits<float>::quiet_NaN()` because
// the returned bit pattern needs to match exactly with what we return in the logical model and
// the exact value of `quiet_NaN` is implementation-defined.
constexpr uint32_t quietNaN32 = 0x7fc00000;

extern "C" LEAN_EXPORT uint32_t lean_float32_to_bits(float d)
{
    if (isnan(d)) return quietNaN32;
    return std::bit_cast<uint32_t>(d);
}

static bool should_abort_on_nonlinearity() {
#ifdef LEAN_EMSCRIPTEN
    return false;
#else
    return std::getenv("LEAN_ABORT_ON_NONLINEAR");
#endif
}

// =======================================
// Strings

static inline char * w_string_cstr(object * o) { lean_assert(lean_is_string(o)); return lean_to_string(o)->m_data; }

static object * string_ensure_capacity(object * o, size_t extra) {
    lean_assert(is_exclusive(o));
    size_t sz  = string_size(o);
    size_t cap = string_capacity(o);
    if (sz + extra > cap) {
        object * new_o = alloc_string(sz, cap + sz + extra, string_len(o));
        lean_assert(string_capacity(new_o) >= sz + extra);
        if (lean_string_is_marked_linear(o)) lean_string_mark_linear_core(new_o);
        memcpy(w_string_cstr(new_o), string_cstr(o), sz);
        lean_dealloc(o, lean_string_byte_size(o));
        return new_o;
    } else {
        return o;
    }
}

extern "C" LEAN_EXPORT object * lean_mk_string_unchecked(char const * s, size_t sz, size_t len) {
    size_t rsz = sz + 1;
    object * r = lean_alloc_string(rsz, rsz, len);
    memcpy(w_string_cstr(r), s, sz);
    w_string_cstr(r)[sz] = 0;
    return r;
}

object * lean_mk_string_lossy_recover(char const * s, size_t sz, size_t pos, size_t i) {
    std::string str(s, pos);
    size_t start = pos;
    while (pos < sz) {
        if (!validate_utf8_one((const uint8_t *)s, sz, pos)) {
            str.append(s + start, pos - start);
            str.append("\ufffd"); // U+FFFD REPLACEMENT CHARACTER
            do pos++; while (pos < sz && (s[pos] & 0xc0) == 0x80);
            start = pos;
        }
        i++;
    }
    str.append(s + start, pos - start);
    return lean_mk_string_unchecked(str.data(), str.size(), i);
}

extern "C" LEAN_EXPORT object * lean_mk_string_from_bytes(char const * s, size_t sz) {
    size_t pos = 0, i = 0;
    if (validate_utf8((const uint8_t *)s, sz, pos, i)) {
        return lean_mk_string_unchecked(s, pos, i);
    } else {
        return lean_mk_string_lossy_recover(s, sz, pos, i);
    }
}

extern "C" LEAN_EXPORT object * lean_mk_string_from_bytes_unchecked(char const * s, size_t sz) {
    return lean_mk_string_unchecked(s, sz, utf8_strlen(s, sz));
}

extern "C" LEAN_EXPORT object * lean_mk_string(char const * s) {
    return lean_mk_string_from_bytes(s, strlen(s));
}

extern "C" LEAN_EXPORT object * lean_mk_ascii_string_unchecked(char const * s) {
    size_t len = strlen(s);
    return lean_mk_string_unchecked(s, len, len);
}

extern "C" LEAN_EXPORT obj_res lean_string_from_utf8_unchecked(obj_arg a) {
    obj_res ret = lean_mk_string_from_bytes_unchecked(reinterpret_cast<char *>(lean_sarray_cptr(a)), lean_sarray_size(a));
    lean_dec(a);
    return ret;
}

extern "C" LEAN_EXPORT uint8 lean_string_validate_utf8(b_obj_arg a) {
    size_t pos = 0, i = 0;
    return validate_utf8(lean_sarray_cptr(a), lean_sarray_size(a), pos, i);
}

extern "C" LEAN_EXPORT obj_res lean_string_to_utf8(obj_arg s) {
    size_t sz = lean_string_size(s) - 1;
    obj_res r = lean_alloc_sarray(1, sz, sz);
    memcpy(lean_sarray_cptr(r), lean_string_cstr(s), sz);
    lean_dec(s);
    return r;
}

object * mk_string(std::string const & s) {
    return lean_mk_string_from_bytes(s.data(), s.size());
}

object * mk_ascii_string_unchecked(std::string const & s) {
    return lean_mk_string_unchecked(s.data(), s.size(), s.size());
}

std::string string_to_std(b_obj_arg o) {
    lean_assert(string_size(o) > 0);
    return std::string(w_string_cstr(o), lean_string_size(o) - 1);
}

static size_t mk_capacity(size_t sz) {
    return sz*2;
}

static void check_string_linearity(b_obj_arg s) {
    if (lean_string_is_marked_linear(s) && should_abort_on_nonlinearity()) {
        lean_panic_print_backtrace(true);
        lean_internal_panic("string marked by `String.markLinear` was used non-linearly");
    }
}

extern "C" LEAN_EXPORT obj_res lean_copy_string(obj_arg s, size_t cap) {
    size_t sz  = lean_string_size(s);
    lean_assert(cap >= sz);
    object * r = lean_alloc_string(sz, cap, lean_string_len(s));
    if (lean_string_is_marked_linear(s)) lean_string_mark_linear_core(r);
    memcpy(w_string_cstr(r), lean_string_cstr(s), sz);
    lean_dec_ref(s);
    return r;
}

__attribute__((noinline))
extern "C" LEAN_EXPORT obj_res lean_copy_string_nonlinear(obj_arg s, size_t cap) {
    check_string_linearity(s);
    return lean_copy_string(s, cap);
}

extern "C" LEAN_EXPORT object * lean_string_push_cold(object * s, unsigned c) {
    size_t sz  = lean_string_size(s);
    object * r;
    if (!lean_is_exclusive(s)) {
        r = lean_copy_string_nonlinear(s, mk_capacity(sz+5));
    } else {
        r = string_ensure_capacity(s, 5);
    }
    return lean_string_push(r, c);
}

extern "C" LEAN_EXPORT object * lean_string_append(object * s1, object * s2) {
    size_t sz1      = lean_string_size(s1);
    size_t sz2      = lean_string_size(s2);
    size_t len1     = lean_string_len(s1);
    size_t len2     = lean_string_len(s2);
    size_t new_len  = len1 + len2;
    size_t new_sz   = sz1 + sz2 - 1;
    object * r;
    if (!lean_is_exclusive(s1)) {
        r = lean_copy_string_nonlinear(s1, mk_capacity(new_sz));
    } else {
        lean_assert(s1 != s2);
        r = string_ensure_capacity(s1, sz2-1);
    }
    memcpy(w_string_cstr(r) + sz1 - 1, lean_string_cstr(s2), sz2 - 1);
    lean_to_string(r)->m_size   = new_sz;
    lean_to_string(r)->m_length = new_len;
    w_string_cstr(r)[new_sz - 1] = 0;
    return r;
}

// Compare `[0, sz)` using two overlapping end loads; requires `sizeof(T) <= sz <= 2 * sizeof(T)`.
template <typename T>
static inline bool mem_eq_ends(char const * p1, char const * p2, size_t sz) {
    lean_assert(sizeof(T) <= sz && sz <= 2 * sizeof(T));
    T a1, a2, b1, b2;
    memcpy(&a1, p1, sizeof(T));
    memcpy(&a2, p2, sizeof(T));
    memcpy(&b1, p1 + sz - sizeof(T), sizeof(T));
    memcpy(&b2, p2 + sz - sizeof(T), sizeof(T));
    return ((a1 ^ a2) | (b1 ^ b2)) == 0;
}

// Use fixed-size comparisons to avoid a call to `memcmp` for short strings.
static inline bool string_bytes_eq_short(char const * p1, char const * p2, size_t sz) {
    lean_assert(sz <= 16);
    if (sz >= 8) return mem_eq_ends<uint64_t>(p1, p2, sz);
    if (sz >= 4) return mem_eq_ends<uint32_t>(p1, p2, sz);
    if (sz >= 2) return mem_eq_ends<uint16_t>(p1, p2, sz);
    return sz == 0 || p1[0] == p2[0];
}

static inline bool string_bytes_eq_medium(char const * p1, char const * p2, size_t sz) {
    lean_assert(16 < sz && sz <= 32);
    // The two blocks may overlap. Compare both so the compiler can combine the results.
    bool first = std::memcmp(p1, p2, 16) == 0;
    bool last = std::memcmp(p1 + (sz - 16), p2 + (sz - 16), 16) == 0;
    return first && last;
}

extern "C" LEAN_EXPORT bool lean_string_eq_cold(b_lean_obj_arg s1, b_lean_obj_arg s2) {
    size_t sz = lean_string_size(s1);
    char const * p1 = lean_string_cstr(s1);
    char const * p2 = lean_string_cstr(s2);
    if (LEAN_LIKELY(sz <= 16))
        return string_bytes_eq_short(p1, p2, sz);
    return std::memcmp(p1, p2, sz) == 0;
}

extern "C" LEAN_EXPORT bool lean_sarray_eq_cold(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    size_t len = lean_sarray_elem_size(a1) * lean_sarray_size(a1);
    return std::memcmp(lean_sarray_cptr(a1), lean_sarray_cptr(a2), len) == 0;
}

extern "C" LEAN_EXPORT bool lean_string_lt(object * s1, object * s2) {
    size_t sz1 = lean_string_size(s1) - 1; // ignore null char in the end
    size_t sz2 = lean_string_size(s2) - 1; // ignore null char in the end
    int r      = std::memcmp(lean_string_cstr(s1), lean_string_cstr(s2), std::min(sz1, sz2));
    return r < 0 || (r == 0 && sz1 < sz2);
}

extern "C" LEAN_EXPORT bool lean_byte_array_lt(object * a1, object * a2) {
    size_t sz1 = lean_sarray_size(a1);
    size_t sz2 = lean_sarray_size(a2);
    int r = std::memcmp(lean_sarray_cptr(a1), lean_sarray_cptr(a2), std::min(sz1, sz2));
    return r < 0 || (r == 0 && sz1 < sz2);
}

// Constructor indices of `Ordering`: lt = 0, eq = 1, gt = 2.
extern "C" LEAN_EXPORT uint8_t lean_string_compare(b_obj_arg s1, b_obj_arg s2) {
    size_t sz1 = lean_string_size(s1) - 1; // ignore null char in the end
    size_t sz2 = lean_string_size(s2) - 1; // ignore null char in the end
    int r      = std::memcmp(lean_string_cstr(s1), lean_string_cstr(s2), std::min(sz1, sz2));
    if (r < 0) return 0;
    if (r > 0) return 2;
    if (sz1 < sz2) return 0;
    if (sz1 > sz2) return 2;
    return 1;
}

extern "C" LEAN_EXPORT uint8_t lean_byte_array_compare(b_obj_arg a1, b_obj_arg a2) {
    size_t sz1 = lean_sarray_size(a1);
    size_t sz2 = lean_sarray_size(a2);
    int r = std::memcmp(lean_sarray_cptr(a1), lean_sarray_cptr(a2), std::min(sz1, sz2));
    if (r < 0) return 0;
    if (r > 0) return 2;
    if (sz1 < sz2) return 0;
    if (sz1 > sz2) return 2;
    return 1;
}

extern "C" LEAN_EXPORT obj_res lean_string_mk(obj_arg cs) {
    std::string s;
    b_obj_arg o = cs;
    size_t len = 0;
    while (!lean_is_scalar(o)) {
        push_unicode_scalar(s, lean_unbox_uint32(lean_ctor_get(o, 0)));
        o = lean_ctor_get(o, 1);
        len++;
    }
    lean_dec(cs);
    return lean_mk_string_unchecked(s.data(), s.size(), len);
}

static bool lean_string_utf8_get_core(char const * str, usize size, usize i, uint32 & result) {
    unsigned c = static_cast<unsigned char>(str[i]);
    /* zero continuation (0 to 0x7F) */
    if ((c & 0x80) == 0) {
        result = c;
        return true;
    }

    /* one continuation (0x80 to 0x7FF) */
    if ((c & 0xe0) == 0xc0 && i + 1 < size) {
        unsigned c1 = static_cast<unsigned char>(str[i+1]);
        result = ((c & 0x1f) << 6) | (c1 & 0x3f);
        if (result >= 0x80) {
            return true;
        }
    }

    /* two continuations (0x800 to 0xD7FF and 0xE000 to 0xFFFF) */
    if ((c & 0xf0) == 0xe0 && i + 2 < size) {
        unsigned c1 = static_cast<unsigned char>(str[i+1]);
        unsigned c2 = static_cast<unsigned char>(str[i+2]);
        result = ((c & 0x0f) << 12) | ((c1 & 0x3f) << 6) | (c2 & 0x3f);
        if (result >= 0x800 && (result < 0xD800 || result > 0xDFFF)) {
            return true;
        }
    }

    /* three continuations (0x10000 to 0x10FFFF) */
    if ((c & 0xf8) == 0xf0 && i + 3 < size) {
        unsigned c1 = static_cast<unsigned char>(str[i+1]);
        unsigned c2 = static_cast<unsigned char>(str[i+2]);
        unsigned c3 = static_cast<unsigned char>(str[i+3]);
        result = ((c & 0x07) << 18) | ((c1 & 0x3f) << 12) | ((c2 & 0x3f) << 6) | (c3 & 0x3f);
        if (result >= 0x10000 && result <= 0x10FFFF) {
            return true;
        }
    }

    /* invalid UTF-8 encoded string */
    return false;
}

extern "C" LEAN_EXPORT uint32 lean_string_utf8_get(b_obj_arg s, b_obj_arg i0) {
    if (!lean_is_scalar(i0)) {
        /* If `i0` is not a scalar, then it must be > LEAN_MAX_SMALL_NAT,
           and should not be a valid index.

           Recall that LEAN_MAX_SMALL_NAT is 2^31-1 in 32-bit machines and
           2^63 - 1 in 64-bit ones.

           `i0` would only be a valid index if `s` had more than `LEAN_MAX_SMALL_NAT`
           bytes which is unlikely.

           For example, Linux for 64-bit machines can address at most 256 Tb which
           is less than 2^63 - 1.
        */
        return lean_char_default_value();
    }
    usize i = lean_unbox(i0);
    char const * str = lean_string_cstr(s);
    usize size = lean_string_size(s) - 1;
    if (i >= lean_string_size(s) - 1)
        return lean_char_default_value();
    uint32 result;
    if (lean_string_utf8_get_core(str, size, i, result))
        return result;
    else
        return lean_char_default_value();
}

extern "C" LEAN_EXPORT uint32_t lean_string_utf8_get_fast_cold(char const * str, size_t i, size_t size, unsigned char c) {
    /* one continuation (0x80 to 0x7FF) */
    if ((c & 0xe0) == 0xc0 && i + 1 < size) {
        unsigned c1 = static_cast<unsigned char>(str[i+1]);
        uint32_t result = ((c & 0x1f) << 6) | (c1 & 0x3f);
        if (result >= 0x80) {
            return result;
        }
    }

    /* two continuations (0x800 to 0xD7FF and 0xE000 to 0xFFFF) */
    if ((c & 0xf0) == 0xe0 && i + 2 < size) {
        unsigned c1 = static_cast<unsigned char>(str[i+1]);
        unsigned c2 = static_cast<unsigned char>(str[i+2]);
        uint32_t result = ((c & 0x0f) << 12) | ((c1 & 0x3f) << 6) | (c2 & 0x3f);
        if (result >= 0x800 && (result < 0xD800 || result > 0xDFFF)) {
            return result;
        }
    }

    /* three continuations (0x10000 to 0x10FFFF) */
    if ((c & 0xf8) == 0xf0 && i + 3 < size) {
        unsigned c1 = static_cast<unsigned char>(str[i+1]);
        unsigned c2 = static_cast<unsigned char>(str[i+2]);
        unsigned c3 = static_cast<unsigned char>(str[i+3]);
        uint32_t result = ((c & 0x07) << 18) | ((c1 & 0x3f) << 12) | ((c2 & 0x3f) << 6) | (c3 & 0x3f);
        if (result >= 0x10000 && result <= 0x10FFFF) {
            return result;
        }
    }
  /* invalid UTF-8 encoded string */
  return lean_char_default_value();
}

extern "C" LEAN_EXPORT obj_res lean_string_utf8_get_opt(b_obj_arg s, b_obj_arg i0) {
    if (!lean_is_scalar(i0)) {
        return lean_box(0);
    }
    usize i = lean_unbox(i0);
    char const * str = lean_string_cstr(s);
    usize size = lean_string_size(s) - 1;
    if (i >= lean_string_size(s) - 1)
        return lean_box(0);
    uint32 result;
    if (lean_string_utf8_get_core(str, size, i, result)) {
        obj_res new_r = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(new_r, 0, lean_box_uint32(result));
        return new_r;
    } else {
        return lean_box(0);
    }
}

static uint32 lean_string_utf8_get_panic() {
    lean_panic_fn(lean_box(0), lean_mk_ascii_string_unchecked("Error: invalid `String.Pos` at `String.get!`"));
    return lean_char_default_value();
}

extern "C" LEAN_EXPORT uint32 lean_string_utf8_get_bang(b_obj_arg s, b_obj_arg i0) {
    if (!lean_is_scalar(i0)) {
        return lean_string_utf8_get_panic();
    }
    usize i = lean_unbox(i0);
    char const * str = lean_string_cstr(s);
    usize size = lean_string_size(s) - 1;
    if (i >= lean_string_size(s) - 1)
        return lean_string_utf8_get_panic();
    uint32 result;
    if (lean_string_utf8_get_core(str, size, i, result))
        return result;
    else
        return lean_string_utf8_get_panic();
}


/* The reference implementation is:
   ```
   def next (s : @& String) (p : @& Pos) : Pos :=
     let c := get s p
     p + c
   ```
*/
extern "C" LEAN_EXPORT obj_res lean_string_utf8_next(b_obj_arg s, b_obj_arg i0) {
    if (!lean_is_scalar(i0)) {
        /* See comment at string_utf8_get */
        return lean_nat_add(i0, lean_box(1));
    }
    usize i = lean_unbox(i0);
    char const * str = lean_string_cstr(s);
    usize size       = lean_string_size(s) - 1;
    /* `c.utf8ByteSize` is 1 when `i` is not a valid position in the reference implementation. */
    if (i >= size) return lean_usize_to_nat(i+1);
    unsigned c = static_cast<unsigned char>(str[i]);
    if ((c & 0x80) == 0)    return lean_box(i+1);
    if ((c & 0xe0) == 0xc0) return lean_box(i+2);
    if ((c & 0xf0) == 0xe0) return lean_box(i+3);
    if ((c & 0xf8) == 0xf0) return lean_box(i+4);
    /* invalid UTF-8 encoded string */
    return lean_box(i+1);
}

extern "C" LEAN_EXPORT obj_res lean_string_utf8_next_fast_cold(size_t i, unsigned char c) {
    if ((c & 0xe0) == 0xc0) return lean_box(i+2);
    if ((c & 0xf0) == 0xe0) return lean_box(i+3);
    if ((c & 0xf8) == 0xf0) return lean_box(i+4);
    /* invalid UTF-8 encoded string */
    return lean_box(i+1);
}

static inline bool is_utf8_first_byte(unsigned char c) {
    return (c & 0x80) == 0 || (c & 0xe0) == 0xc0 || (c & 0xf0) == 0xe0 || (c & 0xf8) == 0xf0;
}

extern "C" LEAN_EXPORT uint8 lean_string_is_valid_pos(b_obj_arg s, b_obj_arg i0) {
    if (!lean_is_scalar(i0)) {
        /* See comment at string_utf8_get */
        return false;
    }
    usize i = lean_unbox(i0);
    usize sz = lean_string_size(s) - 1;
    if (i > sz) return false;
    if (i == sz) return true;
    char const * str = lean_string_cstr(s);
    return is_utf8_first_byte(str[i]);
}

extern "C" LEAN_EXPORT obj_res lean_string_utf8_extract_fast(b_obj_arg s, b_obj_arg b0, b_obj_arg e0) {
    usize b = lean_unbox(b0);
    usize e = lean_unbox(e0);
    lean_assert(b <= lean_string_size(s) - 1);
    lean_assert(e <= lean_string_size(s) - 1);
    if (b >= e) return lean_mk_string_unchecked("", 0, 0);
    char const * str = lean_string_cstr(s);
    return lean_mk_string_from_bytes_unchecked(str + b, e - b);
}

extern "C" LEAN_EXPORT obj_res lean_string_utf8_extract(b_obj_arg s, b_obj_arg b0, b_obj_arg e0) {
    /* Replace non-scalar values with SIZE_MAX:
    Non-scalar values are out of bounds here (see comment at string_utf8_get),
    including SIZE_MAX, and values that are out of bounds all behave the same here */
    usize b = lean_is_scalar(b0) ? lean_unbox(b0) : SIZE_MAX;
    usize e = lean_is_scalar(e0) ? lean_unbox(e0) : SIZE_MAX;
    char const * str = lean_string_cstr(s);
    usize sz = lean_string_size(s) - 1;
    if (b >= e || b >= sz) return lean_mk_string_unchecked("", 0, 0);
    /* In the reference implementation if `b` is not pointing to a valid UTF8
       character start position, the result is the empty string. */
    if (!is_utf8_first_byte(str[b])) return lean_mk_string_unchecked("", 0, 0);
    if (e > sz) e = sz;
    lean_assert(b < e);
    lean_assert(e > 0);
    /* In the reference implementation if `e` is not pointing to a valid UTF8
       character start position, it is assumed to be at the end. */
    if (e < sz && !is_utf8_first_byte(str[e])) e = sz;
    usize new_sz = e - b;
    lean_assert(new_sz > 0);
    return lean_mk_string_from_bytes_unchecked(lean_string_cstr(s) + b, new_sz);
}

extern "C" LEAN_EXPORT obj_res lean_string_utf8_prev(b_obj_arg s, b_obj_arg i0) {
    if (!lean_is_scalar(i0)) {
        /* See comment at string_utf8_get */
        return lean_nat_sub(i0, lean_box(1));
    }
    usize i  = lean_unbox(i0);
    usize sz = lean_string_size(s) - 1;
    if (i == 0) return lean_box(0);
    else if (i > sz) return lean_box(i - 1);
    i--;
    char const * str = lean_string_cstr(s);
    while (!is_utf8_first_byte(str[i])) {
        lean_assert(i > 0);
        i--;
    }
    return lean_box(i);
}

static unsigned get_utf8_char_size_at(std::string const & s, usize i) {
    if (auto sz = get_utf8_first_byte_opt(s[i])) {
        return *sz;
    } else {
        return 1;
    }
}

extern "C" LEAN_EXPORT obj_res lean_string_utf8_set(obj_arg s, b_obj_arg i0, uint32 c) {
    if (!lean_is_scalar(i0)) {
        /* See comment at string_utf8_get */
        return s;
    }
    usize i  = lean_unbox(i0);
    usize sz = lean_string_size(s) - 1;
    if (i >= sz) return s;
    char * str = w_string_cstr(s);
    if (static_cast<unsigned char>(str[i]) < 128 && c < 128) {
        object * r = lean_string_ensure_exclusive(s);
        w_string_cstr(r)[i] = c;
        return r;
    }
    if (!is_utf8_first_byte(str[i])) return s;
    /* TODO(Leo): improve performance of other special cases.
       Example: is_exclusive(s) and new and old characters have the same size; etc. */
    if (!lean_is_exclusive(s)) check_string_linearity(s);
    std::string tmp;
    push_unicode_scalar(tmp, c);
    std::string new_s = string_to_std(s);
    usize len = lean_string_len(s);
    bool marked = lean_string_is_marked_linear(s);
    dec(s);
    new_s.replace(i, get_utf8_char_size_at(new_s, i), tmp);
    object * r = lean_mk_string_unchecked(new_s.data(), new_s.size(), len);
    if (marked) lean_string_mark_linear_core(r);
    return r;
}

extern "C" LEAN_EXPORT uint64 lean_string_hash(b_obj_arg s) {
    usize sz = lean_string_size(s) - 1;
    char const * str = lean_string_cstr(s);
    return hash_str(sz, (unsigned char const *) str, 11);
}

extern "C" LEAN_EXPORT obj_res lean_string_of_usize(size_t n) {
    return mk_ascii_string_unchecked(std::to_string(n));
}

static int string_memcmp_core(b_obj_arg s1, b_obj_arg s2, b_obj_arg lstart, b_obj_arg rstart, b_obj_arg len) {
    // Thanks to the proof arguments we know that lstart, rstart and len are all scalars.
    lean_assert(lean_is_scalar(lstart));
    lean_assert(lean_is_scalar(rstart));
    lean_assert(lean_is_scalar(len));

    char const * lbase = lean_string_cstr(s1) + lean_unbox(lstart);
    char const * rbase = lean_string_cstr(s2) + lean_unbox(rstart);
    return std::memcmp(lbase, rbase, lean_unbox(len));
}

extern "C" LEAN_EXPORT uint8_t lean_string_memcmp(b_obj_arg s1, b_obj_arg s2, b_obj_arg lstart, b_obj_arg rstart, b_obj_arg len) {
    return string_memcmp_core(s1, s2, lstart, rstart, len) == 0;
}

extern "C" LEAN_EXPORT uint8_t lean_string_memcmp_lt(b_obj_arg s1, b_obj_arg s2, b_obj_arg lstart, b_obj_arg rstart, b_obj_arg len) {
    return string_memcmp_core(s1, s2, lstart, rstart, len) < 0;
}

// Constructor indices of `Ordering`: lt = 0, eq = 1, gt = 2.
extern "C" LEAN_EXPORT uint8_t lean_string_memcmp_compare(b_obj_arg s1, b_obj_arg s2, b_obj_arg lstart, b_obj_arg rstart, b_obj_arg len) {
    int r = string_memcmp_core(s1, s2, lstart, rstart, len);
    if (r < 0) return 0;
    if (r > 0) return 2;
    return 1;
}

size_t lean_slice_size(b_obj_arg slice) {
   b_obj_res start = lean_ctor_get(slice, 1);
   lean_assert(lean_is_scalar(start));
   b_obj_res end = lean_ctor_get(slice, 2);
   lean_assert(lean_is_scalar(end));
   return lean_unbox(end) - lean_unbox(start);
}

char const * lean_slice_base(b_obj_arg slice) {
   b_obj_res string = lean_ctor_get(slice, 0);
   b_obj_res offset = lean_ctor_get(slice, 1);
   lean_assert(lean_is_scalar(offset));
   return lean_string_cstr(string) + lean_unbox(offset);
}

extern "C" LEAN_EXPORT uint64_t lean_slice_hash(b_obj_arg s) {
    size_t sz = lean_slice_size(s);
    char const * str = lean_slice_base(s);
    return hash_str(sz, (unsigned char const *) str, 11);
}

// =======================================
// ByteArray & FloatArray

/* The value of a big `Nat` (see `Init.Data.Nat.BigRuntime`), which must fit in a `size_t`. */
static size_t big_nat_to_size_t(b_obj_arg n) {
    size_t nbytes = lean_sarray_size(n);
    if (nbytes > sizeof(size_t)) lean_internal_panic_out_of_memory();
    // The digits are little-endian, as are all supported platforms.
    size_t v = 0;
    memcpy(&v, lean_sarray_cptr(n), nbytes);
    return v;
}

extern "C" LEAN_EXPORT uint8_t lean_byte_array_get_panic() {
    lean_panic("Error: index out of bounds");
    return 0;
}

extern "C" LEAN_EXPORT lean_obj_res lean_byte_array_set_panic(lean_obj_arg a) {
    return lean_panic_fn(a, lean_mk_ascii_string_unchecked("Error: index out of bounds"));
}

extern "C" LEAN_EXPORT double lean_float_array_get_panic() {
    lean_panic("Error: index out of bounds");
    return 0.0;
}

extern "C" LEAN_EXPORT lean_obj_res lean_float_array_set_panic(lean_obj_arg a) {
    return lean_panic_fn(a, lean_mk_ascii_string_unchecked("Error: index out of bounds"));
}

extern "C" LEAN_EXPORT obj_res lean_copy_sarray(obj_arg a, size_t cap) {
    unsigned esz   = lean_sarray_elem_size(a);
    size_t sz      = lean_sarray_size(a);
    lean_assert(cap >= sz);
    object * r     = lean_alloc_sarray(esz, sz, cap);
    if (lean_sarray_is_marked_linear(a)) lean_sarray_mark_linear_core(r);
    uint8 * it     = lean_sarray_cptr(a);
    uint8 * dest   = lean_sarray_cptr(r);
    memcpy(dest, it, esz*sz);
    lean_dec(a);
    return r;
}

__attribute__((noinline))
extern "C" LEAN_EXPORT obj_res lean_copy_sarray_nonlinear(obj_arg a, size_t cap) {
    if (lean_sarray_is_marked_linear(a) && should_abort_on_nonlinearity()) {
        lean_panic_print_backtrace(true);
        lean_internal_panic("scalar array marked by `markLinear` was used non-linearly");
    }
    return lean_copy_sarray(a, cap);
}

/* Ensure that `a` has capacity at least `min_cap`, copying `a` otherwise.
   If `exact` is false, double the capacity on copying. */
extern "C" LEAN_EXPORT obj_res lean_sarray_ensure_capacity(obj_arg a, size_t min_cap, bool exact) {
    size_t cap = lean_sarray_capacity(a);
    if (min_cap <= cap) {
        return a;
    } else if (lean_is_exclusive(a)) {
        return lean_copy_sarray(a, exact ? min_cap : min_cap * 2);
    } else {
        return lean_copy_sarray_nonlinear(a, exact ? min_cap : min_cap * 2);
    }
}

extern "C" LEAN_EXPORT obj_res lean_byte_array_mk(obj_arg a) {
    usize sz      = lean_array_size(a);
    obj_res r     = lean_alloc_sarray(1, sz, sz);
    object ** it  = lean_array_cptr(a);
    object ** end = it + sz;
    uint8 * dest  = lean_sarray_cptr(r);
    for (; it != end; ++it, ++dest) {
        *dest = lean_unbox(*it);
    }
    lean_dec(a);
    return r;
}

extern "C" LEAN_EXPORT obj_res lean_byte_array_data(obj_arg a) {
    usize sz       = lean_sarray_size(a);
    obj_res r      = lean_alloc_array(sz, sz);
    uint8 * it     = lean_sarray_cptr(a);
    uint8 * end    = it+sz;
    object ** dest = lean_array_cptr(r);
    for (; it != end; ++it, ++dest) {
        *dest = lean_box(*it);
    }
    lean_dec(a);
    return r;
}

extern "C" LEAN_EXPORT obj_res lean_byte_array_push(obj_arg a, uint8 b) {
    object * r = lean_sarray_ensure_exclusive(lean_sarray_ensure_capacity(a, lean_sarray_size(a) + 1, /* exact */ false));
    size_t & sz  = lean_to_sarray(r)->m_size;
    uint8 * it   = lean_sarray_cptr(r) + sz;
    *it = b;
    sz++;
    return r;
}

extern "C" LEAN_EXPORT obj_res lean_byte_array_replicate(b_obj_arg n, uint8 v) {
    if (!lean_is_scalar(n)) lean_internal_panic_out_of_memory();
    size_t sz = lean_unbox(n);
    object * r = lean_alloc_sarray(1, sz, sz);
    memset(lean_sarray_cptr(r), v, sz);
    return r;
}

size_t lean_nat_to_size_t_clamp(b_obj_arg n) {
    if (lean_is_scalar(n)) {
        return lean_unbox(n);
    } else if (lean_sarray_size(n) <= sizeof(size_t)) {
        return big_nat_to_size_t(n);
    } else {
        return SIZE_MAX;
    }
}

extern "C" LEAN_EXPORT obj_res lean_byte_array_copy_slice(b_obj_arg src, b_obj_arg o_src_off, obj_arg dest, b_obj_arg o_dest_off, b_obj_arg o_len, uint8 exact) {
    size_t ssz = lean_sarray_size(src);
    size_t dsz = lean_sarray_size(dest);
    size_t src_off = lean_nat_to_size_t_clamp(o_src_off);
    if (src_off > ssz) {
        return dest;
    }
    size_t len = std::min(lean_nat_to_size_t_clamp(o_len), ssz - src_off);
    size_t dest_off = std::min(lean_nat_to_size_t_clamp(o_dest_off), dsz);
    size_t new_dsz = std::max(dsz, dest_off + len);
    object * r = lean_sarray_ensure_exclusive(lean_sarray_ensure_capacity(dest, new_dsz, exact));
    lean_to_sarray(r)->m_size = new_dsz;
    // `r` is exclusive, so the ranges definitely cannot overlap
    memcpy(lean_sarray_cptr(r) + dest_off, lean_sarray_cptr(src) + src_off, len);
    return r;
}

extern "C" LEAN_EXPORT obj_res lean_mk_byte_array_unchecked(char const * s, size_t sz) {
    object * r = lean_alloc_sarray(1, sz, sz);
    memcpy(lean_sarray_cptr(r), s, sz);
    return r;
}

extern "C" LEAN_EXPORT uint64_t lean_byte_array_hash(b_obj_arg a) {
    return hash_str(lean_sarray_size(a), lean_sarray_cptr(a), 11);
}

extern "C" LEAN_EXPORT obj_res lean_float_array_mk(obj_arg a) {
    usize sz      = lean_array_size(a);
    obj_res r     = lean_alloc_sarray(sizeof(double), sz, sz); // NOLINT
    object ** it  = lean_array_cptr(a);
    object ** end = it + sz;
    double * dest = reinterpret_cast<double*>(lean_sarray_cptr(r));
    for (; it != end; ++it, ++dest) {
        *dest = lean_unbox_float(*it);
    }
    lean_dec(a);
    return r;
}

extern "C" LEAN_EXPORT obj_res lean_float_array_data(obj_arg a) {
    usize sz       = lean_sarray_size(a);
    obj_res r      = lean_alloc_array(sz, sz);
    double * it    = reinterpret_cast<double*>(lean_sarray_cptr(a));
    double * end   = it+sz;
    object ** dest = lean_array_cptr(r);
    for (; it != end; ++it, ++dest) {
        *dest = lean_box_float(*it);
    }
    lean_dec(a);
    return r;
}

extern "C" LEAN_EXPORT obj_res lean_float_array_push(obj_arg a, double d) {
    object * r = lean_sarray_ensure_exclusive(lean_sarray_ensure_capacity(a, lean_sarray_size(a) + 1, /* exact */ false));
    size_t & sz  = lean_to_sarray(r)->m_size;
    double * it  = reinterpret_cast<double*>(lean_sarray_cptr(r)) + sz;
    *it = d;
    sz++;
    return r;
}

// =======================================
// Array functions for generated code

extern "C" LEAN_EXPORT object * lean_mk_array(obj_arg n, obj_arg v) {
    size_t sz;
    if (lean_is_scalar(n)) {
        sz = lean_unbox(n);
    } else {
        sz = big_nat_to_size_t(n);
        lean_dec(n);
    }
    object * r    = lean_alloc_array(sz, sz);
    object ** it  = lean_array_cptr(r);
    object ** end = it + sz;
    for (; it != end; ++it) {
        *it = v;
    }
    if (sz == 0) {
        lean_dec(v);
    } else if (sz > 1) {
        lean_inc_n(v, sz - 1);
    }
    return r;
}

extern "C" LEAN_EXPORT obj_res lean_copy_expand_array(obj_arg a, bool expand) {
    size_t sz      = lean_array_size(a);
    size_t cap     = lean_array_capacity(a);
    lean_assert(cap >= sz);
    if (expand) cap = (cap + 1) * 2;
    lean_assert(!expand || cap > sz);
    object * r     = lean_alloc_array(sz, cap);
    if (lean_array_is_marked_linear(a)) lean_array_mark_linear_core(r);
    object ** it   = lean_array_cptr(a);
    object ** dest = lean_array_cptr(r);
    int rc = lean_internal_get_rc(a);
    if (rc == 1) {
        // Transfer ownership of the elements to the new array.
        memcpy(dest, it, sz * sizeof(object *));
        lean_dealloc(a, lean_array_byte_size(a));
    } else if (rc == 0) {
        // Elements of a persistent array are scalars, persistent objects, or frozen objects.
        if (sz != 0) memcpy(dest, it, sz * sizeof(object *));
    } else {
        auto copy = [&](size_t i) {
            object * v = it[i];
            dest[i] = v;
            lean_inc(v);
        };
        // Unroll only for multiples of four to cover common 32-element PersistentHashMap
        // nodes without the overhead of handling a remainder on small arrays.
        if (sz % 4 == 0) {
            for (size_t i = 0; i < sz; i += 4) {
                copy(i);
                copy(i + 1);
                copy(i + 2);
                copy(i + 3);
            }
        } else {
            for (size_t i = 0; i < sz; ++i) copy(i);
        }
        lean_dec(a);
    }
    return r;
}

__attribute__((noinline))
extern "C" LEAN_EXPORT obj_res lean_copy_expand_array_nonlinear(obj_arg a, bool expand) {
    if (lean_array_is_marked_linear(a) && should_abort_on_nonlinearity()) {
        lean_panic_print_backtrace(true);
        lean_internal_panic("array marked by `Array.markLinear` was used non-linearly");
    }
    return lean_copy_expand_array(a, expand);
}

extern "C" LEAN_EXPORT object * lean_array_push(obj_arg a, obj_arg v) {
    object * r;
    if (lean_is_exclusive(a)) {
        if (lean_array_capacity(a) > lean_array_size(a))
            r = a;
        else
            r = lean_copy_expand_array(a, true);
    } else {
        r = lean_copy_expand_array_nonlinear(a, lean_array_capacity(a) < 2*lean_array_size(a) + 1);
    }
    lean_assert(lean_array_capacity(r) > lean_array_size(r));
    size_t & sz  = lean_to_array(r)->m_size;
    object ** it = lean_array_cptr(r) + sz;
    *it = v;
    sz++;
    return r;
}

// =======================================
// Name primitives

// Specialize for string components up to 32 bytes so the loop can run without calls.
// When a numeral or longer string needs comparison, name_eq_loop<false> handles
// that component and all remaining prefixes.
template<bool specializeShortStrings>
static uint8 name_eq_loop(b_lean_obj_arg n1, b_lean_obj_arg n2) {
    while (true) {
        lean_assert(!lean_is_scalar(n1));
        lean_assert(!lean_is_scalar(n2));
        lean_assert(n1 && n2);
        if (lean_ptr_tag(n1) != lean_ptr_tag(n2))
            return false;
        object * x = lean_ctor_get(n1, 1);
        object * y = lean_ctor_get(n2, 1);
        if (x != y) {
            if constexpr (specializeShortStrings) {
                if (lean_ptr_tag(n1) != 1)
                    return name_eq_loop<false>(n1, n2);
                size_t n = lean_string_size(x); // Includes the trailing zero.
                if (n != lean_string_size(y))
                    return false;
                char const * a = lean_string_cstr(x);
                char const * b = lean_string_cstr(y);
                if (n <= 16) {
                    if (!string_bytes_eq_short(a, b, n))
                        return false;
                } else if (n <= 32) {
                    if (!string_bytes_eq_medium(a, b, n))
                        return false;
                } else {
                    return name_eq_loop<false>(n1, n2);
                }
            } else if (!(lean_ptr_tag(n1) == 1 ? lean_string_eq(x, y) : lean_nat_eq(x, y))) {
                return false;
            }
        }
        n1 = lean_ctor_get(n1, 0);
        n2 = lean_ctor_get(n2, 0);
        if (n1 == n2)
            return true;
        if (lean_is_scalar(n1) != lean_is_scalar(n2))
            return false;
    }
}

extern "C" LEAN_EXPORT uint8 lean_name_eq_cold(b_lean_obj_arg n1, b_lean_obj_arg n2) {
    return name_eq_loop<true>(n1, n2);
}

// =======================================
// Runtime info

extern "C" LEAN_EXPORT object * lean_closure_max_args(object *) {
    return lean_unsigned_to_nat((unsigned)LEAN_CLOSURE_MAX_ARGS);
}

extern "C" LEAN_EXPORT object * lean_max_small_nat(object *) {
    return lean_usize_to_nat(LEAN_MAX_SMALL_NAT);
}

// =======================================
// Debugging helper functions

extern "C" obj_res lean_io_eprintln(obj_arg s);
void io_eprintln(obj_arg s) {
    object * r = lean_io_eprintln(s);
    lean_assert(lean_io_result_is_ok(r));
    lean_dec(r);
}

extern "C" LEAN_EXPORT object * lean_dbg_trace(obj_arg s, obj_arg fn) {
    io_eprintln(s);
    return lean_apply_1(fn, lean_box(0));
}

extern "C" LEAN_EXPORT object * lean_dbg_sleep(uint32 ms, obj_arg fn) {
    chrono::milliseconds c(ms);
    this_thread::sleep_for(c);
    return lean_apply_1(fn, lean_box(0));
}

extern "C" LEAN_EXPORT object * lean_dbg_trace_if_shared(b_obj_arg s, obj_arg a) {
    if (!lean_is_scalar(a) && !lean_is_exclusive(a)) {
        io_eprintln(mk_string(std::string("shared RC ") + lean_string_cstr(s)));
    }
    return a;
}

extern "C" LEAN_EXPORT object * lean_dbg_stack_trace(obj_arg fn) {
    print_backtrace(/* force_stderr */ false);
    return lean_apply_1(fn, lean_box(0));
}

// =======================================
// Module initialization

static std::vector<lean_external_class*> * g_ext_classes;
static mutex                             * g_ext_classes_mutex;

extern "C" LEAN_EXPORT lean_external_class * lean_register_external_class(lean_external_finalize_proc p1, lean_external_foreach_proc p2) {
    unique_lock<mutex> lock(*g_ext_classes_mutex);
    external_object_class * cls = new external_object_class{p1, p2};
    g_ext_classes->push_back(cls);
    return cls;
}

void initialize_object() {
    g_saved_stderr = stderr;  // Save original pointer early
    g_ext_classes       = new std::vector<external_object_class*>();
    g_ext_classes_mutex = new mutex();
    g_array_empty       = lean_alloc_array(0, 0);
    mark_persistent(g_array_empty);
}

void finalize_object() {
    for (external_object_class * cls : *g_ext_classes) delete cls;
    delete g_ext_classes;
    delete g_ext_classes_mutex;
}

void lock_simple_atomic(std::atomic<int>& lock) {
    while (true) {
        lock.wait(1);
        int should = 0;
        if (lock.compare_exchange_strong(should, 1)) {
            break;
        }
    }
}

void unlock_simple_atomic(std::atomic<int>& lock) {
    lock.store(0);
    lock.notify_one();
}

extern "C" LEAN_EXPORT lean_object* lean_obj_once_cold(lean_object** loc, lean_once_cell_t* tok, lean_object* (*init)(void)) {
    lock_simple_atomic(tok->lock);
    if (tok->state.load() != 1) {
        // PROTOTYPE (request heaps): the constant outlives the request that first uses it
        {
            request_suspension suspension(true);
            *loc = init();
        }
        lean_mark_persistent(*loc);
        tok->state.store(1);
    }
    unlock_simple_atomic(tok->lock);
    return *loc;
}

extern "C" LEAN_EXPORT uint8_t lean_uint8_once_cold(uint8_t* loc, lean_once_cell_t* tok, uint8_t (*init)(void)) {
    lock_simple_atomic(tok->lock);
    if (tok->state.load() != 1) {
        *loc = init();
        tok->state.store(1);
    }
    unlock_simple_atomic(tok->lock);
    return *loc;
}

extern "C" LEAN_EXPORT uint16_t lean_uint16_once_cold(uint16_t* loc, lean_once_cell_t* tok, uint16_t (*init)(void)) {
    lock_simple_atomic(tok->lock);
    if (tok->state.load() != 1) {
        *loc = init();
        tok->state.store(1);
    }
    unlock_simple_atomic(tok->lock);
    return *loc;
}

extern "C" LEAN_EXPORT uint32_t lean_uint32_once_cold(uint32_t* loc, lean_once_cell_t* tok, uint32_t (*init)(void)) {
    lock_simple_atomic(tok->lock);
    if (tok->state.load() != 1) {
        *loc = init();
        tok->state.store(1);
    }
    unlock_simple_atomic(tok->lock);
    return *loc;
}

extern "C" LEAN_EXPORT uint64_t lean_uint64_once_cold(uint64_t* loc, lean_once_cell_t* tok, uint64_t (*init)(void)) {
    lock_simple_atomic(tok->lock);
    if (tok->state.load() != 1) {
        *loc = init();
        tok->state.store(1);
    }
    unlock_simple_atomic(tok->lock);
    return *loc;
}

extern "C" LEAN_EXPORT size_t lean_usize_once_cold(size_t* loc, lean_once_cell_t* tok, size_t (*init)(void)) {
    lock_simple_atomic(tok->lock);
    if (tok->state.load() != 1) {
        *loc = init();
        tok->state.store(1);
    }
    unlock_simple_atomic(tok->lock);
    return *loc;
}

extern "C" LEAN_EXPORT float lean_float32_once_cold(float* loc, lean_once_cell_t* tok, float (*init)(void)) {
    lock_simple_atomic(tok->lock);
    if (tok->state.load() != 1) {
        *loc = init();
        tok->state.store(1);
    }
    unlock_simple_atomic(tok->lock);
    return *loc;
}

extern "C" LEAN_EXPORT double lean_float_once_cold(double* loc, lean_once_cell_t* tok, double (*init)(void)) {
    lock_simple_atomic(tok->lock);
    if (tok->state.load() != 1) {
        *loc = init();
        tok->state.store(1);
    }
    unlock_simple_atomic(tok->lock);
    return *loc;
}


}
