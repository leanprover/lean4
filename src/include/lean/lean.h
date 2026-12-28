/*
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#pragma once
/* The kernel is built with `-Werror=conversion`, which this header does not satisfy. */
#ifdef __clang__
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wconversion"
#endif
#include <stddef.h>
#include <stdbool.h>
#include <stdint.h>
#include <limits.h>
#include <float.h>

#ifndef __has_builtin
#  define __has_builtin(x) 0
#endif

// The bundled toolchain omits math.h; only the fallback implementations need it.
#if !__has_builtin(__builtin_elementwise_minimum) || \
    !__has_builtin(__builtin_elementwise_minimumnum) || \
    !__has_builtin(__builtin_elementwise_maximum) || \
    !__has_builtin(__builtin_elementwise_maximumnum)
#include <math.h>
#endif

#include <lean/config.h>

#ifdef LEAN_MIMALLOC
#include <lean/mimalloc.h>
#endif

#ifdef __cplusplus
#include <atomic>
#include <stdlib.h>
#define _Atomic(t) std::atomic<t>
#define LEAN_USING_STD using namespace std; /* NOLINT */
extern "C" {
#else
#include <stdatomic.h>
#define  LEAN_USING_STD
#endif

#define LEAN_CLOSURE_MAX_ARGS      16
#define LEAN_OBJECT_SIZE_DELTA     8
#define LEAN_MAX_SMALL_OBJECT_SIZE 4096
#define LEAN_MAX_SMALL_NAT         (SIZE_MAX >> 1)

#ifdef _MSC_VER
#define LEAN_ALLOCA(s) _alloca(s)
#include <stdnoreturn.h>
#define LEAN_NORETURN _Noreturn
#else
#define LEAN_ALLOCA(s) alloca(s)
#define LEAN_NORETURN __attribute__((noreturn))
#endif

/* Marks a function whose returned pointer does not alias any other live pointer, like `malloc`. */
#if defined(__GNUC__) || defined(__clang__)
#define LEAN_ATTR_MALLOC __attribute__((malloc))
#elif defined(_MSC_VER)
#define LEAN_ATTR_MALLOC __declspec(restrict)
#else
#define LEAN_ATTR_MALLOC
#endif

#if defined(__GNUC__) || defined(__clang__)
#define LEAN_UNLIKELY(x) (__builtin_expect((x), 0))
#define LEAN_LIKELY(x) (__builtin_expect((x), 1))

#ifdef NDEBUG
#define LEAN_ALWAYS_INLINE __attribute__((always_inline))
#else
// We have observed stack frame increases from forced inlining overflowing the stack in debug builds,
// let's leave the decision to the compiler in that case
#define LEAN_ALWAYS_INLINE
#endif

#else
#define LEAN_UNLIKELY(x) (x)
#define LEAN_LIKELY(x) (x)
#define LEAN_ALWAYS_INLINE
#endif

/* Tells the optimizer that `x` holds; `x` must not contain function calls. */
#if defined(__clang__)
#define LEAN_ASSUME(x) __builtin_assume(x)
#elif defined(__GNUC__)
#define LEAN_ASSUME(x) do { if (!(x)) __builtin_unreachable(); } while (0)
#else
#define LEAN_ASSUME(x) ((void)0)
#endif

#ifndef assert
#ifdef NDEBUG
#define assert(expr)
#else
void lean_notify_assert(const char * fileName, int line, const char * condition);
#define assert(expr) { if (LEAN_UNLIKELY(!(expr))) lean_notify_assert(__FILE__, __LINE__, #expr); }
#endif
#endif

// We set `LEAN_EXPORTING` when compiling objects of libleanshared, but not when including this header in any other context.
#ifdef LEAN_EXPORTING
#ifdef _WIN32
#define LEAN_EXPORT __declspec(dllexport)
#else
#define LEAN_EXPORT __attribute__((visibility("default")))
#endif
#else
#define LEAN_EXPORT
#endif

// `FLT_EVAL_METHOD` is mandated to exist by the standard since C++11 and C99, but if we're in danger of triggering this
// error, all bets are probably off and we should check whether it exists to avoid falling back to `0`.
// We also perform this check in `lean.h` rather than in one of the runtime files because it is only valid per translation
// unit, so we try to be safe and check it in all translation units.
// TS 18661-3 methods 0 and 16 differ only for types narrower than float.
#if !defined(FLT_EVAL_METHOD) || (FLT_EVAL_METHOD != 0 && FLT_EVAL_METHOD != 16)
#error Lean requires `FLT_EVAL_METHOD` to be 0 or 16 to ensure predictable semantics for floating-point operations.
#endif

#define LEAN_BYTE(Var, Index) *(((uint8_t*)&Var)+Index)

#define LeanMaxCtorTag  243
#define LeanPromise     244
#define LeanClosure     245
#define LeanArray       246
#define LeanStructArray 247
#define LeanScalarArray 248
#define LeanString      249
/* 250 is unused, formerly `LeanMPZ`. */
#define LeanThunk       251
#define LeanTask        252
#define LeanRef         253
#define LeanExternal    254
#define LeanReserved    255

// The number of object fields must fit in the byte `m_other`.
#define LEAN_MAX_CTOR_NUM_OBJS 255
#define LEAN_MAX_CTOR_SCALARS_SIZE 1023

static inline bool lean_is_big_object_tag(uint8_t tag) {
    return tag == LeanArray || tag == LeanStructArray || tag == LeanScalarArray || tag == LeanString;
}

#define LEAN_CASSERT(predicate) LEAN_impl_CASSERT_LINE(predicate, __LINE__, __FILE__)

#define LEAN_impl_PASTE(a, b) a##b
#define LEAN_impl_CASSERT_LINE(predicate, line, file) \
    typedef char LEAN_impl_PASTE(assertion_failed_##file##_, line)[2*!!(predicate)-1];

LEAN_CASSERT(sizeof(size_t) == sizeof(void*));

/*
Lean object header.

The reference counter `m_rc` field also encodes whether the object is single threaded (> 0), multi threaded (< 0), or
reference counting is not needed (== 0). We don't use reference counting for objects stored in compact regions, or
marked as persistent.

To stay memory-safe when a count would exceed the 32-bit range, we reserve a band of deeply negative
values as "sticky": a single-threaded count that overflows past INT_MAX wraps directly into it, and
a multi-threaded count descending toward INT_MIN is caught in it before it can wrap. Once in the
sticky range the object is frozen: it is never freed and its count is no longer adjusted. See
`LEAN_RC_STICKY` / `LEAN_RC_STICKY_DROP` for the exact thresholds. This trades an unbounded but
practically exceedingly unlikely memory leak for memory safety under reference-count over/underflow.

Small objects in compact regions and small objects allocated by mimalloc use `m_cs_sz` to
record the allocation size. A queued constructor no longer needs the size. On 64-bit machines,
the fields `m_rc` and `m_cs_sz` store the next object in the deletion worklist.
These two fields together have 48-bits, and this is enough for most modern computers.
In 32-bit machines, the field `m_rc` is sufficient.
Note that as a result, this code is not compatible with ARM MTE or HWASAN,
which use extra pointer bits which do not fit (https://github.com/leanprover/lean4/issues/13113).


The field `m_other` is used to store the number of fields in a constructor object and the element size in a scalar array.
For arrays, scalar arrays and strings its uppermost bit (`LEAN_LINEAR_MARK_MASK`) holds the linearity marker set by
`markLinear`; read the element size of a scalar array with `lean_sarray_elem_size`, which masks it out.

Keep these fields as fixed-width integers. With bit-fields, Clang on x86-64 can emit an extra shift
when comparing `m_tag` and a read-modify-write of the entire 32-bit word when setting `m_tag` and
`m_other` while preserving `m_cs_sz`.
*/
typedef struct {
    int      m_rc;
    uint16_t m_cs_sz;
    uint8_t  m_other;
    uint8_t  m_tag;
} lean_object;

/*
In our runtime, a Lean function consume the reference counter (RC) of its argument or not.
We say this behavior is part of the "calling convention" for the function. We say an argument uses:
x
1- "standard" calling convention if it consumes/decrements the RC.
   In this calling convention each argument should be viewed as a resource that is consumed by the function.
   This is roughly equivalent to `S && a` in C++, where `S` is a smart pointer, and `a` is the argument.
   When this calling convention is used for an argument `x`, then it is safe to perform destructive updates to
   `x` if its RC is 1.

2- "borrowed" calling convention if it doesn't consume/decrement the RC, and it is the responsibility of the caller
   to decrement the RC.
   This is roughly equivalent to `S const & a` in C++, where `S` is a smart pointer, and `a` is the argument.

For returning objects, we also have two conventions

1- "standard" result. The caller is responsible for consuming the RC of the result.
   This is roughly equivalent to returning a smart point `S` by value in C++.

2- "borrowed" result. The caller is not responsible for decreasing the RC.
   This is roughly equivalent to returning a smart point reference `S const &` in C++.

Functions stored in closures use the "standard" calling convention.
*/

/* The following typedef's are used to document the calling convention for the primitives. */
typedef lean_object * lean_obj_arg;   /* Standard object argument. */
typedef lean_object * b_lean_obj_arg; /* Borrowed object argument. */
typedef lean_object * u_lean_obj_arg; /* Unique (aka non shared) object argument. */
typedef lean_object * lean_obj_res;   /* Standard object result. */
typedef lean_object * b_lean_obj_res; /* Borrowed object result. */

typedef struct {
    lean_object   m_header;
    lean_object * m_objs[];
} lean_ctor_object;

/* Array arrays */
typedef struct {
    lean_object   m_header;
    size_t        m_size;
    size_t        m_capacity;
    lean_object * m_data[];
} lean_array_object;

/* Scalar arrays */
typedef struct {
    lean_object   m_header;
    size_t        m_size;
    size_t        m_capacity;
    uint8_t       m_data[];
} lean_sarray_object;

typedef struct {
    lean_object m_header;
    size_t      m_size;     /* byte length including '\0' terminator */
    size_t      m_capacity;
    size_t      m_length;   /* UTF8 length */
    char        m_data[];
} lean_string_object;

/* Linearity marker bit (see `Array.markLinear`) in the `m_other` header field of arrays, scalar
   arrays and strings. */
#define LEAN_LINEAR_MARK_MASK 0x80u

typedef struct {
    lean_object   m_header;
    void *        m_fun;
    uint16_t      m_arity;     /* Number of arguments expected by m_fun. */
    uint16_t      m_num_fixed; /* Number of arguments that have been already fixed. */
    lean_object * m_objs[];
} lean_closure_object;

typedef struct {
    lean_object   m_header;
    lean_object * m_value;
} lean_ref_object;

typedef struct {
    lean_object            m_header;
    _Atomic(lean_object *) m_value;
    _Atomic(lean_object *) m_closure;
} lean_thunk_object;

struct lean_task;

/* Data required for executing a Lean task. It is released as soon as
   the task terminates even if the task object itself is still referenced. */
typedef struct {
    lean_object *        m_closure;
    struct lean_task *   m_head_dep;
    struct lean_task *   m_next_dep;
    unsigned             m_prio;
    // This field is atomic as we access it both with and without holding the task_manager mutex.
    _Atomic(uint8_t)     m_canceled;
    // If true, task will not be freed until finished
    uint8_t              m_keep_alive;
    uint8_t              m_deleted;
} lean_task_imp;

/* Object of type `Task _`. The lifetime of a `lean_task` object can be represented as a state machine with atomic
   state transitions.

   In the following, `condition` describes a predicate uniquely identifying a state.

   creation:
   * Task.spawn ==> Queued
   * Task.map/bind ==> Waiting
   * Task.pure ==> Finished
   * Promise.new ==> Promised

   states:
   * Queued
     * condition: in task_manager::m_queues && m_imp != nullptr && !m_imp->m_deleted
     * invariant: m_value == nullptr
     * transition: RC becomes 0 ==> Deactivated (`deactivate_task` lock)
     * transition: dequeued by worker thread            ==> Running     (`spawn_worker` lock)
   * Waiting
     * condition: reachable from task via `m_head_dep->m_next_dep->...` && !m_imp->m_deleted
     * invariant: m_imp != nullptr && m_value == nullptr
     * invariant: task dependency is Queued/Waiting/Running
       * It cannot become Deactivated because this task should be holding an owned reference to it
     * transition: RC becomes 0 ==> Deactivated (`deactivate_task` lock)
     * transition: task dependency Finished ==> Queued (`handle_finished` under `spawn_worker` lock)
   * Promised
     * condition: obtained as result from promise
     * invariant: m_imp != nullptr && m_value == nullptr
     * transition: promise resolved ==> Finished (`resolve_core` under `spawn_worker` lock)
     * transition: RC becomes 0 ==> Deactivated (`deactivate_task` lock)
   * Running
     * condition: m_imp != nullptr && m_imp->m_closure == nullptr
       * The worker takes ownership of the closure when running it
     * invariant: m_value == nullptr
     * transition: RC becomes 0 ==> Deactivated (`deactivate_task` lock)
     * transition: finished execution                   ==> Finished    (`spawn_worker` lock)
   * Deactivated
     * condition: m_imp != nullptr && m_imp->m_deleted
     * invariant: RC == 0
     * invariant: m_imp->m_closure == nullptr && m_imp->m_head_dep == nullptr (both freed by `deactivate_task_core`)
       * Note that all dependent tasks must have already been Deactivated by the converse of the second Waiting invariant
     * invariant: m_value == nullptr
     * transition: dequeued by worker thread   ==> freed
     * transition: finished execution          ==> freed
     * transition: task dependency Finished    ==> freed
     * We must keep the task object alive until one of these transitions because in either case, we have live
       (internal, unowned) references to the task up to that point
     * transition: task dependency Deactivated ==> freed
   * Finished
     * condition: m_value != nullptr
     * invariant: m_imp == nullptr
     * transition: RC becomes 0 ==> freed (`deactivate_task` lock) */
typedef struct lean_task {
    lean_object              m_header;
    _Atomic(lean_object *)   m_value;
    // This field is atomic as we access it both with and without holding the task_manager mutex.
    _Atomic(lean_task_imp *) m_imp;
} lean_task_object;

typedef struct lean_promise {
    lean_object        m_header;
    lean_task_object * m_result;
} lean_promise_object;

typedef void (*lean_external_finalize_proc)(void *);
typedef void (*lean_external_foreach_proc)(void *, b_lean_obj_arg);

typedef struct {
    lean_external_finalize_proc m_finalize;
    lean_external_foreach_proc  m_foreach;
} lean_external_class;

LEAN_EXPORT lean_external_class * lean_register_external_class(lean_external_finalize_proc, lean_external_foreach_proc);

/* Object for wrapping external data. */
typedef struct {
    lean_object           m_header;
    lean_external_class * m_class;
    void *                m_data;
} lean_external_object;

static inline LEAN_ALWAYS_INLINE uint8_t lean_is_scalar(lean_object * o) { return ((size_t)(o) & 1) == 1; }
static inline lean_object * lean_box(size_t n) { return (lean_object*)(((size_t)(n) << 1) | 1); }
static inline size_t lean_unbox(lean_object * o) { return (size_t)(o) >> 1; }

#if defined(__has_feature)
#if __has_feature(thread_sanitizer)
#define LEAN_TSAN
#endif
#endif
#if defined(__SANITIZE_THREAD__)
#define LEAN_TSAN
#endif

/*
Under TSan we access `m_rc` through sequentially consistent atomics so that the otherwise
non-atomic single-threaded fast paths are not flagged as data races.
*/

static inline int lean_internal_get_rc(lean_object* o) {
#ifdef LEAN_TSAN
#ifdef __cplusplus
    return std::atomic_load_explicit((_Atomic(int)*)(&(o)->m_rc), std::memory_order_seq_cst);
#else
    return atomic_load_explicit((_Atomic(int)*)(&(o)->m_rc), memory_order_seq_cst);
#endif
#else
    return o->m_rc;
#endif
}

static inline void lean_internal_set_rc(lean_object* o, int rc) {
#ifdef LEAN_TSAN
#ifdef __cplusplus
    std::atomic_store_explicit((_Atomic(int)*)(&(o)->m_rc), rc, std::memory_order_seq_cst);
#else
    atomic_store_explicit((_Atomic(int)*)(&(o)->m_rc), rc, memory_order_seq_cst);
#endif
#else
    o->m_rc = rc;
#endif
}

// On x86 an explicit reload lets the compiler fold the adjustment into a single
// memory instruction. Only use this after establishing single-threaded ownership.
static inline int lean_internal_local_rc(lean_object * o) {
#if (defined(__x86_64__) || defined(__i386__)) && (defined(__GNUC__) || defined(__clang__)) && !defined(LEAN_TSAN)
    return *(volatile int *)&o->m_rc;
#else
    return lean_internal_get_rc(o);
#endif
}

static inline void lean_internal_add_rc(lean_object* o, int add) {
#ifdef LEAN_TSAN
#ifdef __cplusplus
    std::atomic_fetch_add_explicit((_Atomic(int)*)(&(o)->m_rc), add, std::memory_order_seq_cst);
#else
    atomic_fetch_add_explicit((_Atomic(int)*)(&(o)->m_rc), add, memory_order_seq_cst);
#endif
#else
    // Use unsigned arithmetic so that overflowing the single-threaded reference count wraps
    // deterministically into the negative "sticky" range instead of being undefined behavior.
    // The wrapped value is detected and frozen in `lean_inc_ref_n`, which keeps `add` small enough
    // for the wrap to land inside the sticky range (see `LEAN_RC_INC_MAX`).
    o->m_rc = (int)((unsigned)lean_internal_local_rc(o) + (unsigned)add);
#endif
}

static inline void lean_internal_sub_rc(lean_object* o, int sub) {
#ifdef LEAN_TSAN
#ifdef __cplusplus
    std::atomic_fetch_sub_explicit((_Atomic(int)*)(&(o)->m_rc), sub, std::memory_order_seq_cst);
#else
    atomic_fetch_sub_explicit((_Atomic(int)*)(&(o)->m_rc), sub, memory_order_seq_cst);
#endif
#else
    o->m_rc = lean_internal_local_rc(o) - sub;
#endif
}

LEAN_EXPORT void lean_set_exit_on_panic(bool flag);
/* Enable/disable panic messages */
LEAN_EXPORT void lean_set_panic_messages(bool flag);

LEAN_EXPORT void lean_panic(char const * msg, bool force_stderr);
LEAN_EXPORT lean_object * lean_panic_fn(lean_object * default_val, lean_object * msg);
LEAN_EXPORT lean_object * lean_panic_fn_borrowed(b_lean_obj_arg default_val, lean_object * msg);

LEAN_EXPORT LEAN_NORETURN void lean_internal_panic(char const * msg);
LEAN_EXPORT LEAN_NORETURN void lean_internal_panic_out_of_memory(void);
LEAN_EXPORT LEAN_NORETURN void lean_internal_panic_unreachable(void);
LEAN_EXPORT LEAN_NORETURN void lean_internal_panic_rc_overflow(void);
LEAN_EXPORT LEAN_NORETURN void lean_internal_panic_overflow(void);
/* Aborts of `Init.Data.Nat.Big` and `Init.Data.Nat.BigRuntime`, which take no strings because these modules
   do not extract closed terms. */
LEAN_EXPORT LEAN_NORETURN lean_object * lean_bignum_panic_out_of_memory(lean_object * unit);
LEAN_EXPORT LEAN_NORETURN lean_object * lean_bignum_panic_exponent_too_big(uint8_t op);
LEAN_EXPORT LEAN_NORETURN lean_object * lean_bignum_panic_invalid_numeral(lean_object * unit);

static inline bool lean_usize_mul_would_overflow(size_t a, size_t b) {
#if defined(__GNUC__) || defined(__clang__)
    size_t r;
    return __builtin_mul_overflow(a, b, &r);
#else
    return a != 0 && b > SIZE_MAX / a;
#endif
}

static inline bool lean_usize_add_would_overflow(size_t a, size_t b) {
#if defined(__GNUC__) || defined(__clang__)
    size_t r;
    return __builtin_add_overflow(a, b, &r);
#else
    return a > SIZE_MAX - b;
#endif
}

static inline size_t lean_usize_mul_checked(size_t a, size_t b) {
#if defined(__GNUC__) || defined(__clang__)
    size_t r;
    if (LEAN_UNLIKELY(__builtin_mul_overflow(a, b, &r))) {
        lean_internal_panic_overflow();
    }
    return r;
#else
    if (a != 0 && b > SIZE_MAX / a) {
        lean_internal_panic_overflow();
    }
    return a * b;
#endif
}

static inline size_t lean_usize_add_checked(size_t a, size_t b) {
#if defined(__GNUC__) || defined(__clang__)
    size_t r;
    if (LEAN_UNLIKELY(__builtin_add_overflow(a, b, &r))) {
        lean_internal_panic_overflow();
    }
    return r;
#else
    if (a > SIZE_MAX - b) {
        lean_internal_panic_overflow();
    }
    return a + b;
#endif
}

static inline size_t lean_align(size_t v, size_t a) {
    return (v / a)*a + a * (v % a != 0);
}

static inline unsigned lean_get_slot_idx(unsigned sz) {
    assert(sz > 0);
    assert(lean_align(sz, LEAN_OBJECT_SIZE_DELTA) == sz);
    return sz / LEAN_OBJECT_SIZE_DELTA - 1;
}

LEAN_EXPORT void lean_inc_heartbeat(void);

#ifdef LEAN_MIMALLOC
/*
Increments the heartbeat count and allocates an object via mimalloc.

This lives in `mimalloc.cpp` so that the mimalloc fast path can be
inlined into it.

Requires `sz` to be a positive multiple of `LEAN_OBJECT_SIZE_DELTA` of at most
`MI_SMALL_SIZE_MAX`. Initializes `m_cs_sz`.
*/
LEAN_EXPORT LEAN_ATTR_MALLOC lean_object * lean_alloc_small_object_core(unsigned sz);

/* Pack the variable part of the header into a single argument. The allocator supplies the
   initial reference count. The size has the same alignment and bound as for small objects. */
typedef struct {
    uint16_t size;
    uint8_t num_objs;
    uint8_t tag;
} lean_ctor_header;

LEAN_EXPORT LEAN_ATTR_MALLOC lean_object * lean_alloc_small_ctor(lean_ctor_header header);
#endif

#ifndef __cplusplus
void * malloc(size_t);  // avoid including big `stdlib.h`
#endif

static inline lean_object * lean_alloc_small_object(unsigned sz) {
#ifdef LEAN_MIMALLOC
    // NOTE: `sz` is known at compile time for most callers, folding the branch below
    sz = lean_align(sz, LEAN_OBJECT_SIZE_DELTA);
    if (LEAN_LIKELY(sz <= MI_SMALL_SIZE_MAX)) {
        return lean_alloc_small_object_core(sz);
    }
    lean_inc_heartbeat();
    void * mem = mi_malloc(sz);
    if (mem == 0) lean_internal_panic_out_of_memory();
    lean_object * o = (lean_object*)mem;
    // see the `m_cs_sz` comment at `lean_alloc_small_object_core`
    o->m_cs_sz = sz;
    return o;
#else
    lean_inc_heartbeat();
    void * mem = malloc(sizeof(size_t) + sz);
    if (mem == 0) lean_internal_panic_out_of_memory();
    *(size_t*)mem = sz;
    return (lean_object*)((size_t*)mem + 1);
#endif
}

#ifdef LEAN_MIMALLOC
static inline void lean_init_ctor_padding(lean_object * r, unsigned sz, unsigned aligned) {
    if (aligned > sz) {
        /* Sharing compares the padding. On 32-bit targets the last alignment
           unit can also contain an already initialized object field. */
        for (size_t i = sz / sizeof(size_t); i < aligned / sizeof(size_t); ++i)
            ((size_t*)r)[i] = 0;
    }
}
#endif

static inline lean_object * lean_alloc_ctor_memory(unsigned sz) {
#ifdef LEAN_MIMALLOC
    unsigned sz1 = lean_align(sz, LEAN_OBJECT_SIZE_DELTA);
    lean_object* r = lean_alloc_small_object(sz);
    lean_init_ctor_padding(r, sz, sz1);
    return r;
#else
    return lean_alloc_small_object(sz);
#endif
}

static inline unsigned lean_small_object_size(lean_object * o) {
#ifdef LEAN_MIMALLOC
    return o->m_cs_sz;
#else
    return *((size_t*)o - 1);
#endif
}

#ifndef __cplusplus
void free(void *);  // avoid including big `stdlib.h`
#endif

#if !defined(__STDC_VERSION_STDLIB_H__) || __STDC_VERSION_STDLIB_H__ < 202311L
#if defined(__GLIBC__) && (defined(__GNUC__) || defined(__clang__))
// glibc tacks on `__attribute__((nothrow))` to its declarations. In C++ this requires either
// `__attribute__((nothrow))` to be present or `noexcept`.
__attribute__((nothrow))
#endif
void free_sized(void* ptr, size_t);
#endif

static inline void lean_free_small_object(lean_object * o) {
#ifdef LEAN_MIMALLOC
    // Objects queued for deletion can have a worklist link in place of `m_cs_sz`.
    mi_free((void *)o);
#else
    size_t* ptr = (size_t*)o - 1;
    free_sized(ptr, *ptr + sizeof(size_t));
#endif
}

LEAN_EXPORT void lean_dealloc(void * o, size_t sz);
LEAN_EXPORT void * lean_alloc_memory(size_t sz);
LEAN_EXPORT lean_object * lean_alloc_object(size_t sz);
LEAN_EXPORT void lean_free_object(lean_object * o);


static inline uint8_t lean_ptr_tag(lean_object * o) {
    return o->m_tag;
}

static inline unsigned lean_ptr_other(lean_object * o) {
    return o->m_other;
}
/* The object size may be slightly bigger for constructor objects.
   The runtime does not track the size of the scalar size area.
   All constructor objects are "small", and allocated into pages.
   We retrieve their size by accessing the page header. The size of
   small objects is a multiple of LEAN_OBJECT_SIZE_DELTA */
LEAN_EXPORT size_t lean_object_byte_size(lean_object * o);

/* Returns the size of the salient part of an object's storage,
   i.e. the parts that contribute to the value representation;
   padding or unused capacity is excluded. Operations that read
   from an object's storage must only access these parts, since
   the non-salient parts may not be initialized. */
LEAN_EXPORT size_t lean_object_data_byte_size(lean_object * o);

static inline bool lean_is_mt(lean_object * o) {
    return lean_internal_get_rc(o) < 0;
}

static inline bool lean_is_st(lean_object * o) {
    return lean_internal_get_rc(o) > 0;
}

/* We never update the reference counter of objects stored in compact regions and allocated at initialization time. */
static inline bool lean_is_persistent(lean_object * o) {
    return lean_internal_get_rc(o) == 0;
}

static inline bool lean_has_rc(lean_object * o) {
    return lean_internal_get_rc(o) != 0;
}

static inline _Atomic(int) * lean_get_rc_mt_addr(lean_object* o) {
    return (_Atomic(int)*)(&(o->m_rc));
}

/* Reference counts that over- or underflow the 32-bit counter land in a deeply negative "sticky" range, and
   the object is then frozen: it is never freed and its count is no longer adjusted. Reaching this range is
   astronomically rare in either direction (a single-threaded count overflowing past INT_MAX, or a multi-threaded
   count descending toward INT_MIN). Because relaxed reads of the count can be slightly stale across threads, we
   use a wide band with two thresholds:
   - once `rc <= LEAN_RC_STICKY_DROP`, drops (decrements) stop adjusting the count;
   - once `rc <= LEAN_RC_STICKY`, increments stop as well.
   A thread whose read predates the count entering the band still commits its adjustment, so the width of
   the band, and the room between `LEAN_RC_STICKY` and INT_MIN, are what bound how far such adjustments can
   move a frozen count: it takes more of them in flight at once than the band is wide to lift the count back
   out or to wrap it past INT_MIN. `LEAN_RC_INC_MAX` bounds what a single one of them contributes. */
// sync with tests/verif/Verif/runtime/RC.lean (`LEAN_RC_STICKY`, `LEAN_RC_STICKY_DROP`)
#define LEAN_RC_STICKY      (INT_MIN + 0x10000000)
#define LEAN_RC_STICKY_DROP (INT_MIN + 0x20000000)

// Use an aligned memory comparison for a relaxed load with a single unsigned test.
static inline LEAN_ALWAYS_INLINE bool lean_internal_slow_rc_gt(lean_object * o, unsigned threshold) {
#if (defined(__x86_64__) || defined(__i386__)) && defined(__GCC_ASM_FLAG_OUTPUTS__) && !defined(LEAN_TSAN) && !defined(_MSC_VER)
    bool above;
    __asm__ __volatile__("cmp{l %2, %1| dword ptr %1, %2}" : "=@cca"(above) : "m"(o->m_rc), "ir"(threshold));
    return above;
#elif (defined(__x86_64__) || defined(__i386__)) && !defined(LEAN_TSAN)
    LEAN_USING_STD
    return (unsigned)atomic_load_explicit(lean_get_rc_mt_addr(o), memory_order_relaxed) > threshold;
#else
    return (unsigned)lean_internal_get_rc(o) > threshold;
#endif
}

/* Whether the count of `o` is thread-shared and not stuck, that is, one that increments still
   adjust. Read as unsigned, a persistent count (0), a single-threaded count and a stuck count all
   fall below every such count, so one comparison rejects them all. */
// sync with tests/verif/Verif/runtime/RC.lean (`isUnstuckMt_unsigned`)
static inline bool lean_is_unstuck_mt(lean_object * o) {
    return lean_internal_slow_rc_gt(o, (unsigned)LEAN_RC_STICKY);
}

/* Whether the count of `o` is one no drop will ever free: persistent, or at or below the drop
   threshold. Read as unsigned, both fall below every unstuck thread-shared count, so one comparison
   catches both; so would a single-threaded count, which callers must have excluded first. */
// sync with tests/verif/Verif/runtime/RC.lean (`isNeverFreed_unsigned`)
static inline bool lean_is_never_freed(lean_object * o) {
    assert(!lean_is_st(o));
    return (unsigned)lean_internal_get_rc(o) <= (unsigned)LEAN_RC_STICKY_DROP;
}

/* Largest `n` that `lean_inc_ref_n` adjusts the count by inline; above this it defers to
   `lean_inc_ref_huge_n`, which either applies the whole `n` or leaves the object frozen. Overflow
   in either direction still lands inside the sticky range for any `n` up to
   `LEAN_RC_STICKY - INT_MIN`, so this is far below what soundness alone requires: it caps how much
   of the room below `LEAN_RC_STICKY` one increment can consume, leaving the rest as margin against
   adjustments in flight on other threads. Code generation only ever emits `n` in the low thousands,
   so a constant `n` folds this test away and never reaches the bound. */
// sync with tests/verif/Verif/runtime/RC.lean (`LEAN_RC_INC_MAX`)
#define LEAN_RC_INC_MAX ((size_t)0x10000)

/* An overflowing single-threaded count lands at or below this: the inline increment wraps it into
   `[INT_MIN, INT_MIN + LEAN_RC_INC_MAX)`, and `lean_inc_ref_huge_n` freezes it here, so
   `lean_mark_mt` can still tell an object only one thread owns. A frozen thread-shared count stays
   above it while at most 4094 maximal increments are in flight at once, two fewer than the sticky
   range already allows before a frozen count wraps into the single-threaded range (i.e. about
   equally safe to assume not to happen in practice). */
// sync with tests/verif/Verif/runtime/RC.lean (`LEAN_RC_STUCK_ST`)
#define LEAN_RC_STUCK_ST (INT_MIN + (int)LEAN_RC_INC_MAX)

/* Cold path of `lean_inc_ref_n` for increments above `LEAN_RC_INC_MAX`. */
LEAN_EXPORT void lean_inc_ref_huge_n(lean_object * o, size_t n);

// sync with tests/verif/Verif/runtime/RC.lean (`incRefN`)
static inline void lean_inc_ref_n(lean_object * o, size_t n) {
    // A count above this could wrap clean past the sticky range, on either the single-threaded or
    // the thread-shared path, so both are handed to the cold helper. The test is on `n` alone, so a
    // constant count folds it away in either direction; only a non-constant count keeps a runtime
    // compare, and `lean_mk_array` is the sole caller passing one.
    if (LEAN_UNLIKELY(n > LEAN_RC_INC_MAX)) {
        lean_inc_ref_huge_n(o, n);
        return;
    }
    if (LEAN_LIKELY(lean_is_st(o))) {
        lean_internal_add_rc(o, n);
    } else if (lean_is_unstuck_mt(o)) {
#ifdef __cplusplus
        std::atomic_fetch_sub_explicit(lean_get_rc_mt_addr(o), n, std::memory_order_relaxed);
#else
        atomic_fetch_sub_explicit(lean_get_rc_mt_addr(o), n, memory_order_relaxed);
#endif
    }
}

static inline void lean_inc_ref(lean_object * o) {
    lean_inc_ref_n(o, 1);
}

LEAN_EXPORT void lean_dec_ref_cold(lean_object * o);

// sync with tests/verif/Verif/runtime/RC.lean (`decRef`)
static inline LEAN_ALWAYS_INLINE void lean_dec_ref(lean_object * o) {
    if (LEAN_LIKELY(lean_internal_get_rc(o) > 1)) {
        lean_internal_sub_rc(o, 1);
    } else if (lean_internal_slow_rc_gt(o, 0)) {
        lean_dec_ref_cold(o);
    }
}
static inline void LEAN_ALWAYS_INLINE lean_inc(lean_object * o) { if (!lean_is_scalar(o)) lean_inc_ref(o); }
static inline void lean_inc_n(lean_object * o, size_t n) { if (!lean_is_scalar(o)) lean_inc_ref_n(o, n); }
static inline void LEAN_ALWAYS_INLINE lean_dec(lean_object * o) { if (!lean_is_scalar(o)) lean_dec_ref(o); }

static inline bool lean_is_ctor(lean_object * o) { return lean_ptr_tag(o) <= LeanMaxCtorTag; }
static inline bool lean_is_closure(lean_object * o) { return lean_ptr_tag(o) == LeanClosure; }
static inline bool lean_is_array(lean_object * o) { return lean_ptr_tag(o) == LeanArray; }
static inline bool lean_is_sarray(lean_object * o) { return lean_ptr_tag(o) == LeanScalarArray; }
static inline bool lean_is_string(lean_object * o) { return lean_ptr_tag(o) == LeanString; }
static inline bool lean_is_thunk(lean_object * o) { return lean_ptr_tag(o) == LeanThunk; }
static inline bool lean_is_task(lean_object * o) { return lean_ptr_tag(o) == LeanTask; }
static inline bool lean_is_promise(lean_object * o) { return lean_ptr_tag(o) == LeanPromise; }
static inline bool lean_is_external(lean_object * o) { return lean_ptr_tag(o) == LeanExternal; }
static inline bool lean_is_ref(lean_object * o) { return lean_ptr_tag(o) == LeanRef; }

static inline unsigned lean_obj_tag(lean_object * o) {
    if (lean_is_scalar(o)) return lean_unbox(o); else return lean_ptr_tag(o);
}

static inline lean_object* lean_obj_tag_nat(b_lean_obj_arg o) {
    return lean_box(lean_obj_tag(o));
}

static inline lean_ctor_object * lean_to_ctor(lean_object * o) { assert(lean_is_ctor(o)); return (lean_ctor_object*)(o); }
static inline lean_closure_object * lean_to_closure(lean_object * o) { assert(lean_is_closure(o)); return (lean_closure_object*)(o); }
static inline lean_array_object * lean_to_array(lean_object * o) { assert(lean_is_array(o)); return (lean_array_object*)(o); }
static inline lean_sarray_object * lean_to_sarray(lean_object * o) { assert(lean_is_sarray(o)); return (lean_sarray_object*)(o); }
static inline lean_string_object * lean_to_string(lean_object * o) { assert(lean_is_string(o)); return (lean_string_object*)(o); }
static inline lean_thunk_object * lean_to_thunk(lean_object * o) { assert(lean_is_thunk(o)); return (lean_thunk_object*)(o); }
static inline lean_task_object * lean_to_task(lean_object * o) { assert(lean_is_task(o)); return (lean_task_object*)(o); }
static inline lean_promise_object * lean_to_promise(lean_object * o) { assert(lean_is_promise(o)); return (lean_promise_object*)(o); }
static inline lean_ref_object * lean_to_ref(lean_object * o) { assert(lean_is_ref(o)); return (lean_ref_object*)(o); }
static inline lean_external_object * lean_to_external(lean_object * o) { assert(lean_is_external(o)); return (lean_external_object*)(o); }

static inline bool lean_is_exclusive(lean_object * o) {
    if (LEAN_LIKELY(lean_is_st(o))) {
        return lean_internal_get_rc(o) == 1;
    } else {
        return false;
    }
}

static inline uint8_t lean_is_exclusive_obj(lean_object * o) {
    if (lean_is_scalar(o)) {
        return 1;
    } else {
        return lean_is_exclusive(o);
    }
}

#if defined(LEAN_MIMALLOC) && !defined(LEAN_TSAN)
LEAN_EXPORT void lean_release_ctor(lean_object *o);
#endif

/* Release an unqueued constructor whose fields have already been consumed. */
static inline void lean_free_ctor(lean_object * o) {
#if defined(LEAN_MIMALLOC) && !defined(LEAN_TSAN)
    lean_release_ctor(o);
#elif defined(LEAN_MIMALLOC)
    mi_free_csize_nonnull(o, lean_small_object_size(o));
#else
    lean_free_small_object(o);
#endif
}

static inline void lean_del_object(lean_object * o) {
    if (!lean_is_scalar(o)) {
        assert(lean_is_ctor(o));
        lean_free_ctor(o);
    }
}

static inline bool lean_is_shared(lean_object * o) {
    if (LEAN_LIKELY(lean_is_st(o))) {
        return lean_internal_get_rc(o) > 1;
    } else {
        return false;
    }
}

static inline bool lean_is_marked_linear_core(b_lean_obj_arg o) {
    return (o->m_other & LEAN_LINEAR_MARK_MASK) != 0;
}

// Precondition: All objects being marked as linear must be unique at the time of marking.
static inline void lean_mark_linear_core(u_lean_obj_arg o) {
    assert(lean_is_exclusive(o));
    o->m_other |= LEAN_LINEAR_MARK_MASK;
}

LEAN_EXPORT void lean_mark_mt(lean_object * o);
LEAN_EXPORT void lean_mark_persistent(lean_object * o);
LEAN_EXPORT void lean_mark_persistent_shared(lean_object * o);

static inline void lean_set_st_header(lean_object * o, unsigned tag, unsigned other) {
    lean_internal_set_rc(o, 1);
    o->m_tag      = tag;
    o->m_other    = other;
#ifndef LEAN_MIMALLOC
    // already initialized by `lean_alloc(_small)_object` when using mimalloc
     o->m_cs_sz    = 0;
#endif
}

/* Remark: we don't need a reference counter for objects that are not stored in the heap.
   Thus, we use the area to store the object size for small objects. */
static inline void lean_set_non_heap_header(lean_object * o, size_t sz, unsigned tag, unsigned other) {
    assert(sz > 0);
    assert(sz < (1ull << 16));
    assert(sz == 1 || !lean_is_big_object_tag(tag));
    lean_internal_set_rc(o, 0);
    o->m_tag      = tag;
    o->m_other    = other;
    o->m_cs_sz    = sz;
}

/* `lean_set_non_heap_header` for (potentially) big objects such as arrays and strings. */
static inline void lean_set_non_heap_header_for_big(lean_object * o, unsigned tag, unsigned other) {
    lean_set_non_heap_header(o, 1, tag, other);
}

/* Constructor objects */

static inline unsigned lean_ctor_num_objs(lean_object * o) {
    assert(lean_is_ctor(o));
    return lean_ptr_other(o);
}

static inline lean_object ** lean_ctor_obj_cptr(lean_object * o) {
    assert(lean_is_ctor(o));
    return lean_to_ctor(o)->m_objs;
}

static inline uint8_t * lean_ctor_scalar_cptr(lean_object * o) {
    assert(lean_is_ctor(o));
    return (uint8_t*)(lean_ctor_obj_cptr(o) + lean_ctor_num_objs(o));
}

static inline lean_object * lean_alloc_ctor(unsigned tag, unsigned num_objs, unsigned scalar_sz) {
    assert(tag <= LeanMaxCtorTag && num_objs <= LEAN_MAX_CTOR_NUM_OBJS && scalar_sz <= LEAN_MAX_CTOR_SCALARS_SIZE);
    size_t sz = lean_usize_add_checked(lean_usize_add_checked(sizeof(lean_ctor_object),
        lean_usize_mul_checked(sizeof(void*), num_objs)), scalar_sz);
    /* TSan requires the atomic reference count store in lean_set_st_header. */
#if defined(LEAN_MIMALLOC) && !defined(LEAN_TSAN)
    if (LEAN_LIKELY(sz <= MI_SMALL_SIZE_MAX)) {
        unsigned aligned = lean_align(sz, LEAN_OBJECT_SIZE_DELTA);
        lean_ctor_header header = { (uint16_t)aligned, (uint8_t)num_objs, (uint8_t)tag };
        lean_object * o = lean_alloc_small_ctor(header);
        lean_init_ctor_padding(o, sz, aligned);
        return o;
    }
#endif
    lean_object * o = lean_alloc_ctor_memory(sz);
    lean_set_st_header(o, tag, num_objs);
    return o;
}

/* Keep in sync with EmitC.emitLetDecl's emitAllocCtor. The three arguments are the
   constructor tag, the number of object fields and the number of scalar bytes. */
#define LEAN_FOR_EACH_SPECIALIZED_CTOR(M) \
    M(0, 1, 0) M(1, 1, 0) M(0, 2, 0) M(1, 2, 0) M(5, 2, 8)

#if defined(LEAN_MIMALLOC) && !defined(LEAN_TSAN)
#define LEAN_SPECIALIZE_CTOR(t, n, b) \
    LEAN_EXPORT LEAN_ATTR_MALLOC lean_object * lean_alloc_small_ctor_##t##_##n##_##b(void); \
    static inline lean_object * lean_alloc_ctor_##t##_##n##_##b(void) { \
        lean_object * o = lean_alloc_small_ctor_##t##_##n##_##b(); \
        LEAN_ASSUME(o->m_rc == 1); \
        return o; \
    }
#else
#define LEAN_SPECIALIZE_CTOR(t, n, b) \
    static inline lean_object * lean_alloc_ctor_##t##_##n##_##b(void) { \
        return lean_alloc_ctor(t, n, b); \
    }
#endif

LEAN_FOR_EACH_SPECIALIZED_CTOR(LEAN_SPECIALIZE_CTOR)
#undef LEAN_SPECIALIZE_CTOR

/* Persistent tag-zero constructor containing one boxed byte. */
LEAN_EXPORT lean_obj_res lean_ctor_0_uint8(uint8_t value);

static inline b_lean_obj_res lean_ctor_get(b_lean_obj_arg o, unsigned i) {
    assert(i < lean_ctor_num_objs(o));
    return lean_ctor_obj_cptr(o)[i];
}

static inline void lean_dec_ref_known(lean_object * o, unsigned objs) {
    assert(!lean_is_scalar(o));
    if (lean_is_exclusive(o)) {
        for(unsigned i = 0; i < objs; i++) {
            lean_dec(lean_ctor_get(o, i));
        }
        lean_free_ctor(o);
    } else {
        lean_dec_ref(o);
    }
}

/* The caller holds a separate reference to each marked slot through this
   release. Only a retained temporary needs to take ownership of those slots. */
static inline void lean_dec_ref_borrowed_fields(lean_object * o, unsigned objs, unsigned mask) {
    assert(objs == lean_ctor_num_objs(o) && objs <= 8);
    if (LEAN_LIKELY(lean_is_exclusive(o))) {
        for (unsigned i = 0; i < objs; ++i)
            if (!(mask & (1u << i))) lean_dec(lean_ctor_get(o, i));
        lean_free_ctor(o);
    } else {
        for (unsigned i = 0; i < objs; ++i)
            if (mask & (1u << i)) lean_inc(lean_ctor_get(o, i));
        lean_dec_ref(o);
    }
}

static inline void lean_ctor_set(b_lean_obj_arg o, unsigned i, lean_obj_arg v) {
    assert(i < lean_ctor_num_objs(o));
    lean_ctor_obj_cptr(o)[i] = v;
}

#if defined(LEAN_MIMALLOC) && !defined(LEAN_TSAN)
LEAN_EXPORT lean_obj_res lean_mk_ctor_0_1_0(lean_obj_arg x);
LEAN_EXPORT lean_obj_res lean_mk_ctor_1_1_0(lean_obj_arg x);
LEAN_EXPORT lean_obj_res lean_mk_ctor_0_2_0(lean_obj_arg x, lean_obj_arg y);
LEAN_EXPORT lean_obj_res lean_mk_ctor_1_2_0(lean_obj_arg x, lean_obj_arg y);
#else
static inline lean_obj_res lean_mk_ctor_0_1_0(lean_obj_arg x) {
    lean_object * o = lean_alloc_ctor_0_1_0();
    lean_ctor_set(o, 0, x);
    return o;
}
static inline lean_obj_res lean_mk_ctor_1_1_0(lean_obj_arg x) {
    lean_object * o = lean_alloc_ctor_1_1_0();
    lean_ctor_set(o, 0, x);
    return o;
}
static inline lean_obj_res lean_mk_ctor_0_2_0(lean_obj_arg x, lean_obj_arg y) {
    lean_object * o = lean_alloc_ctor_0_2_0();
    lean_ctor_set(o, 0, x);
    lean_ctor_set(o, 1, y);
    return o;
}
static inline lean_obj_res lean_mk_ctor_1_2_0(lean_obj_arg x, lean_obj_arg y) {
    lean_object * o = lean_alloc_ctor_1_2_0();
    lean_ctor_set(o, 0, x);
    lean_ctor_set(o, 1, y);
    return o;
}
#endif

static inline void lean_ctor_set_tag(b_lean_obj_arg o, uint8_t new_tag) {
    assert(new_tag <= LeanMaxCtorTag);
    o->m_tag = new_tag;
}

static inline void lean_ctor_release(b_lean_obj_arg o, unsigned i) {
    assert(i < lean_ctor_num_objs(o));
    lean_object ** objs = lean_ctor_obj_cptr(o);
    lean_dec(objs[i]);
    // Note: This assignment is crucial. `lean_ctor_release` is called when we are preparing a
    // `reset` for a unique object. However, in some control paths the object might not be able to
    // be reused. In these paths we just call `dec` on the object. In this situation not having this
    // write would cause a use-after free as we would try to `lean_dec(objs[i])` again.
    objs[i] = lean_box(0);
}

static inline size_t lean_ctor_get_usize(b_lean_obj_arg o, unsigned i) {
    assert(i >= lean_ctor_num_objs(o));
    return *((size_t*)(lean_ctor_obj_cptr(o) + i));
}

static inline uint8_t lean_ctor_get_uint8(b_lean_obj_arg o, unsigned offset) {
    assert(offset >= lean_ctor_num_objs(o) * sizeof(void*));
    return *((uint8_t*)((uint8_t*)(lean_ctor_obj_cptr(o)) + offset));
}

static inline uint16_t lean_ctor_get_uint16(b_lean_obj_arg o, unsigned offset) {
    assert(offset >= lean_ctor_num_objs(o) * sizeof(void*));
    return *((uint16_t*)((uint8_t*)(lean_ctor_obj_cptr(o)) + offset));
}

static inline uint32_t lean_ctor_get_uint32(b_lean_obj_arg o, unsigned offset) {
    assert(offset >= lean_ctor_num_objs(o) * sizeof(void*));
    return *((uint32_t*)((uint8_t*)(lean_ctor_obj_cptr(o)) + offset));
}

static inline uint64_t lean_ctor_get_uint64(b_lean_obj_arg o, unsigned offset) {
    assert(offset >= lean_ctor_num_objs(o) * sizeof(void*));
    return *((uint64_t*)((uint8_t*)(lean_ctor_obj_cptr(o)) + offset));
}

static inline double lean_ctor_get_float(b_lean_obj_arg o, unsigned offset) {
    assert(offset >= lean_ctor_num_objs(o) * sizeof(void*));
    return *((double*)((uint8_t*)(lean_ctor_obj_cptr(o)) + offset));
}

static inline float lean_ctor_get_float32(b_lean_obj_arg o, unsigned offset) {
    assert(offset >= lean_ctor_num_objs(o) * sizeof(void*));
    return *((float*)((uint8_t*)(lean_ctor_obj_cptr(o)) + offset));
}

static inline void lean_ctor_set_usize(b_lean_obj_arg o, unsigned i, size_t v) {
    assert(i >= lean_ctor_num_objs(o));
    *((size_t*)(lean_ctor_obj_cptr(o) + i)) = v;
}

static inline void lean_copy_scalar_bytes(uint8_t * to, uint8_t const * from, unsigned n) {
#if defined(__GNUC__) || defined(__clang__)
    __builtin_memcpy(to, from, n);
#else
    for (unsigned i = 0; i < n; ++i) to[i] = from[i];
#endif
}

static inline void lean_ctor_copy_scalars(lean_object * dst, b_lean_obj_arg src, unsigned off, unsigned n) {
    assert(src != dst);
    assert(off >= lean_ctor_num_objs(src) * sizeof(void*) && off >= lean_ctor_num_objs(dst) * sizeof(void*));
    uint8_t * to = (uint8_t *)lean_ctor_obj_cptr(dst) + off;
    uint8_t const * from = (uint8_t const *)lean_ctor_obj_cptr(src) + off;
    lean_copy_scalar_bytes(to, from, n);
}

static inline void lean_ctor_set_uint8(b_lean_obj_arg o, unsigned offset, uint8_t v) {
    assert(offset >= lean_ctor_num_objs(o) * sizeof(void*));
    *((uint8_t*)((uint8_t*)(lean_ctor_obj_cptr(o)) + offset)) = v;
}

static inline void lean_ctor_set_uint16(b_lean_obj_arg o, unsigned offset, uint16_t v) {
    assert(offset >= lean_ctor_num_objs(o) * sizeof(void*));
    *((uint16_t*)((uint8_t*)(lean_ctor_obj_cptr(o)) + offset)) = v;
}

static inline void lean_ctor_set_uint32(b_lean_obj_arg o, unsigned offset, uint32_t v) {
    assert(offset >= lean_ctor_num_objs(o) * sizeof(void*));
    *((uint32_t*)((uint8_t*)(lean_ctor_obj_cptr(o)) + offset)) = v;
}

static inline void lean_ctor_set_uint64(b_lean_obj_arg o, unsigned offset, uint64_t v) {
    assert(offset >= lean_ctor_num_objs(o) * sizeof(void*));
    *((uint64_t*)((uint8_t*)(lean_ctor_obj_cptr(o)) + offset)) = v;
}

static inline void lean_ctor_set_float(b_lean_obj_arg o, unsigned offset, double v) {
    assert(offset >= lean_ctor_num_objs(o) * sizeof(void*));
    *((double*)((uint8_t*)(lean_ctor_obj_cptr(o)) + offset)) = v;
}

static inline void lean_ctor_set_float32(b_lean_obj_arg o, unsigned offset, float v) {
    assert(offset >= lean_ctor_num_objs(o) * sizeof(void*));
    *((float*)((uint8_t*)(lean_ctor_obj_cptr(o)) + offset)) = v;
}

/* Closures */

static inline void * lean_closure_fun(lean_object * o) { return lean_to_closure(o)->m_fun; }
static inline unsigned lean_closure_arity(lean_object * o) { return lean_to_closure(o)->m_arity; }
static inline unsigned lean_closure_num_fixed(lean_object * o) { return lean_to_closure(o)->m_num_fixed; }
static inline lean_object ** lean_closure_arg_cptr(lean_object * o) { return lean_to_closure(o)->m_objs; }
static inline lean_obj_res lean_alloc_closure(void * fun, unsigned arity, unsigned num_fixed) {
    assert(arity > 0);
    assert(num_fixed < arity);
    lean_closure_object * o = (lean_closure_object*)lean_alloc_object(lean_usize_add_checked(sizeof(lean_closure_object), lean_usize_mul_checked(sizeof(void*), num_fixed)));
    lean_set_st_header((lean_object*)o, LeanClosure, 0);
    o->m_fun = fun;
    o->m_arity = arity;
    o->m_num_fixed = num_fixed;
    return (lean_object*)o;
}
static inline b_lean_obj_res lean_closure_get(b_lean_obj_arg o, unsigned i) {
    assert(i < lean_closure_num_fixed(o));
    return lean_to_closure(o)->m_objs[i];
}
static inline void lean_closure_set(u_lean_obj_arg o, unsigned i, lean_obj_arg a) {
    assert(i < lean_closure_num_fixed(o));
    lean_to_closure(o)->m_objs[i] = a;
}
static inline size_t lean_closure_byte_size(lean_object * o) {
    return sizeof(lean_closure_object) + sizeof(void*)*lean_closure_num_fixed(o);
}

static inline size_t lean_closure_data_byte_size(lean_object * o) {
    // Matches for closures.
    return lean_closure_byte_size(o);
}

LEAN_EXPORT lean_object* lean_apply_1(lean_object* f, lean_object* a1);
LEAN_EXPORT lean_object* lean_apply_2(lean_object* f, lean_object* a1, lean_object* a2);
LEAN_EXPORT lean_object* lean_apply_3(lean_object* f, lean_object* a1, lean_object* a2, lean_object* a3);
LEAN_EXPORT lean_object* lean_apply_4(lean_object* f, lean_object* a1, lean_object* a2, lean_object* a3, lean_object* a4);
LEAN_EXPORT lean_object* lean_apply_5(lean_object* f, lean_object* a1, lean_object* a2, lean_object* a3, lean_object* a4, lean_object* a5);
LEAN_EXPORT lean_object* lean_apply_6(lean_object* f, lean_object* a1, lean_object* a2, lean_object* a3, lean_object* a4, lean_object* a5, lean_object* a6);
LEAN_EXPORT lean_object* lean_apply_7(lean_object* f, lean_object* a1, lean_object* a2, lean_object* a3, lean_object* a4, lean_object* a5, lean_object* a6, lean_object* a7);
LEAN_EXPORT lean_object* lean_apply_8(lean_object* f, lean_object* a1, lean_object* a2, lean_object* a3, lean_object* a4, lean_object* a5, lean_object* a6, lean_object* a7, lean_object* a8);
LEAN_EXPORT lean_object* lean_apply_9(lean_object* f, lean_object* a1, lean_object* a2, lean_object* a3, lean_object* a4, lean_object* a5, lean_object* a6, lean_object* a7, lean_object* a8, lean_object* a9);
LEAN_EXPORT lean_object* lean_apply_10(lean_object* f, lean_object* a1, lean_object* a2, lean_object* a3, lean_object* a4, lean_object* a5, lean_object* a6, lean_object* a7, lean_object* a8, lean_object* a9, lean_object* a10);
LEAN_EXPORT lean_object* lean_apply_11(lean_object* f, lean_object* a1, lean_object* a2, lean_object* a3, lean_object* a4, lean_object* a5, lean_object* a6, lean_object* a7, lean_object* a8, lean_object* a9, lean_object* a10, lean_object* a11);
LEAN_EXPORT lean_object* lean_apply_12(lean_object* f, lean_object* a1, lean_object* a2, lean_object* a3, lean_object* a4, lean_object* a5, lean_object* a6, lean_object* a7, lean_object* a8, lean_object* a9, lean_object* a10, lean_object* a11, lean_object* a12);
LEAN_EXPORT lean_object* lean_apply_13(lean_object* f, lean_object* a1, lean_object* a2, lean_object* a3, lean_object* a4, lean_object* a5, lean_object* a6, lean_object* a7, lean_object* a8, lean_object* a9, lean_object* a10, lean_object* a11, lean_object* a12, lean_object* a13);
LEAN_EXPORT lean_object* lean_apply_14(lean_object* f, lean_object* a1, lean_object* a2, lean_object* a3, lean_object* a4, lean_object* a5, lean_object* a6, lean_object* a7, lean_object* a8, lean_object* a9, lean_object* a10, lean_object* a11, lean_object* a12, lean_object* a13, lean_object* a14);
LEAN_EXPORT lean_object* lean_apply_15(lean_object* f, lean_object* a1, lean_object* a2, lean_object* a3, lean_object* a4, lean_object* a5, lean_object* a6, lean_object* a7, lean_object* a8, lean_object* a9, lean_object* a10, lean_object* a11, lean_object* a12, lean_object* a13, lean_object* a14, lean_object* a15);
LEAN_EXPORT lean_object* lean_apply_16(lean_object* f, lean_object* a1, lean_object* a2, lean_object* a3, lean_object* a4, lean_object* a5, lean_object* a6, lean_object* a7, lean_object* a8, lean_object* a9, lean_object* a10, lean_object* a11, lean_object* a12, lean_object* a13, lean_object* a14, lean_object* a15, lean_object* a16);
LEAN_EXPORT lean_object* lean_apply_n(lean_object* f, unsigned n, lean_object** args);
/* Pre: n > 16 */
LEAN_EXPORT lean_object* lean_apply_m(lean_object* f, unsigned n, lean_object** args);

/* Arrays of objects (low level API) */
static inline lean_obj_res lean_alloc_array(size_t size, size_t capacity) {
    lean_array_object * o = (lean_array_object*)lean_alloc_object(lean_usize_add_checked(sizeof(lean_array_object), lean_usize_mul_checked(sizeof(void*), capacity)));
    lean_set_st_header((lean_object*)o, LeanArray, 0);
    o->m_size = size;
    o->m_capacity = capacity;
    return (lean_object*)o;
}
static inline size_t lean_array_size(b_lean_obj_arg o) { return lean_to_array(o)->m_size; }
static inline size_t lean_array_capacity(b_lean_obj_arg o) { return lean_to_array(o)->m_capacity; }
static inline size_t lean_array_byte_size(lean_object * o) {
    return sizeof(lean_array_object) + sizeof(void*)*lean_array_capacity(o);
}
static inline size_t lean_array_data_byte_size(lean_object * o) {
    return sizeof(lean_array_object) + sizeof(void*)*lean_array_size(o);
}
static inline lean_object ** lean_array_cptr(lean_object * o) { return lean_to_array(o)->m_data; }
static inline void lean_array_set_size(u_lean_obj_arg o, size_t sz) {
    assert(lean_is_array(o));
    assert(lean_is_exclusive(o));
    assert(sz <= lean_array_capacity(o));
    lean_to_array(o)->m_size = sz;
}
static inline b_lean_obj_res lean_array_get_core(b_lean_obj_arg o, size_t i) {
    assert(i < lean_array_size(o));
    return lean_to_array(o)->m_data[i];
}
static inline void lean_array_set_core(u_lean_obj_arg o, size_t i, lean_obj_arg v) {
    /* Remark: we use this procedure to update non shared arrays in the heap,
       and when copying objects to compact region at compact.cpp */
    assert(!lean_has_rc(o) || lean_is_exclusive(o));
    assert(i < lean_array_size(o));
    lean_to_array(o)->m_data[i] = v;
}
static inline bool lean_array_is_marked_linear(b_lean_obj_arg o) {
    assert(lean_is_array(o));
    return lean_is_marked_linear_core(o);
}
static inline void lean_array_mark_linear_core(u_lean_obj_arg o) {
    assert(lean_is_array(o));
    lean_mark_linear_core(o);
}

LEAN_EXPORT lean_object * lean_array_mk(lean_obj_arg l);
LEAN_EXPORT lean_object * lean_array_to_list(lean_obj_arg a);

/* Arrays of objects (high level API) */

static inline lean_object * lean_array_sz(lean_obj_arg a) {
    lean_object * r = lean_box(lean_array_size(a));
    lean_dec(a);
    return r;
}

static inline lean_object * lean_array_get_size(b_lean_obj_arg a) {
    return lean_box(lean_array_size(a));
}

static inline lean_object * lean_mk_empty_array() {
    return lean_alloc_array(0, 0);
}

static inline lean_object * lean_mk_empty_array_with_capacity(b_lean_obj_arg capacity) {
    if (!lean_is_scalar(capacity)) lean_internal_panic_out_of_memory();
    return lean_alloc_array(0, lean_unbox(capacity));
}

static inline lean_object * lean_array_uget(b_lean_obj_arg a, size_t i) {
    lean_object * r = lean_array_get_core(a, i); lean_inc(r);
    return r;
}

static inline b_lean_obj_res lean_array_uget_borrowed(b_lean_obj_arg a, size_t i) {
    return lean_array_get_core(a, i);
}

/* The index is strictly below an array size or a string byte size.
   Since the size fits in a scalar Nat, so do the index and its successor. */
static inline size_t lean_unbox_bounded_idx(b_lean_obj_arg i) {
    assert(lean_is_scalar(i));
    /* Lean erases the proof that the index is in bounds. These assumptions let
       the C compiler use two consequences of that proof after inlining.
       For example, the partition loop in Array.qpartition reads as[k] and
       then recurs with k + 1.

       The scalar tag tells the compiler that lean_dec(k) is a no-op and that
       lean_nat_add can skip the case where k is a big Nat. The tag alone still
       allows k == LEAN_MAX_SMALL_NAT. Since k < as.size <= LEAN_MAX_SMALL_NAT,
       the compiler can also eliminate the overflow path for k + 1. */
    LEAN_ASSUME(((size_t)i & 1) == 1);
    size_t idx = lean_unbox(i);
    assert(idx < LEAN_MAX_SMALL_NAT);
    LEAN_ASSUME(idx < LEAN_MAX_SMALL_NAT);
    return idx;
}

static inline lean_obj_res lean_array_fget(b_lean_obj_arg a, b_lean_obj_arg i) {
    return lean_array_uget(a, lean_unbox_bounded_idx(i));
}

static inline lean_obj_res lean_array_fget_borrowed(b_lean_obj_arg a, b_lean_obj_arg i) {
    return lean_array_get_core(a, lean_unbox_bounded_idx(i));
}

LEAN_EXPORT lean_obj_res lean_array_get_panic(lean_obj_arg def_val);

static inline lean_object * lean_array_get(b_lean_obj_arg def_val, b_lean_obj_arg a, b_lean_obj_arg i) {
    if (lean_is_scalar(i)) {
        size_t idx = lean_unbox(i);
        if (idx < lean_array_size(a)) {
            return lean_array_uget(a, idx);
        }
    }
    /* Recall that if `i` is not a scalar, then it must be out of bounds because
       i > LEAN_MAX_SMALL_NAT == MAX_UNSIGNED >> 1
       but each array entry is 8 bytes in 64-bit machines and 4 in 32-bit ones.
       In both cases, we would be out-of-memory. */
    lean_inc(def_val);
    return lean_array_get_panic(def_val);
}

LEAN_EXPORT lean_obj_res lean_array_get_borrowed_panic(b_lean_obj_arg def_val);

static inline lean_object * lean_array_get_borrowed(b_lean_obj_arg def_val, b_lean_obj_arg a, b_lean_obj_arg i) {
    if (lean_is_scalar(i)) {
        size_t idx = lean_unbox(i);
        if (idx < lean_array_size(a)) {
            return lean_array_get_core(a, idx);
        }
    }
    /* Recall that if `i` is not a scalar, then it must be out of bounds because
       i > LEAN_MAX_SMALL_NAT == MAX_UNSIGNED >> 1
       but each array entry is 8 bytes in 64-bit machines and 4 in 32-bit ones.
       In both cases, we would be out-of-memory. */
    return lean_array_get_borrowed_panic(def_val);
}

LEAN_EXPORT lean_obj_res lean_copy_expand_array(lean_obj_arg a, bool expand);
// Equivalent to `lean_copy_expand_array` but used as a gadget to spot `Array` non-linearities in
// profiles. Panics if `a` is marked linear.
LEAN_EXPORT lean_obj_res lean_copy_expand_array_nonlinear(lean_obj_arg a, bool expand);

static inline lean_obj_res lean_ensure_exclusive_array(lean_obj_arg a) {
    if (lean_is_exclusive(a)) return a;
    return lean_copy_expand_array_nonlinear(a, false);
}

static inline lean_obj_res lean_array_mark_linear(lean_obj_arg a) {
    lean_object * r = lean_ensure_exclusive_array(a);
    lean_array_mark_linear_core(r);
    return r;
}

static inline lean_obj_res lean_array_propagate_mark(b_lean_obj_arg src, lean_obj_arg dst) {
    if (!lean_array_is_marked_linear(src)) return dst;
    return lean_array_mark_linear(dst);
}

static inline lean_obj_res lean_array_uset_exclusive(u_lean_obj_arg a, size_t i, lean_obj_arg v) {
    assert(lean_is_exclusive(a));
    lean_object ** it = lean_array_cptr(a) + i;
    lean_dec(*it);
    *it = v;
    return a;
}

static inline lean_obj_res lean_array_fset_exclusive(u_lean_obj_arg a, b_lean_obj_arg i, lean_obj_arg v) {
    return lean_array_uset_exclusive(a, lean_unbox_bounded_idx(i), v);
}

static inline lean_object * lean_array_uset(lean_obj_arg a, size_t i, lean_obj_arg v) {
    return lean_array_uset_exclusive(lean_ensure_exclusive_array(a), i, v);
}

static inline lean_object * lean_array_fset(lean_obj_arg a, b_lean_obj_arg i, lean_obj_arg v) {
    return lean_array_uset(a, lean_unbox_bounded_idx(i), v);
}

/* CoalesceRC transfers the old slot's reference to a preceding borrowed read. */
static inline lean_obj_res lean_array_uset_exclusive_no_dec(u_lean_obj_arg a, size_t i, lean_obj_arg v) {
    assert(lean_is_exclusive(a));
    lean_array_set_core(a, i, v);
    return a;
}

static inline lean_obj_res lean_array_fset_exclusive_no_dec(u_lean_obj_arg a, b_lean_obj_arg i, lean_obj_arg v) {
    return lean_array_uset_exclusive_no_dec(a, lean_unbox_bounded_idx(i), v);
}

LEAN_EXPORT lean_obj_res lean_array_set_panic(lean_obj_arg a, lean_obj_arg v);

static inline lean_object * lean_array_set(lean_obj_arg a, b_lean_obj_arg i, lean_obj_arg v) {
    if (lean_is_scalar(i)) {
        size_t idx = lean_unbox(i);
        if (idx < lean_array_size(a))
            return lean_array_uset(a, idx, v);
    }
    return lean_array_set_panic(a, v);
}

static inline lean_object * lean_array_pop(lean_obj_arg a) {
    lean_object * r  = lean_ensure_exclusive_array(a);
    size_t sz = lean_to_array(r)->m_size;
    lean_object ** last;
    if (sz == 0) return r;
    sz--;
    last = lean_array_cptr(r) + sz;
    lean_to_array(r)->m_size = sz;
    lean_dec(*last);
    return r;
}

static inline lean_object * lean_array_uswap(lean_obj_arg a, size_t i, size_t j) {
    lean_object * r   = lean_ensure_exclusive_array(a);
    lean_object ** it = lean_array_cptr(r);
    lean_object * v1  = it[i];
    it[i]        = it[j];
    it[j]        = v1;
    return r;
}

static inline lean_object * lean_array_fswap(lean_obj_arg a, b_lean_obj_arg i, b_lean_obj_arg j) {
    return lean_array_uswap(a, lean_unbox_bounded_idx(i), lean_unbox_bounded_idx(j));
}

static inline lean_object * lean_array_swap(lean_obj_arg a, b_lean_obj_arg i, b_lean_obj_arg j) {
    if (!lean_is_scalar(i) || !lean_is_scalar(j)) return a;
    size_t ui = lean_unbox(i);
    size_t uj = lean_unbox(j);
    size_t sz = lean_to_array(a)->m_size;
    if (ui >= sz || uj >= sz) return a;
    return lean_array_uswap(a, ui, uj);
}

LEAN_EXPORT lean_object * lean_array_push(lean_obj_arg a, lean_obj_arg v);

static inline lean_obj_res lean_array_push_exclusive(u_lean_obj_arg a, lean_obj_arg v) {
    assert(lean_is_exclusive(a));
    size_t sz = lean_array_size(a);
    if (sz == lean_array_capacity(a)) a = lean_copy_expand_array(a, true);
    lean_array_cptr(a)[sz] = v;
    lean_array_set_size(a, sz + 1);
    return a;
}

static inline lean_obj_res lean_array_push_inline(lean_obj_arg a, lean_obj_arg v) {
    if (LEAN_LIKELY(lean_is_exclusive(a))) return lean_array_push_exclusive(a, v);
    return lean_array_push(a, v);
}

LEAN_EXPORT lean_object * lean_mk_array(lean_obj_arg n, lean_obj_arg v);

/* Array of scalars */

static inline bool lean_alloc_sarray_would_overflow(unsigned elem_size, size_t capacity) {
    if (lean_usize_mul_would_overflow(elem_size, capacity)) {
        return true;
    }
    if (lean_usize_add_would_overflow(sizeof(lean_sarray_object), elem_size * capacity)) {
        return true;
    }
    return false;
}

static inline lean_obj_res lean_alloc_sarray(unsigned elem_size, size_t size, size_t capacity) {
    if (LEAN_UNLIKELY(elem_size >= LEAN_LINEAR_MARK_MASK))
        lean_internal_panic("scalar array element size is larger than 2^7");
    lean_sarray_object * o = (lean_sarray_object*)lean_alloc_object(lean_usize_add_checked(sizeof(lean_sarray_object), lean_usize_mul_checked(elem_size, capacity)));
    lean_set_st_header((lean_object*)o, LeanScalarArray, elem_size);
    o->m_size = size;
    o->m_capacity = capacity;
    return (lean_object*)o;
}
static inline unsigned lean_sarray_elem_size(lean_object * o) {
    assert(lean_is_sarray(o));
    return lean_ptr_other(o) & ~LEAN_LINEAR_MARK_MASK;
}
static inline size_t lean_sarray_capacity(lean_object * o) { return lean_to_sarray(o)->m_capacity; }
static inline size_t lean_sarray_byte_size(lean_object * o) {
    return sizeof(lean_sarray_object) + lean_sarray_elem_size(o)*lean_sarray_capacity(o);
}
static inline size_t lean_sarray_size(b_lean_obj_arg o) { return lean_to_sarray(o)->m_size; }
static inline size_t lean_sarray_data_byte_size(lean_object * o) {
    return sizeof(lean_sarray_object) + lean_sarray_elem_size(o)*lean_sarray_size(o);
}
static inline void lean_sarray_set_size(u_lean_obj_arg o, size_t sz) {
    assert(lean_is_exclusive(o));
    assert(sz <= lean_sarray_capacity(o));
    lean_to_sarray(o)->m_size = sz;
}
static inline uint8_t* lean_sarray_cptr(lean_object * o) { return lean_to_sarray(o)->m_data; }
static inline bool lean_sarray_is_marked_linear(b_lean_obj_arg o) {
    assert(lean_is_sarray(o));
    return lean_is_marked_linear_core(o);
}
static inline void lean_sarray_mark_linear_core(u_lean_obj_arg o) {
    assert(lean_is_sarray(o));
    lean_mark_linear_core(o);
}

LEAN_EXPORT lean_obj_res lean_copy_sarray(lean_obj_arg a, size_t cap);
// Equivalent to `lean_copy_sarray` but used as a gadget to spot scalar array non-linearities in
// profiles. Panics if `a` is marked linear.
LEAN_EXPORT lean_obj_res lean_copy_sarray_nonlinear(lean_obj_arg a, size_t cap);

static inline lean_obj_res lean_sarray_ensure_exclusive(lean_obj_arg a) {
    if (lean_is_exclusive(a)) return a;
    lean_object * r = lean_copy_sarray_nonlinear(a, lean_sarray_capacity(a));
    /* Lets compilers hoist the exclusivity check of a loop's updates out of the loop. */
    LEAN_ASSUME(r->m_rc == 1);
    return r;
}

static inline lean_obj_res lean_sarray_mark_linear(lean_obj_arg a) {
    lean_object * r = lean_sarray_ensure_exclusive(a);
    lean_sarray_mark_linear_core(r);
    return r;
}

static inline lean_obj_res lean_sarray_propagate_mark(b_lean_obj_arg src, lean_obj_arg dst) {
    if (!lean_sarray_is_marked_linear(src)) return dst;
    return lean_sarray_mark_linear(dst);
}

LEAN_EXPORT bool lean_sarray_eq_cold(b_lean_obj_arg a1, b_lean_obj_arg a2);
static inline bool lean_sarray_eq(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    assert(lean_sarray_elem_size(a1) == lean_sarray_elem_size(a2));
    return a1 == a2 || (lean_sarray_size(a1) == lean_sarray_size(a2) && lean_sarray_eq_cold(a1, a2));
}
static inline uint8_t lean_sarray_dec_eq(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_sarray_eq(a1, a2); }

/* Remark: expand sarray API after we add better support in the compiler */

/* ByteArray (special case of Array of Scalars) */

LEAN_EXPORT lean_obj_res lean_byte_array_mk(lean_obj_arg a);
LEAN_EXPORT lean_obj_res lean_byte_array_data(lean_obj_arg a);
LEAN_EXPORT uint64_t lean_byte_array_hash(b_lean_obj_arg a);

static inline lean_obj_res lean_mk_empty_byte_array(b_lean_obj_arg capacity) {
    if (!lean_is_scalar(capacity)) lean_internal_panic_out_of_memory();
    return lean_alloc_sarray(1, 0, lean_unbox(capacity));
}

static inline lean_obj_res lean_byte_array_size(b_lean_obj_arg a) {
    return lean_box(lean_sarray_size(a));
}
static inline uint8_t lean_byte_array_uget(b_lean_obj_arg a, size_t i) {
    assert(i < lean_sarray_size(a));
    return lean_sarray_cptr(a)[i];
}

LEAN_EXPORT uint8_t lean_byte_array_get_panic(void);

static inline uint8_t lean_byte_array_get(b_lean_obj_arg a, b_lean_obj_arg i) {
    if (lean_is_scalar(i)) {
        size_t idx = lean_unbox(i);
        if (idx < lean_sarray_size(a)) {
            return lean_byte_array_uget(a, idx);
        }
    }
    /* See lean_array_get */
    return lean_byte_array_get_panic();
}
/* Byte array with the first `sz` bytes of `s`; used for byte array literals. */
LEAN_EXPORT lean_obj_res lean_mk_byte_array_unchecked(char const * s, size_t sz);
static inline lean_obj_res lean_byte_array_get_as_nat(b_lean_obj_arg a, b_lean_obj_arg i) {
    return lean_box(lean_byte_array_get(a, i));
}
static inline uint8_t lean_byte_array_fget(b_lean_obj_arg a, b_lean_obj_arg i) {
    return lean_byte_array_uget(a, lean_unbox(i));
}

LEAN_EXPORT lean_obj_res lean_byte_array_push(lean_obj_arg a, uint8_t b);
LEAN_EXPORT lean_obj_res lean_byte_array_replicate(b_lean_obj_arg n, uint8_t v);

static inline lean_obj_res lean_byte_array_shrink(lean_obj_arg a, b_lean_obj_arg n) {
    if (!lean_is_scalar(n) || lean_unbox(n) >= lean_sarray_size(a)) return a;
    lean_obj_res r = lean_sarray_ensure_exclusive(a);
    lean_sarray_set_size(r, lean_unbox(n));
    return r;
}

static inline lean_object * lean_byte_array_uset(lean_obj_arg a, size_t i, uint8_t v) {
    lean_obj_res r = lean_sarray_ensure_exclusive(a);
    uint8_t * it = lean_sarray_cptr(r) + i;
    *it = v;
    return r;
}

LEAN_EXPORT lean_obj_res lean_byte_array_set_panic(lean_obj_arg a);

#if defined(__GNUC__) || defined(__clang__)
/* Unlike byte-wise or `memcpy` stores, stores through this type cannot alias an object header's
   `m_rc` under type-based alias analysis, which lets compilers hoist the exclusivity check of
   `lean_byte_array_uset_uint64_le` out of loops, such as those of big number arithmetic. It must be
   the only type that `ByteArray` contents are stored through: compilers may reorder overlapping
   stores through different types. */
typedef struct __attribute__((packed)) { uint64_t m_val; } lean_unaligned_uint64;
#endif

static inline uint32_t lean_byte_array_uget_uint32_le(b_lean_obj_arg a, size_t i) {
    assert(i + 4 <= lean_sarray_size(a));
    uint8_t const * p = lean_sarray_cptr(a) + i;
#if defined(__GNUC__) || defined(__clang__)
#if __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error `lean_byte_array_uget_uint32_le` assumes a little-endian platform
#endif
    uint32_t v;
    __builtin_memcpy(&v, p, sizeof(v));
    return v;
#else
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
#endif
}

static inline lean_obj_res lean_byte_array_uset_uint32_le(lean_obj_arg a, size_t i, uint32_t v) {
    assert(i + 4 <= lean_sarray_size(a));
    lean_obj_res r = lean_sarray_ensure_exclusive(a);
    uint8_t * p = lean_sarray_cptr(r) + i;
#if defined(__GNUC__) || defined(__clang__)
#if __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error `lean_byte_array_uset_uint32_le` assumes a little-endian platform
#endif
    __builtin_memcpy(p, &v, sizeof(v));
#else
    p[0] = (uint8_t)v;
    p[1] = (uint8_t)(v >> 8);
    p[2] = (uint8_t)(v >> 16);
    p[3] = (uint8_t)(v >> 24);
#endif
    return r;
}

static inline uint16_t lean_byte_array_uget_uint16_le(b_lean_obj_arg a, size_t i) {
    assert(i + 2 <= lean_sarray_size(a));
    uint8_t const * p = lean_sarray_cptr(a) + i;
#if defined(__GNUC__) || defined(__clang__)
#if __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error `lean_byte_array_uget_uint16_le` assumes a little-endian platform
#endif
    uint16_t v;
    __builtin_memcpy(&v, p, sizeof(v));
    return v;
#else
    return (uint16_t)(p[0] | (p[1] << 8));
#endif
}

static inline lean_obj_res lean_byte_array_uset_uint16_le(lean_obj_arg a, size_t i, uint16_t v) {
    assert(i + 2 <= lean_sarray_size(a));
    lean_obj_res r = lean_sarray_ensure_exclusive(a);
    uint8_t * p = lean_sarray_cptr(r) + i;
#if defined(__GNUC__) || defined(__clang__)
#if __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error `lean_byte_array_uset_uint16_le` assumes a little-endian platform
#endif
    __builtin_memcpy(p, &v, sizeof(v));
#else
    p[0] = (uint8_t)v;
    p[1] = (uint8_t)(v >> 8);
#endif
    return r;
}

static inline uint64_t lean_byte_array_uget_uint64_le(b_lean_obj_arg a, size_t i) {
    assert(i + 8 <= lean_sarray_size(a));
    uint8_t const * p = lean_sarray_cptr(a) + i;
#if defined(__GNUC__) || defined(__clang__)
#if __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error `lean_byte_array_uget_uint64_le` assumes a little-endian platform
#endif
    uint64_t v;
    __builtin_memcpy(&v, p, sizeof(v));
    return v;
#else
    return (uint64_t)p[0] | ((uint64_t)p[1] << 8) | ((uint64_t)p[2] << 16) | ((uint64_t)p[3] << 24) |
        ((uint64_t)p[4] << 32) | ((uint64_t)p[5] << 40) | ((uint64_t)p[6] << 48) | ((uint64_t)p[7] << 56);
#endif
}

static inline lean_obj_res lean_byte_array_uset_uint64_le(lean_obj_arg a, size_t i, uint64_t v) {
    assert(i + 8 <= lean_sarray_size(a));
    lean_obj_res r = lean_sarray_ensure_exclusive(a);
    uint8_t * p = lean_sarray_cptr(r) + i;
#if defined(__GNUC__) || defined(__clang__)
#if __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error `lean_byte_array_uset_uint64_le` assumes a little-endian platform
#endif
    ((lean_unaligned_uint64 *)p)->m_val = v;
#else
    p[0] = (uint8_t)v;
    p[1] = (uint8_t)(v >> 8);
    p[2] = (uint8_t)(v >> 16);
    p[3] = (uint8_t)(v >> 24);
    p[4] = (uint8_t)(v >> 32);
    p[5] = (uint8_t)(v >> 40);
    p[6] = (uint8_t)(v >> 48);
    p[7] = (uint8_t)(v >> 56);
#endif
    return r;
}

/* Big-endian accesses byte-swap the little-endian ones, so that `ByteArray` contents are still only
   stored through `lean_unaligned_uint64` or `memcpy`. */
static inline uint16_t lean_byte_array_uget_uint16_be(b_lean_obj_arg a, size_t i) {
#if defined(__GNUC__) || defined(__clang__)
    return __builtin_bswap16(lean_byte_array_uget_uint16_le(a, i));
#else
    assert(i + 2 <= lean_sarray_size(a));
    uint8_t const * p = lean_sarray_cptr(a) + i;
    return (uint16_t)((p[0] << 8) | p[1]);
#endif
}

static inline lean_obj_res lean_byte_array_uset_uint16_be(lean_obj_arg a, size_t i, uint16_t v) {
#if defined(__GNUC__) || defined(__clang__)
    return lean_byte_array_uset_uint16_le(a, i, __builtin_bswap16(v));
#else
    assert(i + 2 <= lean_sarray_size(a));
    lean_obj_res r = lean_sarray_ensure_exclusive(a);
    uint8_t * p = lean_sarray_cptr(r) + i;
    p[0] = (uint8_t)(v >> 8);
    p[1] = (uint8_t)v;
    return r;
#endif
}

static inline uint32_t lean_byte_array_uget_uint32_be(b_lean_obj_arg a, size_t i) {
#if defined(__GNUC__) || defined(__clang__)
    return __builtin_bswap32(lean_byte_array_uget_uint32_le(a, i));
#else
    assert(i + 4 <= lean_sarray_size(a));
    uint8_t const * p = lean_sarray_cptr(a) + i;
    return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) | ((uint32_t)p[2] << 8) | (uint32_t)p[3];
#endif
}

static inline lean_obj_res lean_byte_array_uset_uint32_be(lean_obj_arg a, size_t i, uint32_t v) {
#if defined(__GNUC__) || defined(__clang__)
    return lean_byte_array_uset_uint32_le(a, i, __builtin_bswap32(v));
#else
    assert(i + 4 <= lean_sarray_size(a));
    lean_obj_res r = lean_sarray_ensure_exclusive(a);
    uint8_t * p = lean_sarray_cptr(r) + i;
    p[0] = (uint8_t)(v >> 24);
    p[1] = (uint8_t)(v >> 16);
    p[2] = (uint8_t)(v >> 8);
    p[3] = (uint8_t)v;
    return r;
#endif
}

static inline uint64_t lean_byte_array_uget_uint64_be(b_lean_obj_arg a, size_t i) {
#if defined(__GNUC__) || defined(__clang__)
    return __builtin_bswap64(lean_byte_array_uget_uint64_le(a, i));
#else
    assert(i + 8 <= lean_sarray_size(a));
    uint8_t const * p = lean_sarray_cptr(a) + i;
    return ((uint64_t)p[0] << 56) | ((uint64_t)p[1] << 48) | ((uint64_t)p[2] << 40) | ((uint64_t)p[3] << 32) |
        ((uint64_t)p[4] << 24) | ((uint64_t)p[5] << 16) | ((uint64_t)p[6] << 8) | (uint64_t)p[7];
#endif
}

static inline lean_obj_res lean_byte_array_uset_uint64_be(lean_obj_arg a, size_t i, uint64_t v) {
#if defined(__GNUC__) || defined(__clang__)
    return lean_byte_array_uset_uint64_le(a, i, __builtin_bswap64(v));
#else
    assert(i + 8 <= lean_sarray_size(a));
    lean_obj_res r = lean_sarray_ensure_exclusive(a);
    uint8_t * p = lean_sarray_cptr(r) + i;
    p[0] = (uint8_t)(v >> 56);
    p[1] = (uint8_t)(v >> 48);
    p[2] = (uint8_t)(v >> 40);
    p[3] = (uint8_t)(v >> 32);
    p[4] = (uint8_t)(v >> 24);
    p[5] = (uint8_t)(v >> 16);
    p[6] = (uint8_t)(v >> 8);
    p[7] = (uint8_t)v;
    return r;
#endif
}

static inline uint16_t lean_byte_array_fget_uint16_le(b_lean_obj_arg a, b_lean_obj_arg i) {
    return lean_byte_array_uget_uint16_le(a, lean_unbox(i));
}

static inline lean_obj_res lean_byte_array_fset_uint16_le(lean_obj_arg a, b_lean_obj_arg i, uint16_t v) {
    return lean_byte_array_uset_uint16_le(a, lean_unbox(i), v);
}

static inline uint32_t lean_byte_array_fget_uint32_le(b_lean_obj_arg a, b_lean_obj_arg i) {
    return lean_byte_array_uget_uint32_le(a, lean_unbox(i));
}

static inline lean_obj_res lean_byte_array_fset_uint32_le(lean_obj_arg a, b_lean_obj_arg i, uint32_t v) {
    return lean_byte_array_uset_uint32_le(a, lean_unbox(i), v);
}

static inline uint64_t lean_byte_array_fget_uint64_le(b_lean_obj_arg a, b_lean_obj_arg i) {
    return lean_byte_array_uget_uint64_le(a, lean_unbox(i));
}

static inline lean_obj_res lean_byte_array_fset_uint64_le(lean_obj_arg a, b_lean_obj_arg i, uint64_t v) {
    return lean_byte_array_uset_uint64_le(a, lean_unbox(i), v);
}

static inline uint16_t lean_byte_array_fget_uint16_be(b_lean_obj_arg a, b_lean_obj_arg i) {
    return lean_byte_array_uget_uint16_be(a, lean_unbox(i));
}

static inline lean_obj_res lean_byte_array_fset_uint16_be(lean_obj_arg a, b_lean_obj_arg i, uint16_t v) {
    return lean_byte_array_uset_uint16_be(a, lean_unbox(i), v);
}

static inline uint32_t lean_byte_array_fget_uint32_be(b_lean_obj_arg a, b_lean_obj_arg i) {
    return lean_byte_array_uget_uint32_be(a, lean_unbox(i));
}

static inline lean_obj_res lean_byte_array_fset_uint32_be(lean_obj_arg a, b_lean_obj_arg i, uint32_t v) {
    return lean_byte_array_uset_uint32_be(a, lean_unbox(i), v);
}

static inline uint64_t lean_byte_array_fget_uint64_be(b_lean_obj_arg a, b_lean_obj_arg i) {
    return lean_byte_array_uget_uint64_be(a, lean_unbox(i));
}

static inline lean_obj_res lean_byte_array_fset_uint64_be(lean_obj_arg a, b_lean_obj_arg i, uint64_t v) {
    return lean_byte_array_uset_uint64_be(a, lean_unbox(i), v);
}

static inline lean_obj_res lean_byte_array_set(lean_obj_arg a, b_lean_obj_arg i, uint8_t b) {
    if (lean_is_scalar(i)) {
        size_t idx = lean_unbox(i);
        if (idx < lean_sarray_size(a)) {
            return lean_byte_array_uset(a, idx, b);
        }
    }
    return lean_byte_array_set_panic(a);
}

static inline lean_obj_res lean_byte_array_fset(lean_obj_arg a, b_lean_obj_arg i, uint8_t b) {
    return lean_byte_array_uset(a, lean_unbox(i), b);
}

LEAN_EXPORT bool lean_byte_array_lt(b_lean_obj_arg s1, b_lean_obj_arg s2);
LEAN_EXPORT uint8_t lean_byte_array_compare(b_lean_obj_arg s1, b_lean_obj_arg s2);
static inline uint8_t lean_byte_array_dec_lt(b_lean_obj_arg s1, b_lean_obj_arg s2) { return lean_byte_array_lt(s1, s2); }

/* FloatArray (special case of Array of Scalars) */

LEAN_EXPORT lean_obj_res lean_float_array_mk(lean_obj_arg a);
LEAN_EXPORT lean_obj_res lean_float_array_data(lean_obj_arg a);

static inline lean_obj_res lean_mk_empty_float_array(b_lean_obj_arg capacity) {
    if (!lean_is_scalar(capacity)) lean_internal_panic_out_of_memory();
    return lean_alloc_sarray(sizeof(double), 0, lean_unbox(capacity)); // NOLINT
}

static inline lean_obj_res lean_float_array_size(b_lean_obj_arg a) {
    return lean_box(lean_sarray_size(a));
}

static inline double * lean_float_array_cptr(b_lean_obj_arg a) {
    return (double*)(lean_sarray_cptr(a)); // NOLINT
}

static inline double lean_float_array_uget(b_lean_obj_arg a, size_t i) {
    return lean_float_array_cptr(a)[i];
}

static inline double lean_float_array_fget(b_lean_obj_arg a, b_lean_obj_arg i) {
    return lean_float_array_uget(a, lean_unbox(i));
}

LEAN_EXPORT double lean_float_array_get_panic(void);

static inline double lean_float_array_get(b_lean_obj_arg a, b_lean_obj_arg i) {
    if (lean_is_scalar(i)) {
        size_t idx = lean_unbox(i);
        if (idx < lean_sarray_size(a)) {
            return lean_float_array_uget(a, idx);
        }
    }
    /* See lean_array_get */
    return lean_float_array_get_panic();
}

LEAN_EXPORT lean_obj_res lean_float_array_push(lean_obj_arg a, double d);

static inline lean_obj_res lean_float_array_uset(lean_obj_arg a, size_t i, double d) {
    lean_obj_res r = lean_sarray_ensure_exclusive(a);
    double * it = lean_float_array_cptr(r) + i;
    *it = d;
    return r;
}

static inline lean_obj_res lean_float_array_fset(lean_obj_arg a, b_lean_obj_arg i, double d) {
    return lean_float_array_uset(a, lean_unbox(i), d);
}

LEAN_EXPORT lean_obj_res lean_float_array_set_panic(lean_obj_arg a);

static inline lean_obj_res lean_float_array_set(lean_obj_arg a, b_lean_obj_arg i, double d) {
    if (lean_is_scalar(i)) {
        size_t idx = lean_unbox(i);
        if (idx < lean_sarray_size(a)) {
            return lean_float_array_uset(a, idx, d);
        }
    }
    return lean_float_array_set_panic(a);
}

/* Strings */

static inline lean_obj_res lean_alloc_string(size_t size, size_t capacity, size_t len) {
    lean_string_object * o = (lean_string_object*)lean_alloc_object(lean_usize_add_checked(sizeof(lean_string_object), capacity));
    lean_set_st_header((lean_object*)o, LeanString, 0);
    o->m_size = size;
    o->m_capacity = capacity;
    o->m_length = len;
    return (lean_object*)o;
}
LEAN_EXPORT size_t lean_utf8_n_strlen(char const * str, size_t n);
static inline size_t lean_string_capacity(lean_object * o) { return lean_to_string(o)->m_capacity; }
static inline size_t lean_string_byte_size(lean_object * o) { return sizeof(lean_string_object) + lean_string_capacity(o); }
/* instance : inhabited char := ⟨'A'⟩ */
static inline uint32_t lean_char_default_value() { return 'A'; }
LEAN_EXPORT lean_obj_res lean_mk_string_unchecked(char const * s, size_t sz, size_t len);
LEAN_EXPORT lean_obj_res lean_mk_string_from_bytes(char const * s, size_t sz);
LEAN_EXPORT lean_obj_res lean_mk_string_from_bytes_unchecked(char const * s, size_t sz);
LEAN_EXPORT lean_obj_res lean_mk_ascii_string_unchecked(char const * s);
LEAN_EXPORT lean_obj_res lean_mk_string(char const * s);
static inline char const * lean_string_cstr(b_lean_obj_arg o) {
    assert(lean_is_string(o));
    return lean_to_string(o)->m_data;
}
static inline size_t lean_string_size(b_lean_obj_arg o) { return lean_to_string(o)->m_size; }
static inline size_t lean_string_len(b_lean_obj_arg o) { return lean_to_string(o)->m_length; }
static inline size_t lean_string_data_byte_size(lean_object * o) { return sizeof(lean_string_object) + lean_string_size(o); }
static inline bool lean_string_is_marked_linear(b_lean_obj_arg o) {
    assert(lean_is_string(o));
    return lean_is_marked_linear_core(o);
}
static inline void lean_string_mark_linear_core(u_lean_obj_arg o) {
    assert(lean_is_string(o));
    lean_mark_linear_core(o);
}

LEAN_EXPORT lean_obj_res lean_copy_string(lean_obj_arg s, size_t cap);
// Equivalent to `lean_copy_string` but used as a gadget to spot string non-linearities in profiles.
// Panics if `s` is marked linear.
LEAN_EXPORT lean_obj_res lean_copy_string_nonlinear(lean_obj_arg s, size_t cap);

static inline lean_obj_res lean_string_ensure_exclusive(lean_obj_arg s) {
    if (lean_is_exclusive(s)) return s;
    return lean_copy_string_nonlinear(s, lean_string_capacity(s));
}

static inline lean_obj_res lean_string_mark_linear(lean_obj_arg s) {
    lean_object * r = lean_string_ensure_exclusive(s);
    lean_string_mark_linear_core(r);
    return r;
}

static inline lean_obj_res lean_string_propagate_mark(b_lean_obj_arg src, lean_obj_arg dst) {
    if (!lean_string_is_marked_linear(src)) return dst;
    return lean_string_mark_linear(dst);
}

LEAN_EXPORT lean_obj_res lean_string_push_cold(lean_obj_arg s, uint32_t c);
static inline lean_obj_res lean_string_push(lean_obj_arg s, uint32_t c) {
    if (LEAN_LIKELY(lean_is_exclusive(s))) {
        lean_string_object * o = lean_to_string(s);
        size_t sz = o->m_size; /* includes the terminating NUL */
        if (LEAN_LIKELY(sz + 4 <= o->m_capacity)) {
            unsigned char * d = (unsigned char *)o->m_data + sz - 1;
            unsigned n;
            if (c < 0x80) {
                d[0] = (unsigned char)c;
                n = 1;
            } else if (c < 0x800) {
                d[0] = (unsigned char)(0xc0 | (c >> 6));
                d[1] = (unsigned char)(0x80 | (c & 0x3f));
                n = 2;
            } else if (c < 0x10000) {
                d[0] = (unsigned char)(0xe0 | (c >> 12));
                d[1] = (unsigned char)(0x80 | ((c >> 6) & 0x3f));
                d[2] = (unsigned char)(0x80 | (c & 0x3f));
                n = 3;
            } else {
                d[0] = (unsigned char)(0xf0 | (c >> 18));
                d[1] = (unsigned char)(0x80 | ((c >> 12) & 0x3f));
                d[2] = (unsigned char)(0x80 | ((c >> 6) & 0x3f));
                d[3] = (unsigned char)(0x80 | (c & 0x3f));
                n = 4;
            }
            d[n] = 0;
            o->m_size = sz + n;
            o->m_length++;
            return s;
        }
    }
    return lean_string_push_cold(s, c);
}
LEAN_EXPORT lean_obj_res lean_string_append(lean_obj_arg s1, b_lean_obj_arg s2);
static inline lean_obj_res lean_string_length(b_lean_obj_arg s) { return lean_box(lean_string_len(s)); }
LEAN_EXPORT lean_obj_res lean_string_mk(lean_obj_arg cs);
LEAN_EXPORT uint32_t  lean_string_utf8_get(b_lean_obj_arg s, b_lean_obj_arg i);
LEAN_EXPORT uint32_t lean_string_utf8_get_fast_cold(char const * str, size_t i, size_t size, unsigned char c);
static inline uint32_t lean_string_utf8_get_fast(b_lean_obj_arg s, b_lean_obj_arg i) {
  char const * str = lean_string_cstr(s);
  size_t idx = lean_unbox_bounded_idx(i);
  unsigned char c = (unsigned char)(str[idx]);
  if ((c & 0x80) == 0) return c;
  return lean_string_utf8_get_fast_cold(str, idx, lean_string_size(s), c);
}
static inline uint8_t lean_string_get_byte_fast(b_lean_obj_arg s, b_lean_obj_arg i) {
  char const * str = lean_string_cstr(s);
  size_t idx = lean_unbox_bounded_idx(i);
  return str[idx];
}
static inline uint8_t lean_string_uget_byte_fast(b_lean_obj_arg s, size_t i) {
  return (uint8_t)lean_string_cstr(s)[i];
}

LEAN_EXPORT lean_obj_res lean_string_utf8_next(b_lean_obj_arg s, b_lean_obj_arg i);
LEAN_EXPORT lean_obj_res lean_string_utf8_next_fast_cold(size_t i, unsigned char c);
static inline lean_obj_res lean_string_utf8_next_fast(b_lean_obj_arg s, b_lean_obj_arg i) {
  char const * str = lean_string_cstr(s);
  size_t idx = lean_unbox_bounded_idx(i);
  unsigned char c = (unsigned char)(str[idx]);
  if ((c & 0x80) == 0) return lean_box(idx+1);
  return lean_string_utf8_next_fast_cold(idx, c);
}

LEAN_EXPORT lean_obj_res lean_string_utf8_prev(b_lean_obj_arg s, b_lean_obj_arg i);
LEAN_EXPORT lean_obj_res lean_string_utf8_set(lean_obj_arg s, b_lean_obj_arg i, uint32_t c);
static inline uint8_t lean_string_utf8_at_end(b_lean_obj_arg s, b_lean_obj_arg i) {
    return !lean_is_scalar(i) || lean_unbox(i) >= lean_string_size(s) - 1;
}
LEAN_EXPORT lean_obj_res lean_string_utf8_extract(b_lean_obj_arg s, b_lean_obj_arg b, b_lean_obj_arg e);
static inline lean_obj_res lean_string_utf8_byte_size(b_lean_obj_arg s) { return lean_box(lean_string_size(s) - 1); }
LEAN_EXPORT bool lean_string_eq_cold(b_lean_obj_arg s1, b_lean_obj_arg s2);
static inline bool lean_string_eq(b_lean_obj_arg s1, b_lean_obj_arg s2) {
    return s1 == s2 || (lean_string_size(s1) == lean_string_size(s2) && lean_string_eq_cold(s1, s2));
}
static inline bool lean_string_ne(b_lean_obj_arg s1, b_lean_obj_arg s2) { return !lean_string_eq(s1, s2); }
LEAN_EXPORT bool lean_string_lt(b_lean_obj_arg s1, b_lean_obj_arg s2);
LEAN_EXPORT uint8_t lean_string_compare(b_lean_obj_arg s1, b_lean_obj_arg s2);
static inline uint8_t lean_string_dec_eq(b_lean_obj_arg s1, b_lean_obj_arg s2) { return lean_string_eq(s1, s2); }
static inline uint8_t lean_string_dec_lt(b_lean_obj_arg s1, b_lean_obj_arg s2) { return lean_string_lt(s1, s2); }
LEAN_EXPORT uint64_t lean_string_hash(b_lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_string_of_usize(size_t);
LEAN_EXPORT uint8_t lean_string_memcmp(b_lean_obj_arg s1, b_lean_obj_arg s2, b_lean_obj_arg lstart, b_lean_obj_arg rstart, b_lean_obj_arg len);
static inline LEAN_ALWAYS_INLINE uint8_t lean_string_memcmp_inline(
        b_lean_obj_arg s1, b_lean_obj_arg s2, b_lean_obj_arg lstart, b_lean_obj_arg rstart, b_lean_obj_arg len) {
#if defined(__GNUC__) || defined(__clang__)
    // The bounds proofs guarantee that both offsets and the length are small naturals.
    if (__builtin_constant_p(lean_unbox(len)) && lean_unbox(len) <= 16) {
        return __builtin_memcmp(lean_string_cstr(s1) + lean_unbox(lstart),
                                lean_string_cstr(s2) + lean_unbox(rstart), lean_unbox(len)) == 0;
    }
#endif
    return lean_string_memcmp(s1, s2, lstart, rstart, len);
}
LEAN_EXPORT uint8_t lean_string_memcmp_lt(b_lean_obj_arg s1, b_lean_obj_arg s2, b_lean_obj_arg lstart, b_lean_obj_arg rstart, b_lean_obj_arg len);
LEAN_EXPORT uint8_t lean_string_memcmp_compare(b_lean_obj_arg s1, b_lean_obj_arg s2, b_lean_obj_arg lstart, b_lean_obj_arg rstart, b_lean_obj_arg len);
LEAN_EXPORT uint64_t lean_slice_hash(b_lean_obj_arg);

/* Thunks */

static inline lean_obj_res lean_mk_thunk(lean_obj_arg c) {
    lean_thunk_object * o = (lean_thunk_object*)lean_alloc_small_object(sizeof(lean_thunk_object));
    lean_set_st_header((lean_object*)o, LeanThunk, 0);
    o->m_value   = (lean_object*)0;
    o->m_closure = c;
    return (lean_object*)o;
}

/* Thunk.pure : A -> Thunk A */
static inline lean_obj_res lean_thunk_pure(lean_obj_arg v) {
    lean_thunk_object * o = (lean_thunk_object*)lean_alloc_small_object(sizeof(lean_thunk_object));
    lean_set_st_header((lean_object*)o, LeanThunk, 0);
    o->m_value   = v;
    o->m_closure = (lean_object*)0;
    return (lean_object*)o;
}

LEAN_EXPORT lean_object * lean_thunk_get_core(lean_object * t);

static inline b_lean_obj_res lean_thunk_get(b_lean_obj_arg t) {
    lean_object * r = lean_to_thunk(t)->m_value;
    if (r) return r;
    return lean_thunk_get_core(t);
}

/* Primitive for implementing Thunk.get : Thunk A -> A */
static inline lean_obj_res lean_thunk_get_own(b_lean_obj_arg t) {
    lean_object * r = lean_thunk_get(t);
    lean_inc(r);
    return r;
}

/* Tasks */

LEAN_EXPORT void lean_init_task_manager(void);
LEAN_EXPORT void lean_init_task_manager_using(unsigned num_workers);
/* First settles pending libuv operations: writes and shutdowns get up to 2 seconds, then every other
   operation fails with the error `IO.Error.isCanceled` matches, as does every new one until the next
   `lean_init_task_manager`, and `IO.checkCanceled` holds in every task. If a blocked
   `(sync := true)` continuation keeps the event loop thread, or a continuation of a failed operation
   does not return, gives up on it once no task is queued or running and returns without finalizing
   the task manager, which that continuation still needs and the next `lean_init_task_manager` reuses
   once the loop thread is free and what the finalization took is settled. The next
   `lean_finalize_task_manager` also waits for such a continuation. Never returns once an
   `IO.Process.exit` has started. */
LEAN_EXPORT void lean_finalize_task_manager(void);
/* Call last before the process exits with `code`, after `lean_finalize_task_manager`: makes libuv safe
   for `exit()` by taking the event loop lock for good, so that every later libuv call blocks. If
   `lean_finalize_task_manager` gave up on a continuation, or the lock is not free or a running DNS
   lookup or random-byte request has not completed within a second, ends the process with `code`
   instead as `IO.Process.forceExit` does, after flushing standard output and standard error. Never
   returns while an `IO.Process.exit` is ending the process. */
LEAN_EXPORT void lean_finalize_for_exit_with_code(int code);

/* All priorities above `Task.Priority.max` mean the same; `UINT_MAX` is reserved for synchronous tasks. */
static inline unsigned lean_task_prio_of_nat(lean_obj_arg prio) {
    if (LEAN_LIKELY(lean_is_scalar(prio) && lean_unbox(prio) < UINT_MAX))
        return (unsigned)lean_unbox(prio);
    lean_dec(prio);
    return UINT_MAX - 1;
}

LEAN_EXPORT lean_obj_res lean_task_spawn_core(lean_obj_arg c, unsigned prio, bool keep_alive);
/* Run a closure `Unit -> A` as a `Task A` */
static inline lean_obj_res lean_task_spawn(lean_obj_arg c, lean_obj_arg prio) { return lean_task_spawn_core(c, lean_task_prio_of_nat(prio), false); }
/* Convert a value `a : A` into `Task A` */
LEAN_EXPORT lean_obj_res lean_task_pure(lean_obj_arg a);
LEAN_EXPORT lean_obj_res lean_task_bind_core(lean_obj_arg x, lean_obj_arg f, unsigned prio, bool sync, bool keep_alive);
/* Task.bind (x : Task A) (f : A -> Task B) (prio : Nat) (sync : Bool) : Task B */
static inline lean_obj_res lean_task_bind(lean_obj_arg x, lean_obj_arg f, lean_obj_arg prio, uint8_t sync) { return lean_task_bind_core(x, f, lean_task_prio_of_nat(prio), sync, false); }
LEAN_EXPORT lean_obj_res lean_task_map_core(lean_obj_arg f, lean_obj_arg t, unsigned prio, bool sync, bool keep_alive);
/* Task.map (f : A -> B) (t : Task A) (prio : Nat) (sync : Bool) : Task B */
static inline lean_obj_res lean_task_map(lean_obj_arg f, lean_obj_arg t, lean_obj_arg prio, uint8_t sync) { return lean_task_map_core(f, t, lean_task_prio_of_nat(prio), sync, false); }
LEAN_EXPORT b_lean_obj_res lean_task_get(b_lean_obj_arg t);
/* Primitive for implementing Task.get : Task A -> A */
static inline lean_obj_res lean_task_get_own(lean_obj_arg t) {
    lean_object * r = lean_task_get(t);
    lean_inc(r);
    lean_dec(t);
    return r;
}

/* primitive for implementing `IO.checkCanceled : IO Bool` */
LEAN_EXPORT bool lean_io_check_canceled_core(void);
/* primitive for implementing `IO.cancel : Task a -> IO Unit` */
LEAN_EXPORT void lean_io_cancel_core(b_lean_obj_arg t);
/* Task state values returned by `lean_io_get_task_state_core`, matching `IO.TaskState`. */
#define LEAN_TASK_STATE_WAITING  0
#define LEAN_TASK_STATE_RUNNING  1
#define LEAN_TASK_STATE_FINISHED 2
/* primitive for implementing `IO.getTaskState : Task a -> IO TaskState` */
LEAN_EXPORT uint8_t lean_io_get_task_state_core(b_lean_obj_arg t);
/* primitive for implementing `IO.waitAny : List (Task a) -> IO (Task a)` */
LEAN_EXPORT b_lean_obj_res lean_io_wait_any_core(b_lean_obj_arg task_list);

/* External objects */

static inline lean_object * lean_alloc_external(lean_external_class * cls, void * data) {
    lean_external_object * o = (lean_external_object*)lean_alloc_small_object(sizeof(lean_external_object));
    lean_set_st_header((lean_object*)o, LeanExternal, 0);
    o->m_class   = cls;
    o->m_data    = data;
    return (lean_object*)o;
}

static inline lean_external_class * lean_get_external_class(lean_object * o) {
    return lean_to_external(o)->m_class;
}

static inline void * lean_get_external_data(lean_object * o) {
    return lean_to_external(o)->m_data;
}

static inline lean_object * lean_set_external_data(lean_object * o, void * data) {
    if (lean_is_exclusive(o)) {
        lean_to_external(o)->m_data = data;
        return o;
    } else {
        lean_object * o_new = lean_alloc_external(lean_get_external_class(o), data);
        lean_dec_ref(o);
        return o_new;
    }
}

/* Natural numbers */

LEAN_EXPORT lean_object * lean_nat_big_succ(lean_object * a);
LEAN_EXPORT lean_object * lean_nat_big_add(lean_object * a1, lean_object * a2);
LEAN_EXPORT lean_object * lean_nat_big_sub(lean_object * a1, lean_object * a2);
LEAN_EXPORT lean_object * lean_nat_big_mul(lean_object * a1, lean_object * a2);
LEAN_EXPORT lean_object * lean_nat_overflow_mul(size_t a1, size_t a2);
LEAN_EXPORT lean_object * lean_nat_big_div(lean_object * a1, lean_object * a2);
LEAN_EXPORT lean_object * lean_nat_big_div_exact(lean_object * a1, lean_object * a2);
LEAN_EXPORT lean_object * lean_nat_big_mod(lean_object * a1, lean_object * a2);
LEAN_EXPORT uint8_t lean_nat_big_eq(lean_object * a1, lean_object * a2);
LEAN_EXPORT uint8_t lean_nat_big_le(lean_object * a1, lean_object * a2);
LEAN_EXPORT uint8_t lean_nat_big_lt(lean_object * a1, lean_object * a2);
LEAN_EXPORT lean_object * lean_nat_big_land(lean_object * a1, lean_object * a2);
LEAN_EXPORT lean_object * lean_nat_big_lor(lean_object * a1, lean_object * a2);
LEAN_EXPORT lean_object * lean_nat_big_xor(lean_object * a1, lean_object * a2);

LEAN_EXPORT lean_obj_res lean_cstr_to_nat(char const * n);
/* The decimal representation of a big `Nat`. */
LEAN_EXPORT lean_obj_res lean_nat_big_to_decimal(b_lean_obj_arg a);
LEAN_EXPORT lean_obj_res lean_big_usize_to_nat(size_t n);
LEAN_EXPORT lean_obj_res lean_big_uint64_to_nat(uint64_t n);
static inline lean_obj_res lean_usize_to_nat(size_t n) {
    if (LEAN_LIKELY(n <= LEAN_MAX_SMALL_NAT))
        return lean_box(n);
    else
        return lean_big_usize_to_nat(n);
}
static inline lean_obj_res lean_unsigned_to_nat(unsigned n) {
    return lean_usize_to_nat(n);
}
static inline lean_obj_res lean_uint64_to_nat(uint64_t n) {
    if (LEAN_LIKELY(n <= LEAN_MAX_SMALL_NAT))
        return lean_box(n);
    else
        return lean_big_uint64_to_nat(n);
}

static inline lean_obj_res lean_nat_succ(b_lean_obj_arg a) {
    if (LEAN_LIKELY(lean_is_scalar(a))) {
        if (LEAN_LIKELY((size_t)a != SIZE_MAX)) return (lean_object *)((size_t)a + 2);
        return lean_big_usize_to_nat(LEAN_MAX_SMALL_NAT + 1);
    }
    return lean_nat_big_succ(a);
}

static inline LEAN_ALWAYS_INLINE lean_obj_res lean_nat_add(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
        // (2*x + 1) + 2*y is already tagged. A carry means x+y needs a heap object.
        size_t sum = (size_t)a1 + ((size_t)a2 & ~(size_t)1);
        if (LEAN_LIKELY(sum >= (size_t)a1)) return (lean_object *)sum;
        return lean_big_usize_to_nat(lean_unbox(a1) + lean_unbox(a2));
    }
    return lean_nat_big_add(a1, a2);
}

static inline LEAN_ALWAYS_INLINE lean_obj_res lean_nat_sub(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
        // Subtracting tagged words cancels the two tags.
        if ((size_t)a1 < (size_t)a2) return lean_box(0);
        return (lean_object *)((size_t)a1 - (size_t)a2 + 1);
    }
    return lean_nat_big_sub(a1, a2);
}

static inline LEAN_ALWAYS_INLINE lean_obj_res lean_nat_mul(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
        size_t n1 = lean_unbox(a1);
#if defined(__GNUC__) || defined(__clang__)
        // The doubled product fits in a word exactly when the product fits in a small Nat.
        size_t twice;
        if (LEAN_LIKELY(!__builtin_mul_overflow(n1, (size_t)a2 - 1, &twice)))
            return (lean_object *)(twice + 1);
        return lean_nat_overflow_mul(n1, lean_unbox(a2));
#else
        if (n1 == 0)
            return a1;
        size_t n2 = lean_unbox(a2);
        size_t r  = n1*n2;
        if (r <= LEAN_MAX_SMALL_NAT && r / n1 == n2)
            return lean_box(r);
        else
            return lean_nat_overflow_mul(n1, n2);
#endif
    } else {
        return lean_nat_big_mul(a1, a2);
    }
}

static inline lean_obj_res lean_nat_div(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
        size_t n1 = lean_unbox(a1);
        size_t n2 = lean_unbox(a2);
        if (n2 == 0)
            return lean_box(0);
        else
            return lean_box(n1 / n2);
    } else {
        return lean_nat_big_div(a1, a2);
    }
}

// assumes that a1 % a2 = 0
static inline lean_obj_res lean_nat_div_exact(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
        size_t n1 = lean_unbox(a1);
        size_t n2 = lean_unbox(a2);
        if (n2 == 0)
            return lean_box(0);
        else
            return lean_box(n1 / n2);
    } else {
        return lean_nat_big_div_exact(a1, a2);
    }
}

static inline lean_obj_res lean_nat_mod(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
        size_t n1 = lean_unbox(a1);
        size_t n2 = lean_unbox(a2);
        if (n2 == 0)
            return lean_box(n1);
        else
            return lean_box(n1 % n2);
    } else {
        return lean_nat_big_mod(a1, a2);
    }
}

static inline LEAN_ALWAYS_INLINE bool lean_nat_eq(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    // A heap natural exceeds every immediate, so only two heap values need a numeric comparison.
    if (LEAN_LIKELY(lean_is_scalar(a1) || lean_is_scalar(a2))) {
        return a1 == a2;
    } else {
        return lean_nat_big_eq(a1, a2);
    }
}

static inline LEAN_ALWAYS_INLINE uint8_t lean_nat_dec_eq(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    return lean_nat_eq(a1, a2);
}

static inline bool lean_nat_ne(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    return !lean_nat_eq(a1, a2);
}

static inline LEAN_ALWAYS_INLINE bool lean_nat_le(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
        // This comparison is UB according to the standard but allowed as per the
        // GCC documentation and the address sanitizer does not complain about it.
        return a1 <= a2;
    } else {
        return lean_nat_big_le(a1, a2);
    }
}

static inline LEAN_ALWAYS_INLINE uint8_t lean_nat_dec_le(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    return lean_nat_le(a1, a2);
}

static inline LEAN_ALWAYS_INLINE bool lean_nat_lt(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
        // This comparison is UB according to the standard but allowed as per the
        // GCC documentation and the address sanitizer does not complain about it.
        return a1 < a2;
    } else {
        return lean_nat_big_lt(a1, a2);
    }
}

static inline LEAN_ALWAYS_INLINE uint8_t lean_nat_dec_lt(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    return lean_nat_lt(a1, a2);
}

static inline lean_obj_res lean_nat_land(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
        return (lean_object*)((size_t)(a1) & (size_t)(a2));
    } else {
        return lean_nat_big_land(a1, a2);
    }
}

static inline lean_obj_res lean_nat_lor(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
        return (lean_object*)((size_t)(a1) | (size_t)(a2));
    } else {
        return lean_nat_big_lor(a1, a2);
    }
}

static inline lean_obj_res lean_nat_lxor(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
        return lean_box(lean_unbox(a1) ^ lean_unbox(a2));
    } else {
        return lean_nat_big_xor(a1, a2);
    }
}

LEAN_EXPORT lean_obj_res lean_nat_big_shiftl(b_lean_obj_arg a1, b_lean_obj_arg a2);
LEAN_EXPORT lean_obj_res lean_nat_big_shiftr(b_lean_obj_arg a1, b_lean_obj_arg a2);
LEAN_EXPORT lean_obj_res lean_nat_pow(b_lean_obj_arg a1, b_lean_obj_arg a2);
LEAN_EXPORT lean_obj_res lean_nat_powmod(b_lean_obj_arg b, b_lean_obj_arg e, b_lean_obj_arg m);
LEAN_EXPORT lean_obj_res lean_nat_gcd(b_lean_obj_arg a1, b_lean_obj_arg a2);
LEAN_EXPORT lean_obj_res lean_nat_log2(b_lean_obj_arg a);
LEAN_EXPORT lean_obj_res lean_nat_trailing_zeros(b_lean_obj_arg a);
/* Upper bound on the size in bytes of the representation of `a` (one word for scalars). Returns a raw `size_t`, not a boxed `Nat`. */
LEAN_EXPORT size_t lean_nat_size_in_bytes(b_lean_obj_arg a);
LEAN_EXPORT uint64_t lean_nat_big_hash(b_lean_obj_arg a);
/* Hash that depends on all bits of `a`. It is `a` itself if `a < 2^64`. */
static inline uint64_t lean_nat_hash(b_lean_obj_arg a) { return lean_is_scalar(a) ? (uint64_t)lean_unbox(a) : lean_nat_big_hash(a); }

static inline lean_obj_res lean_nat_shiftl(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(lean_is_scalar(a1))) {
        size_t s1 = lean_unbox(a1);
        /* `0 <<< s2 = 0` holds even for shift amounts that do not fit in a machine word. */
        if (s1 == 0)
            return a1;
        if (LEAN_LIKELY(lean_is_scalar(a2))) {
            size_t s2 = lean_unbox(a2);
            if (LEAN_LIKELY(s2 < sizeof(size_t)*8)) {
                size_t r = s1 << s2;
                /* `(r >> s2) == s1` rules out bits shifted out of the machine word. */
                if (r <= LEAN_MAX_SMALL_NAT && (r >> s2) == s1)
                    return lean_box(r);
            }
        }
    }
    return lean_nat_big_shiftl(a1, a2);
}

static inline lean_obj_res lean_nat_shiftr(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
        size_t s1 = lean_unbox(a1);
        size_t s2 = lean_unbox(a2);
        size_t r = (s2 < sizeof(size_t)*8) ? s1 >> s2 : 0;
        return lean_box(r);
    } else {
        return lean_nat_big_shiftr(a1, a2);
    }
}

/* Integers */

#define LEAN_MAX_SMALL_INT (sizeof(void*) == 8 ? INT_MAX : (INT_MAX >> 1))
#define LEAN_MIN_SMALL_INT (sizeof(void*) == 8 ? INT_MIN : (INT_MIN >> 1))
LEAN_EXPORT lean_object * lean_int_big_neg(lean_object * a);
LEAN_EXPORT lean_object * lean_int_big_add(lean_object * a1, lean_object * a2);
LEAN_EXPORT lean_object * lean_int_big_sub(lean_object * a1, lean_object * a2);
LEAN_EXPORT lean_object * lean_int_big_mul(lean_object * a1, lean_object * a2);
LEAN_EXPORT lean_object * lean_int_big_div(lean_object * a1, lean_object * a2);
LEAN_EXPORT lean_object * lean_int_big_div_exact(lean_object * a1, lean_object * a2);
LEAN_EXPORT lean_object * lean_int_big_mod(lean_object * a1, lean_object * a2);
LEAN_EXPORT lean_object * lean_int_big_ediv(lean_object * a1, lean_object * a2);
LEAN_EXPORT lean_object * lean_int_big_emod(lean_object * a1, lean_object * a2);
LEAN_EXPORT lean_obj_res lean_int_trailing_zeros(b_lean_obj_arg a);
LEAN_EXPORT uint8_t lean_int_big_eq(lean_object * a1, lean_object * a2);
LEAN_EXPORT uint8_t lean_int_big_le(lean_object * a1, lean_object * a2);
LEAN_EXPORT uint8_t lean_int_big_lt(lean_object * a1, lean_object * a2);
LEAN_EXPORT uint8_t lean_int_big_nonneg(lean_object * a);

LEAN_EXPORT lean_object * lean_cstr_to_int(char const * n);
LEAN_EXPORT lean_object * lean_big_int_to_int(int n);
LEAN_EXPORT lean_object * lean_big_size_t_to_int(size_t n);
LEAN_EXPORT lean_object * lean_big_int64_to_int(int64_t n);

static inline lean_obj_res lean_int_to_int(int n) {
    if (sizeof(void*) == 8)
        return lean_box((unsigned)(n));
    else if (LEAN_MIN_SMALL_INT <= n && n <= LEAN_MAX_SMALL_INT)
        return lean_box((unsigned)(n));
    else
        return lean_big_int_to_int(n);
}

static inline lean_obj_res lean_int64_to_int(int64_t n) {
    if (LEAN_LIKELY(LEAN_MIN_SMALL_INT <= n && n <= LEAN_MAX_SMALL_INT))
        return lean_box((unsigned)((int)n)); /* NOLINT */
    else
        return lean_big_int64_to_int(n);
}

static inline int64_t lean_scalar_to_int64(b_lean_obj_arg a) {
    assert(lean_is_scalar(a));
    if (sizeof(void*) == 8)
        return (int)((unsigned)lean_unbox(a)); /* NOLINT */
    else
        return ((int)((size_t)a)) >> 1; /* NOLINT */
}

static inline int lean_scalar_to_int(b_lean_obj_arg a) {
    assert(lean_is_scalar(a));
    if (sizeof(void*) == 8)
        return (int)((unsigned)lean_unbox(a)); /* NOLINT */
    else
        return ((int)((size_t)a)) >> 1; /* NOLINT */
}

static inline lean_obj_res lean_nat_to_int(lean_obj_arg a) {
    if (lean_is_scalar(a)) {
        size_t v = lean_unbox(a);
        if (v <= LEAN_MAX_SMALL_INT)
            return a;
        else
            return lean_big_size_t_to_int(v);
    } else {
        return a;
    }
}

static inline lean_obj_res lean_int_neg(b_lean_obj_arg a) {
    if (LEAN_LIKELY(lean_is_scalar(a))) {
        return lean_int64_to_int(-lean_scalar_to_int64(a));
    } else {
        return lean_int_big_neg(a);
    }
}

static inline lean_obj_res lean_int_neg_succ_of_nat(lean_obj_arg a) {
    lean_obj_res s  = lean_nat_succ(a);    lean_dec(a);
    lean_obj_res i  = lean_nat_to_int(s);  /* Recall that `lean_nat_to_int` consumes the argument */
    lean_obj_res r  = lean_int_neg(i);     lean_dec(i);
    return r;
}

static inline lean_obj_res lean_int_add(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
        return lean_int64_to_int(lean_scalar_to_int64(a1) + lean_scalar_to_int64(a2));
    } else {
        return lean_int_big_add(a1, a2);
    }
}

static inline lean_obj_res lean_int_sub(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
        return lean_int64_to_int(lean_scalar_to_int64(a1) - lean_scalar_to_int64(a2));
    } else {
        return lean_int_big_sub(a1, a2);
    }
}

static inline lean_obj_res lean_int_mul(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
        return lean_int64_to_int(lean_scalar_to_int64(a1) * lean_scalar_to_int64(a2));
    } else {
        return lean_int_big_mul(a1, a2);
    }
}

static inline lean_obj_res lean_int_div(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
        if (sizeof(void*) == 8) {
            /* 64-bit version, we use 64-bit numbers to avoid overflow when v1 == LEAN_MIN_SMALL_INT. */
            int64_t v1 = lean_scalar_to_int(a1);
            int64_t v2 = lean_scalar_to_int(a2);
            if (v2 == 0)
                return lean_box(0);
            else
                return lean_int64_to_int(v1 / v2);
        } else {
            /* 32-bit version */
            int v1 = lean_scalar_to_int(a1);
            int v2 = lean_scalar_to_int(a2);
            if (v2 == 0)
                return lean_box(0);
            else
                return lean_int_to_int(v1 / v2);
        }
    } else {
        return lean_int_big_div(a1, a2);
    }
}

static inline lean_obj_res lean_int_div_exact(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
        if (sizeof(void*) == 8) {
            /* 64-bit version, we use 64-bit numbers to avoid overflow when v1 == LEAN_MIN_SMALL_INT. */
            int64_t v1 = lean_scalar_to_int(a1);
            int64_t v2 = lean_scalar_to_int(a2);
            if (v2 == 0)
                return lean_box(0);
            else
                return lean_int64_to_int(v1 / v2);
        } else {
            /* 32-bit version */
            int v1 = lean_scalar_to_int(a1);
            int v2 = lean_scalar_to_int(a2);
            if (v2 == 0)
                return lean_box(0);
            else
                return lean_int_to_int(v1 / v2);
        }
    } else {
        return lean_int_big_div_exact(a1, a2);
    }
}

static inline lean_obj_res lean_int_mod(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
        if (sizeof(void*) == 8) {
            /* 64-bit version, we use 64-bit numbers to avoid overflow when v1 == LEAN_MIN_SMALL_INT. */
            int64_t v1 = lean_scalar_to_int64(a1);
            int64_t v2 = lean_scalar_to_int64(a2);
            if (v2 == 0)
                return a1;
            else
                return lean_int64_to_int(v1 % v2);
        } else {
            /* 32-bit version */
            int v1 = lean_scalar_to_int(a1);
            int v2 = lean_scalar_to_int(a2);
            if (v2 == 0)
                return a1;
            else
                return lean_int_to_int(v1 % v2);
        }
    } else {
        return lean_int_big_mod(a1, a2);
    }
}

/*
lean_int_ediv and lean_int_emod implement "Euclidean" division and modulus using the
algorithm in:
  Division and Modulus for Computer Scientists
  Daan Leijen
  https://www.microsoft.com/en-us/research/publication/division-and-modulus-for-computer-scientists/

*/

static inline lean_obj_res lean_int_ediv(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
        if (sizeof(void*) == 8) {
            /* 64-bit version, we use 64-bit numbers to avoid overflow when v1 == LEAN_MIN_SMALL_INT. */
            int64_t n = lean_scalar_to_int(a1);
            int64_t d = lean_scalar_to_int(a2);
            if (d == 0)
                return lean_box(0);
            else {
                int64_t q = n / d;
                int64_t r = n % d;
                if (r < 0)
                    q = (d > 0) ? q - 1 : q + 1;
                return lean_int64_to_int(q);
            }
        } else {
            /* 32-bit version */
            int n = lean_scalar_to_int(a1);
            int d = lean_scalar_to_int(a2);
            if (d == 0) {
                return lean_box(0);
            } else {
                int q = n / d;
                int r = n % d;
                if (r < 0)
                    q = (d > 0) ? q - 1 : q + 1;
                return lean_int_to_int(q);
            }
        }
    } else {
        return lean_int_big_ediv(a1, a2);
    }
}

static inline lean_obj_res lean_int_emod(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
        if (sizeof(void*) == 8) {
            /* 64-bit version, we use 64-bit numbers to avoid overflow when v1 == LEAN_MIN_SMALL_INT. */
            int64_t n = lean_scalar_to_int64(a1);
            int64_t d = lean_scalar_to_int64(a2);
            if (d == 0) {
                return a1;
            } else {
                int64_t r = n % d;
                if (r < 0)
                    r = (d > 0) ? r + d : r - d;
                return lean_int64_to_int(r);
            }
        } else {
            /* 32-bit version */
            int n = lean_scalar_to_int(a1);
            int d = lean_scalar_to_int(a2);
            if (d == 0)
                return a1;
            else {
                int r = n % d;
                if (r < 0)
                    r = (d > 0) ? r + d : r - d;
                return lean_int_to_int(r);
            }
        }
    } else {
        return lean_int_big_emod(a1, a2);
    }
}

static inline bool lean_int_eq(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
        return a1 == a2;
    } else {
        return lean_int_big_eq(a1, a2);
    }
}

static inline bool lean_int_ne(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    return !lean_int_eq(a1, a2);
}

static inline bool lean_int_le(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
        return lean_scalar_to_int(a1) <= lean_scalar_to_int(a2);
    } else {
        return lean_int_big_le(a1, a2);
    }
}

static inline bool lean_int_lt(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
        return lean_scalar_to_int(a1) < lean_scalar_to_int(a2);
    } else {
        return lean_int_big_lt(a1, a2);
    }
}

LEAN_EXPORT lean_obj_res lean_big_int_to_nat(lean_obj_arg a);
static inline lean_obj_res lean_int_to_nat(lean_obj_arg a) {
    assert(!lean_int_lt(a, lean_box(0)));
    if (lean_is_scalar(a)) {
        return a;
    } else {
        return lean_big_int_to_nat(a);
    }
}

static inline lean_obj_res lean_nat_abs(b_lean_obj_arg i) {
    if (lean_int_lt(i, lean_box(0))) {
        return lean_int_to_nat(lean_int_neg(i));
    } else {
        lean_inc(i);
        return lean_int_to_nat(i);
    }
}

static inline uint8_t lean_int_dec_eq(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_int_eq(a1, a2); }

static inline uint8_t lean_int_dec_le(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_int_le(a1, a2); }

static inline uint8_t lean_int_dec_lt(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_int_lt(a1, a2); }

static inline uint8_t lean_int_dec_nonneg(b_lean_obj_arg a) {
    if (LEAN_LIKELY(lean_is_scalar(a)))
        return lean_scalar_to_int(a) >= 0;
    else
        return lean_int_big_nonneg(a);
}

/* Bool */

static inline uint8_t lean_bool_to_uint8(uint8_t a) { return a; }
static inline uint16_t lean_bool_to_uint16(uint8_t a) { return (uint16_t)a; }
static inline uint32_t lean_bool_to_uint32(uint8_t a) { return (uint32_t)a; }
static inline uint64_t lean_bool_to_uint64(uint8_t a) { return (uint64_t)a; }
static inline size_t lean_bool_to_usize(uint8_t a) { return (size_t)a; }
static inline uint8_t lean_bool_to_int8(uint8_t a) { return (uint8_t)(int8_t)a; }
static inline uint16_t lean_bool_to_int16(uint8_t a) { return (uint16_t)(int16_t)a; }
static inline uint32_t lean_bool_to_int32(uint8_t a) { return (uint32_t)(int32_t)a; }
static inline uint64_t lean_bool_to_int64(uint8_t a) { return (uint64_t)(int64_t)a; }
static inline size_t lean_bool_to_isize(uint8_t a) { return (size_t)(ptrdiff_t)a; }


/* UInt8 */

LEAN_EXPORT uint8_t lean_uint8_of_big_nat(b_lean_obj_arg a);
static inline uint8_t lean_uint8_of_nat(b_lean_obj_arg a) { return lean_is_scalar(a) ? (uint8_t)(lean_unbox(a)) : lean_uint8_of_big_nat(a); }
/* Remark: the following function is used to implement the constructor `UInt8.mk`. We can't annotate constructors with `@&` */
static inline uint8_t lean_uint8_of_nat_mk(lean_obj_arg a) { uint8_t r = lean_uint8_of_nat(a); lean_dec(a); return r; }
static inline lean_obj_res lean_uint8_to_nat(uint8_t a) { return lean_usize_to_nat((size_t)a); }
static inline uint8_t lean_uint8_add(uint8_t a1, uint8_t a2) { return a1+a2; }
static inline uint8_t lean_uint8_sub(uint8_t a1, uint8_t a2) { return a1-a2; }
static inline uint8_t lean_uint8_mul(uint8_t a1, uint8_t a2) { return 1U*a1*a2; }
static inline uint8_t lean_uint8_div(uint8_t a1, uint8_t a2) { return a2 == 0 ? 0  : a1/a2; }
static inline uint8_t lean_uint8_mod(uint8_t a1, uint8_t a2) { return a2 == 0 ? a1 : a1%a2; }
static inline uint8_t lean_uint8_land(uint8_t a, uint8_t b) { return a & b; }
static inline uint8_t lean_uint8_lor(uint8_t a, uint8_t b) { return a | b; }
static inline uint8_t lean_uint8_xor(uint8_t a, uint8_t b) { return a ^ b; }
static inline uint8_t lean_uint8_shift_left(uint8_t a, uint8_t b) { return a << (b % 8); }
static inline uint8_t lean_uint8_shift_right(uint8_t a, uint8_t b) { return a >> (b % 8); }
static inline uint8_t lean_uint8_complement(uint8_t a) { return ~a; }
static inline uint8_t lean_uint8_neg(uint8_t a) { return -a; }
static inline uint8_t lean_uint8_log2(uint8_t a) {
    uint8_t res = 0;
    while (a >= 2) {
        res++;
        a /= 2;
    }
    return res;
}
static inline uint8_t lean_uint8_dec_eq(uint8_t a1, uint8_t a2) { return a1 == a2; }
static inline uint8_t lean_uint8_dec_lt(uint8_t a1, uint8_t a2) { return a1 < a2; }
static inline uint8_t lean_uint8_dec_le(uint8_t a1, uint8_t a2) { return a1 <= a2; }


/* UInt8 -> other */
static inline uint16_t lean_uint8_to_uint16(uint8_t a) { return ((uint16_t)a); }
static inline uint32_t lean_uint8_to_uint32(uint8_t a) { return ((uint32_t)a); }
static inline uint64_t lean_uint8_to_uint64(uint8_t a) { return ((uint64_t)a); }
static inline size_t lean_uint8_to_usize(uint8_t a) { return ((size_t)a); }

/* UInt16 */

LEAN_EXPORT uint16_t lean_uint16_of_big_nat(b_lean_obj_arg a);
static inline uint16_t lean_uint16_of_nat(b_lean_obj_arg a) { return lean_is_scalar(a) ? (uint16_t)(lean_unbox(a)) : lean_uint16_of_big_nat(a); }
/* Remark: the following function is used to implement the constructor `UInt16.mk`. We can't annotate constructors with `@&` */
static inline uint16_t lean_uint16_of_nat_mk(lean_obj_arg a) { uint16_t r = lean_uint16_of_nat(a); lean_dec(a); return r; }
static inline lean_obj_res lean_uint16_to_nat(uint16_t a) { return lean_usize_to_nat((size_t)a); }
static inline uint16_t lean_uint16_add(uint16_t a1, uint16_t a2) { return a1+a2; }
static inline uint16_t lean_uint16_sub(uint16_t a1, uint16_t a2) { return a1-a2; }
static inline uint16_t lean_uint16_mul(uint16_t a1, uint16_t a2) { return 1U*a1*a2; }
static inline uint16_t lean_uint16_div(uint16_t a1, uint16_t a2) { return a2 == 0 ? 0  : a1/a2; }
static inline uint16_t lean_uint16_mod(uint16_t a1, uint16_t a2) { return a2 == 0 ? a1 : a1%a2; }
static inline uint16_t lean_uint16_land(uint16_t a, uint16_t b) { return a & b; }
static inline uint16_t lean_uint16_lor(uint16_t a, uint16_t b) { return a | b; }
static inline uint16_t lean_uint16_xor(uint16_t a, uint16_t b) { return a ^ b; }
static inline uint16_t lean_uint16_shift_left(uint16_t a, uint16_t b) { return a << (b % 16); }
static inline uint16_t lean_uint16_shift_right(uint16_t a, uint16_t b) { return a >> (b % 16); }
static inline uint16_t lean_uint16_complement(uint16_t a) { return ~a; }
static inline uint16_t lean_uint16_neg(uint16_t a) { return -a; }
static inline uint16_t lean_uint16_log2(uint16_t a) {
    uint16_t res = 0;
    while (a >= 2) {
        res++;
        a /= 2;
    }
    return res;
}
static inline uint8_t lean_uint16_dec_eq(uint16_t a1, uint16_t a2) { return a1 == a2; }
static inline uint8_t lean_uint16_dec_lt(uint16_t a1, uint16_t a2) { return a1 < a2; }
static inline uint8_t lean_uint16_dec_le(uint16_t a1, uint16_t a2) { return a1 <= a2; }

/* UInt16 -> other */
static inline uint8_t lean_uint16_to_uint8(uint16_t a) { return ((uint8_t)a); }
static inline uint32_t lean_uint16_to_uint32(uint16_t a) { return ((uint32_t)a); }
static inline uint64_t lean_uint16_to_uint64(uint16_t a) { return ((uint64_t)a); }
static inline size_t lean_uint16_to_usize(uint16_t a) { return ((size_t)a); }

/* UInt32 */

LEAN_EXPORT uint32_t lean_uint32_of_big_nat(b_lean_obj_arg a);
static inline uint32_t lean_uint32_of_nat(b_lean_obj_arg a) { return lean_is_scalar(a) ? (uint32_t)(lean_unbox(a)) : lean_uint32_of_big_nat(a); }
/* Remark: the following function is used to implement the constructor `UInt32.mk`. We can't annotate constructors with `@&` */
static inline uint32_t lean_uint32_of_nat_mk(lean_obj_arg a) { uint32_t r = lean_uint32_of_nat(a); lean_dec(a); return r; }
static inline lean_obj_res lean_uint32_to_nat(uint32_t a) { return lean_usize_to_nat((size_t)a); }
static inline uint32_t lean_uint32_add(uint32_t a1, uint32_t a2) { return a1+a2; }
static inline uint32_t lean_uint32_sub(uint32_t a1, uint32_t a2) { return a1-a2; }
static inline uint32_t lean_uint32_mul(uint32_t a1, uint32_t a2) { return 1U*a1*a2; }
static inline uint32_t lean_uint32_div(uint32_t a1, uint32_t a2) { return a2 == 0 ? 0  : a1/a2; }
static inline uint32_t lean_uint32_mod(uint32_t a1, uint32_t a2) { return a2 == 0 ? a1 : a1%a2; }
static inline uint32_t lean_uint32_land(uint32_t a, uint32_t b) { return a & b; }
static inline uint32_t lean_uint32_lor(uint32_t a, uint32_t b) { return a | b; }
static inline uint32_t lean_uint32_xor(uint32_t a, uint32_t b) { return a ^ b; }
static inline uint32_t lean_uint32_shift_left(uint32_t a, uint32_t b) { return a << (b % 32); }
static inline uint32_t lean_uint32_shift_right(uint32_t a, uint32_t b) { return a >> (b % 32); }
static inline uint32_t lean_uint32_complement(uint32_t a) { return ~a; }
static inline uint32_t lean_uint32_neg(uint32_t a) { return -a; }
static inline uint32_t lean_uint32_log2(uint32_t a) {
    uint32_t res = 0;
    while (a >= 2) {
        res++;
        a /= 2;
    }
    return res;
}
static inline uint8_t lean_uint32_dec_eq(uint32_t a1, uint32_t a2) { return a1 == a2; }
static inline uint8_t lean_uint32_dec_lt(uint32_t a1, uint32_t a2) { return a1 < a2; }
static inline uint8_t lean_uint32_dec_le(uint32_t a1, uint32_t a2) { return a1 <= a2; }

/* UInt32 -> other */
static inline uint8_t lean_uint32_to_uint8(uint32_t a) { return ((uint8_t)a); }
static inline uint16_t lean_uint32_to_uint16(uint32_t a) { return ((uint16_t)a); }
static inline uint64_t lean_uint32_to_uint64(uint32_t a) { return ((uint64_t)a); }
static inline size_t lean_uint32_to_usize(uint32_t a) { return ((size_t)a); }


/* UInt64 */

LEAN_EXPORT uint64_t lean_uint64_of_big_nat(b_lean_obj_arg a);
static inline uint64_t lean_uint64_of_nat(b_lean_obj_arg a) { return lean_is_scalar(a) ? (uint64_t)(lean_unbox(a)) : lean_uint64_of_big_nat(a); }
/* Remark: the following function is used to implement the constructor `UInt64.mk`. We can't annotate constructors with `@&` */
static inline uint64_t lean_uint64_of_nat_mk(lean_obj_arg a) { uint64_t r = lean_uint64_of_nat(a); lean_dec(a); return r; }
static inline uint64_t lean_uint64_add(uint64_t a1, uint64_t a2) { return a1+a2; }
static inline uint64_t lean_uint64_sub(uint64_t a1, uint64_t a2) { return a1-a2; }
static inline uint64_t lean_uint64_mul(uint64_t a1, uint64_t a2) { return 1U*a1*a2; }
#if !defined(__SIZEOF_INT128__)
static inline uint64_t lean_uint64_add_mod(uint64_t a, uint64_t b, uint64_t modulus) {
    return a >= modulus - b ? a - (modulus - b) : a + b;
}
#endif
static inline uint64_t lean_uint64_mul_mod(uint64_t a, uint64_t b, uint64_t modulus) {
    if (modulus == 0) return a * b;
    if (modulus == 1) return 0;
#if defined(__SIZEOF_INT128__)
    __uint128_t product = (__uint128_t)a * (__uint128_t)b;
    if (product <= UINT64_MAX) return (uint64_t)product % modulus;
    return (uint64_t)(product % modulus);
#else
    /* Double and add keeps every intermediate below modulus without requiring 128-bit words. */
    a %= modulus;
    uint64_t result = 0;
    while (b != 0) {
        if (b & 1) result = lean_uint64_add_mod(result, a, modulus);
        b >>= 1;
        if (b != 0) a = lean_uint64_add_mod(a, a, modulus);
    }
    return result;
#endif
}
static inline uint64_t lean_uint64_mul_hi(uint64_t a, uint64_t b) {
#if defined(__SIZEOF_INT128__)
    return (uint64_t)(((__uint128_t)a * (__uint128_t)b) >> 64);
#else
    /* Modelled and proved correct in `tests/verif/Verif/runtime/Wide.lean`. */
    uint64_t a0 = (uint32_t)a, a1 = a >> 32, b0 = (uint32_t)b, b1 = b >> 32;
    uint64_t p01 = a0 * b1, p10 = a1 * b0;
    uint64_t mid = ((a0 * b0) >> 32) + (uint32_t)p01 + (uint32_t)p10;
    return a1 * b1 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
#endif
}
/* The quotient of `hi * 2^64 + lo` by `d`, wrapped to 64 bits, or `0` if `d = 0`. */
static inline uint64_t lean_uint64_div_wide(uint64_t hi, uint64_t lo, uint64_t d) {
    if (d == 0) return 0;
#if defined(__SIZEOF_INT128__)
    return (uint64_t)((((__uint128_t)hi << 64) | lo) / d);
#else
    /* Modelled and proved correct in `tests/verif/Verif/runtime/Wide.lean`. */
    /* Dropping multiples of `d * 2^64` changes only the quotient's high word. */
    hi %= d;
    for (int i = 0; i < 64; i++) {
        uint64_t top = hi >> 63;
        hi = (hi << 1) | (lo >> 63);
        lo <<= 1;
        if (top || hi >= d) { hi -= d; lo |= 1; }
    }
    return lo;
#endif
}
static inline uint64_t lean_uint64_div(uint64_t a1, uint64_t a2) { return a2 == 0 ? 0  : a1/a2; }
static inline uint64_t lean_uint64_mod(uint64_t a1, uint64_t a2) { return a2 == 0 ? a1 : a1%a2; }
static inline uint64_t lean_uint64_land(uint64_t a, uint64_t b) { return a & b; }
static inline uint64_t lean_uint64_lor(uint64_t a, uint64_t b) { return a | b; }
static inline uint64_t lean_uint64_xor(uint64_t a, uint64_t b) { return a ^ b; }
static inline uint64_t lean_uint64_shift_left(uint64_t a, uint64_t b) { return a << (b % 64); }
static inline uint64_t lean_uint64_shift_right(uint64_t a, uint64_t b) { return a >> (b % 64); }
static inline uint64_t lean_uint64_complement(uint64_t a) { return ~a; }
static inline uint64_t lean_uint64_neg(uint64_t a) { return -a; }
static inline uint64_t lean_uint64_log2(uint64_t a) {
    uint64_t res = 0;
    while (a >= 2) {
        res++;
        a /= 2;
    }
    return res;
}
static inline uint8_t lean_uint64_dec_eq(uint64_t a1, uint64_t a2) { return a1 == a2; }
static inline uint8_t lean_uint64_dec_lt(uint64_t a1, uint64_t a2) { return a1 < a2; }
static inline uint8_t lean_uint64_dec_le(uint64_t a1, uint64_t a2) { return a1 <= a2; }
static inline uint64_t lean_uint64_mix_hash(uint64_t h, uint64_t k) {
    uint64_t m = 0xc6a4a7935bd1e995;
    uint64_t r = 47;
    k *= m;
    k ^= k >> r;
    k ^= m;
    h ^= k;
    h *= m;
    return h;
}
static inline uint32_t lean_uint32_mix_hash(uint32_t h, uint32_t k) {
    k *= 0xcc9e2d51;
    k ^= k >> 15;
    k *= 0x1b873593;
    h ^= k;
    h = (h << 13) | (h >> 19);
    return h * 5 + 0xe6546b64;
}

/* UInt64 -> other */
static inline uint8_t lean_uint64_to_uint8(uint64_t a) { return ((uint8_t)a); }
static inline uint16_t lean_uint64_to_uint16(uint64_t a) { return ((uint16_t)a); }
static inline uint32_t lean_uint64_to_uint32(uint64_t a) { return ((uint32_t)a); }
static inline size_t lean_uint64_to_usize(uint64_t a) { return ((size_t)a); }

/* USize */

LEAN_EXPORT size_t lean_usize_of_big_nat(b_lean_obj_arg a);
static inline size_t lean_usize_of_nat(b_lean_obj_arg a) { return lean_is_scalar(a) ? lean_unbox(a) : lean_usize_of_big_nat(a); }
/* Remark: the following function is used to implement the constructor `USize.mk`. We can't annotate constructors with `@&` */
static inline size_t lean_usize_of_nat_mk(lean_obj_arg a) { size_t r = lean_usize_of_nat(a); lean_dec(a); return r; }
static inline size_t lean_usize_add(size_t a1, size_t a2) { return a1+a2; }
static inline size_t lean_usize_sub(size_t a1, size_t a2) { return a1-a2; }
static inline size_t lean_usize_mul(size_t a1, size_t a2) { return a1*a2; }
static inline size_t lean_usize_div(size_t a1, size_t a2) { return a2 == 0 ? 0  : a1/a2; }
static inline size_t lean_usize_mod(size_t a1, size_t a2) { return a2 == 0 ? a1 : a1%a2; }
static inline size_t lean_usize_land(size_t a, size_t b) { return a & b; }
static inline size_t lean_usize_lor(size_t a, size_t b) { return a | b; }
static inline size_t lean_usize_xor(size_t a, size_t b) { return a ^ b; }
static inline size_t lean_usize_shift_left(size_t a, size_t b) { return a << (b %  (sizeof(size_t) * 8)); }
static inline size_t lean_usize_shift_right(size_t a, size_t b) { return a >> (b % (sizeof(size_t) * 8)); }
static inline size_t lean_usize_complement(size_t a) { return ~a; }
static inline size_t lean_usize_neg(size_t a) { return -a; }
static inline size_t lean_usize_log2(size_t a) {
    size_t res = 0;
    while (a >= 2) {
        res++;
        a /= 2;
    }
    return res;
}
static inline uint8_t lean_usize_dec_eq(size_t a1, size_t a2) { return a1 == a2; }
static inline uint8_t lean_usize_dec_lt(size_t a1, size_t a2) { return a1 < a2; }
static inline uint8_t lean_usize_dec_le(size_t a1, size_t a2) { return a1 <= a2; }



/* usize -> other */
static inline uint8_t lean_usize_to_uint8(size_t a) { return ((uint8_t)a); }
static inline uint16_t lean_usize_to_uint16(size_t a) { return ((uint16_t)a); }
static inline uint32_t lean_usize_to_uint32(size_t a) { return ((uint32_t)a); }
static inline uint64_t lean_usize_to_uint64(size_t a) { return ((uint64_t)a); }

/*
 * Previously we compiled all files with -fwrapv so in the following section all potential UB that
 * may arise from signed overflow is forced to match 2's complement behavior. However, this requires
 * everyone including `lean.h` to also compile with this setting to avoid violating the one
 * definition rule, and also makes it impossible to run the clang sanitizer (which considers
 * -fwrapv a feature for graceful failures, not to mark things as intended).
 *
 * To avoid integer promotion from small unsigned types to `int` in the `mul` functions, we add a
 * `1U *` term as recommended by https://stackoverflow.com/a/31083928/102441. This is optimized out,
 * but forces a cast to _at least_ `unsigned int`, without having to implicitly assume that this is
 * `uint32_t`.
 *
 * We rely on the implementation defined behavior of gcc/clang to apply reduction mod
 * 2^N when casting to an integer type of size N:
 * https://gcc.gnu.org/onlinedocs/gcc/Integers-implementation.html#Integers-implementation
 * Unfortunately LLVM does not yet document their implementation defined behavior but it is
 * most likely fine to rely on the fact that GCC and LLVM match on this:
 * https://github.com/llvm/llvm-project/issues/11644
 */

/* Int8 */
LEAN_EXPORT int8_t lean_int8_of_big_int(b_lean_obj_arg a);
static inline uint8_t lean_int8_of_int(b_lean_obj_arg a) {
    int8_t res;

    if (lean_is_scalar(a)) {
        res = (int8_t)lean_scalar_to_int64(a);
    } else {
        res = lean_int8_of_big_int(a);
    }

    return (uint8_t)res;
}

static inline uint8_t lean_int8_of_nat(b_lean_obj_arg a) {
    int8_t res;

    if (lean_is_scalar(a)) {
        res = (int8_t)lean_unbox(a);
    } else {
        res = lean_int8_of_big_int(a);
    }

    return (uint8_t)res;
}

static inline lean_obj_res lean_int8_to_int(uint8_t a) {
    int8_t arg = (int8_t)a;
    return lean_int64_to_int((int64_t)arg);
}

static inline uint8_t lean_int8_neg(uint8_t a) {
    // do not cast to `int8_t`, as there underflow is undefined behavior
    return -a;
}

static inline uint8_t lean_int8_add(uint8_t a1, uint8_t a2) {
    // do not cast to `int8_t`, as there overflow is undefined behavior
    return a1 + a2;
}

static inline uint8_t lean_int8_sub(uint8_t a1, uint8_t a2) {
    // do not cast to `int8_t`, as there overflow is undefined behavior
    return a1 - a2;
}

static inline uint8_t lean_int8_mul(uint8_t a1, uint8_t a2) {
    // do not cast to `int8_t`, as there overflow is undefined behavior
    return 1U * a1 * a2;
}

static inline uint8_t lean_int8_div(uint8_t a1, uint8_t a2) {
    int8_t lhs = (int8_t)a1;
    int8_t rhs = (int8_t)a2;
    if (rhs == 0) return 0;
    // Widen to 16-bit to avoid x86 idiv overflow trap on INT8_MIN / -1
    return (uint8_t)((int16_t)lhs / (int16_t)rhs);
}

static inline uint8_t lean_int8_mod(uint8_t a1, uint8_t a2) {
    int8_t lhs = (int8_t)a1;
    int8_t rhs = (int8_t)a2;
    if (rhs == 0) return (uint8_t)lhs;
    // Widen to 16-bit to avoid x86 idiv overflow trap on INT8_MIN % -1
    return (uint8_t)((int16_t)lhs % (int16_t)rhs);
}

static inline uint8_t lean_int8_land(uint8_t a1, uint8_t a2) {
    int8_t lhs = (int8_t)a1;
    int8_t rhs = (int8_t)a2;

    return (uint8_t)(lhs & rhs);
}

static inline uint8_t lean_int8_lor(uint8_t a1, uint8_t a2) {
    int8_t lhs = (int8_t)a1;
    int8_t rhs = (int8_t)a2;

    return (uint8_t)(lhs | rhs);
}

static inline uint8_t lean_int8_xor(uint8_t a1, uint8_t a2) {
    int8_t lhs = (int8_t)a1;
    int8_t rhs = (int8_t)a2;

    return (uint8_t)(lhs ^ rhs);
}

static inline uint8_t lean_int8_shift_right(uint8_t a1, uint8_t a2) {
    int8_t lhs = (int8_t)a1;
    int8_t rhs = (((int8_t)a2 % 8) + 8) % 8; // this is smod 8

    return (uint8_t)(lhs >> rhs);
}

static inline uint8_t lean_int8_shift_left(uint8_t a1, uint8_t a2) {
    int8_t rhs = (((int8_t)a2 % 8) + 8) % 8; // this is smod 8

    // do not cast to `int8_t`, as there negative `a1` is undefined behavior
    return a1 << (uint8_t)rhs;
}

static inline uint8_t lean_int8_complement(uint8_t a) {
    int8_t arg = (int8_t)a;

    return (uint8_t)(~arg);
}

static inline uint8_t lean_int8_abs(uint8_t a) {
    // do not cast to `int8_t` to negate, as there underflow is undefined behavior
    return (int8_t)a < 0 ? -a : a;
}

static inline uint8_t lean_int8_dec_eq(uint8_t a1, uint8_t a2) {
    int8_t lhs = (int8_t)a1;
    int8_t rhs = (int8_t)a2;

    return lhs == rhs;
}

static inline uint8_t lean_int8_dec_lt(uint8_t a1, uint8_t a2) {
    int8_t lhs = (int8_t)a1;
    int8_t rhs = (int8_t)a2;

    return lhs < rhs;
}

static inline uint8_t lean_int8_dec_le(uint8_t a1, uint8_t a2) {
    int8_t lhs = (int8_t)a1;
    int8_t rhs = (int8_t)a2;

    return lhs <= rhs;
}

/* Int8 -> other */
static inline uint16_t lean_int8_to_int16(uint8_t a) { return (uint16_t)(int16_t)(int8_t)a; }
static inline uint32_t lean_int8_to_int32(uint8_t a) { return (uint32_t)(int32_t)(int8_t)a; }
static inline uint64_t lean_int8_to_int64(uint8_t a) { return (uint64_t)(int64_t)(int8_t)a; }
static inline size_t lean_int8_to_isize(uint8_t a) { return (size_t)(ptrdiff_t)(int8_t)a; }


/* Int16 */
LEAN_EXPORT int16_t lean_int16_of_big_int(b_lean_obj_arg a);
static inline uint16_t lean_int16_of_int(b_lean_obj_arg a) {
    int16_t res;

    if (lean_is_scalar(a)) {
        res = (int16_t)lean_scalar_to_int64(a);
    } else {
        res = lean_int16_of_big_int(a);
    }

    return (uint16_t)res;
}

static inline uint16_t lean_int16_of_nat(b_lean_obj_arg a) {
    int16_t res;

    if (lean_is_scalar(a)) {
        res = (int16_t)lean_unbox(a);
    } else {
        res = lean_int16_of_big_int(a);
    }

    return (uint16_t)res;
}

static inline lean_obj_res lean_int16_to_int(uint16_t a) {
    int16_t arg = (int16_t)a;
    return lean_int64_to_int((int64_t)arg);
}

static inline uint16_t lean_int16_neg(uint16_t a) {
    // do not cast to `int16_t`, as there underflow is undefined behavior
    return -a;
}

static inline uint16_t lean_int16_add(uint16_t a1, uint16_t a2) {
    // do not cast to `int16_t`, as there overflow is undefined behavior
    return a1 + a2;
}

static inline uint16_t lean_int16_sub(uint16_t a1, uint16_t a2) {
    // do not cast to `int16_t`, as there overflow is undefined behavior
    return a1 - a2;
}

static inline uint16_t lean_int16_mul(uint16_t a1, uint16_t a2) {
    // do not cast to `int16_t`, as there overflow is undefined behavior
    return 1U * a1 * a2;
}

static inline uint16_t lean_int16_div(uint16_t a1, uint16_t a2) {
    int16_t lhs = (int16_t)a1;
    int16_t rhs = (int16_t)a2;
    if (rhs == 0) return 0;
    // Widen to 32-bit to avoid x86 idiv overflow trap on INT16_MIN / -1
    return (uint16_t)((int32_t)lhs / (int32_t)rhs);
}

static inline uint16_t lean_int16_mod(uint16_t a1, uint16_t a2) {
    int16_t lhs = (int16_t)a1;
    int16_t rhs = (int16_t)a2;
    if (rhs == 0) return (uint16_t)lhs;
    // Widen to 32-bit to avoid x86 idiv overflow trap on INT16_MIN % -1
    return (uint16_t)((int32_t)lhs % (int32_t)rhs);
}

static inline uint16_t lean_int16_land(uint16_t a1, uint16_t a2) {
    int16_t lhs = (int16_t)a1;
    int16_t rhs = (int16_t)a2;

    return (uint16_t)(lhs & rhs);
}

static inline uint16_t lean_int16_lor(uint16_t a1, uint16_t a2) {
    int16_t lhs = (int16_t)a1;
    int16_t rhs = (int16_t)a2;

    return (uint16_t)(lhs | rhs);
}

static inline uint16_t lean_int16_xor(uint16_t a1, uint16_t a2) {
    int16_t lhs = (int16_t)a1;
    int16_t rhs = (int16_t)a2;

    return (uint16_t)(lhs ^ rhs);
}

static inline uint16_t lean_int16_shift_right(uint16_t a1, uint16_t a2) {
    int16_t lhs = (int16_t)a1;
    int16_t rhs = (((int16_t)a2 % 16) + 16) % 16; // this is smod 16

    return (uint16_t)(lhs >> rhs);
}

static inline uint16_t lean_int16_shift_left(uint16_t a1, uint16_t a2) {
    int16_t rhs = (((int16_t)a2 % 16) + 16) % 16; // this is smod 16

    // do not cast to `int16_t`, as there negative `a1` is undefined behavior
    return a1 << (uint16_t)rhs;
}

static inline uint16_t lean_int16_complement(uint16_t a) {
    int16_t arg = (int16_t)a;

    return (uint16_t)(~arg);
}

static inline uint16_t lean_int16_abs(uint16_t a) {
    // do not cast to `int16_t` to negate, as there underflow is undefined behavior
    return (int16_t)a < 0 ? -a : a;
}

static inline uint8_t lean_int16_dec_eq(uint16_t a1, uint16_t a2) {
    int16_t lhs = (int16_t)a1;
    int16_t rhs = (int16_t)a2;

    return lhs == rhs;
}

static inline uint8_t lean_int16_dec_lt(uint16_t a1, uint16_t a2) {
    int16_t lhs = (int16_t)a1;
    int16_t rhs = (int16_t)a2;

    return lhs < rhs;
}

static inline uint8_t lean_int16_dec_le(uint16_t a1, uint16_t a2) {
    int16_t lhs = (int16_t)a1;
    int16_t rhs = (int16_t)a2;

    return lhs <= rhs;
}

/* Int16 -> other */
static inline uint8_t lean_int16_to_int8(uint16_t a) { return (uint8_t)(int8_t)(int16_t)a; }
static inline uint32_t lean_int16_to_int32(uint16_t a) { return (uint32_t)(int32_t)(int16_t)a; }
static inline uint64_t lean_int16_to_int64(uint16_t a) { return (uint64_t)(int64_t)(int16_t)a; }
static inline size_t lean_int16_to_isize(uint16_t a) { return (size_t)(ptrdiff_t)(int16_t)a; }

/* Int32 */
LEAN_EXPORT int32_t lean_int32_of_big_int(b_lean_obj_arg a);
static inline uint32_t lean_int32_of_int(b_lean_obj_arg a) {
    int32_t res;

    if (lean_is_scalar(a)) {
        res = (int32_t)lean_scalar_to_int64(a);
    } else {
        res = lean_int32_of_big_int(a);
    }

    return (uint32_t)res;
}

static inline uint32_t lean_int32_of_nat(b_lean_obj_arg a) {
    int32_t res;

    if (lean_is_scalar(a)) {
        res = (int32_t)lean_unbox(a);
    } else {
        res = lean_int32_of_big_int(a);
    }

    return (uint32_t)res;
}

static inline lean_obj_res lean_int32_to_int(uint32_t a) {
    int32_t arg = (int32_t)a;
    return lean_int64_to_int((int64_t)arg);
}

static inline uint32_t lean_int32_neg(uint32_t a) {
    // do not cast to `int32_t`, as there underflow is undefined behavior
    return -a;
}

static inline uint32_t lean_int32_add(uint32_t a1, uint32_t a2) {
    // do not cast to `int32_t`, as there overflow is undefined behavior
    return a1 + a2;
}

static inline uint32_t lean_int32_sub(uint32_t a1, uint32_t a2) {
    // do not cast to `int32_t`, as there overflow is undefined behavior
    return a1 - a2;
}

static inline uint32_t lean_int32_mul(uint32_t a1, uint32_t a2) {
    // do not cast to `int32_t`, as there overflow is undefined behavior
    return 1U * a1 * a2;
}

static inline uint32_t lean_int32_div(uint32_t a1, uint32_t a2) {
    int32_t lhs = (int32_t)a1;
    int32_t rhs = (int32_t)a2;
    if (rhs == 0) return 0;
    // Widen to 64-bit to avoid x86 idiv overflow trap on INT32_MIN / -1
    return (uint32_t)((int64_t)lhs / (int64_t)rhs);
}

static inline uint32_t lean_int32_mod(uint32_t a1, uint32_t a2) {
    int32_t lhs = (int32_t)a1;
    int32_t rhs = (int32_t)a2;
    if (rhs == 0) return (uint32_t)lhs;
    // Widen to 64-bit to avoid x86 idiv overflow trap on INT32_MIN % -1
    return (uint32_t)((int64_t)lhs % (int64_t)rhs);
}

static inline uint32_t lean_int32_land(uint32_t a1, uint32_t a2) {
    int32_t lhs = (int32_t)a1;
    int32_t rhs = (int32_t)a2;

    return (uint32_t)(lhs & rhs);
}

static inline uint32_t lean_int32_lor(uint32_t a1, uint32_t a2) {
    int32_t lhs = (int32_t)a1;
    int32_t rhs = (int32_t)a2;

    return (uint32_t)(lhs | rhs);
}

static inline uint32_t lean_int32_xor(uint32_t a1, uint32_t a2) {
    int32_t lhs = (int32_t)a1;
    int32_t rhs = (int32_t)a2;

    return (uint32_t)(lhs ^ rhs);
}

static inline uint32_t lean_int32_shift_right(uint32_t a1, uint32_t a2) {
    int32_t lhs = (int32_t)a1;
    int32_t rhs = (((int32_t)a2 % 32) + 32) % 32; // this is smod 32

    return (uint32_t)(lhs >> rhs);
}

static inline uint32_t lean_int32_shift_left(uint32_t a1, uint32_t a2) {
    int32_t rhs = (((int32_t)a2 % 32) + 32) % 32; // this is smod 32

    // do not cast to `int32_t`, as there negative `a1` is undefined behavior
    return a1 << (uint32_t)rhs;
}

static inline uint32_t lean_int32_complement(uint32_t a) {
    int32_t arg = (int32_t)a;

    return (uint32_t)(~arg);
}

static inline uint32_t lean_int32_abs(uint32_t a) {
    // do not cast to `int32_t` to negate, as there underflow is undefined behavior
    return (int32_t)a < 0 ? -a : a;
}

static inline uint8_t lean_int32_dec_eq(uint32_t a1, uint32_t a2) {
    int32_t lhs = (int32_t)a1;
    int32_t rhs = (int32_t)a2;

    return lhs == rhs;
}

static inline uint8_t lean_int32_dec_lt(uint32_t a1, uint32_t a2) {
    int32_t lhs = (int32_t)a1;
    int32_t rhs = (int32_t)a2;

    return lhs < rhs;
}

static inline uint8_t lean_int32_dec_le(uint32_t a1, uint32_t a2) {
    int32_t lhs = (int32_t)a1;
    int32_t rhs = (int32_t)a2;

    return lhs <= rhs;
}

/* Int32 -> other */
static inline uint8_t lean_int32_to_int8(uint32_t a) { return (uint8_t)(int8_t)(int32_t)a; }
static inline uint16_t lean_int32_to_int16(uint32_t a) { return (uint16_t)(int16_t)(int32_t)a; }
static inline uint64_t lean_int32_to_int64(uint32_t a) { return (uint64_t)(int64_t)(int32_t)a; }
static inline size_t lean_int32_to_isize(uint32_t a) { return (size_t)(ptrdiff_t)(int32_t)a; }

/* Int64 */
LEAN_EXPORT int64_t lean_int64_of_big_int(b_lean_obj_arg a);
static inline uint64_t lean_int64_of_int(b_lean_obj_arg a) {
    int64_t res;

    if (lean_is_scalar(a)) {
        res = lean_scalar_to_int64(a);
    } else {
        res = lean_int64_of_big_int(a);
    }

    return (uint64_t)res;
}

static inline uint64_t lean_int64_of_nat(b_lean_obj_arg a) {
    int64_t res;

    if (lean_is_scalar(a)) {
        res = (int64_t)lean_unbox(a);
    } else {
        res = lean_int64_of_big_int(a);
    }

    return (uint64_t)res;
}

static inline lean_obj_res lean_int64_to_int_sint(uint64_t a) {
    int64_t arg = (int64_t)a;
    return lean_int64_to_int(arg);
}

static inline uint64_t lean_int64_neg(uint64_t a) {
    // do not cast to `int64_t`, as there underflow is undefined behavior
    return -a;
}

static inline uint64_t lean_int64_add(uint64_t a1, uint64_t a2) {
    // do not cast to `int64_t`, as there overflow is undefined behavior
    return a1 + a2;
}

static inline uint64_t lean_int64_sub(uint64_t a1, uint64_t a2) {
    // do not cast to `int64_t`, as there overflow is undefined behavior
    return a1 - a2;
}

static inline uint64_t lean_int64_mul(uint64_t a1, uint64_t a2) {
    // do not cast to `int64_t`, as there overflow is undefined behavior
    return 1U * a1 * a2;
}

static inline uint64_t lean_int64_div(uint64_t a1, uint64_t a2) {
    int64_t lhs = (int64_t)a1;
    int64_t rhs = (int64_t)a2;
    if (rhs == 0) return 0;
    // Check for overflow: INT64_MIN / -1 would trap on x86 idiv
    if (lhs == INT64_MIN && rhs == -1) return (uint64_t)INT64_MIN;
    return (uint64_t)(lhs / rhs);
}

static inline uint64_t lean_int64_mod(uint64_t a1, uint64_t a2) {
    int64_t lhs = (int64_t)a1;
    int64_t rhs = (int64_t)a2;
    if (rhs == 0) return (uint64_t)lhs;
    // Check for overflow: INT64_MIN % -1 would trap on x86 idiv
    if (lhs == INT64_MIN && rhs == -1) return 0;
    return (uint64_t)(lhs % rhs);
}

static inline uint64_t lean_int64_land(uint64_t a1, uint64_t a2) {
    int64_t lhs = (int64_t)a1;
    int64_t rhs = (int64_t)a2;

    return (uint64_t)(lhs & rhs);
}

static inline uint64_t lean_int64_lor(uint64_t a1, uint64_t a2) {
    int64_t lhs = (int64_t)a1;
    int64_t rhs = (int64_t)a2;

    return (uint64_t)(lhs | rhs);
}

static inline uint64_t lean_int64_xor(uint64_t a1, uint64_t a2) {
    int64_t lhs = (int64_t)a1;
    int64_t rhs = (int64_t)a2;

    return (uint64_t)(lhs ^ rhs);
}

static inline uint64_t lean_int64_shift_right(uint64_t a1, uint64_t a2) {
    int64_t lhs = (int64_t)a1;
    int64_t rhs = (((int64_t)a2 % 64) + 64) % 64; // this is smod 64

    return (uint64_t)(lhs >> rhs);
}

static inline uint64_t lean_int64_shift_left(uint64_t a1, uint64_t a2) {
    int64_t rhs = (((int64_t)a2 % 64) + 64) % 64; // this is smod 64

    // do not cast to `int64_t`, as there negative `a1` is undefined behavior
    return a1 << (uint64_t)rhs;
}

static inline uint64_t lean_int64_complement(uint64_t a) {
    int64_t arg = (int64_t)a;

    return (uint64_t)(~arg);
}

static inline uint64_t lean_int64_abs(uint64_t a) {
    // do not cast to `int32_t` to negate, as there underflow is undefined behavior
    return (int64_t)a < 0 ? -a : a;
}

static inline uint8_t lean_int64_dec_eq(uint64_t a1, uint64_t a2) {
    int64_t lhs = (int64_t)a1;
    int64_t rhs = (int64_t)a2;

    return lhs == rhs;
}

static inline uint8_t lean_int64_dec_lt(uint64_t a1, uint64_t a2) {
    int64_t lhs = (int64_t)a1;
    int64_t rhs = (int64_t)a2;

    return lhs < rhs;
}

static inline uint8_t lean_int64_dec_le(uint64_t a1, uint64_t a2) {
    int64_t lhs = (int64_t)a1;
    int64_t rhs = (int64_t)a2;

    return lhs <= rhs;
}

/* Int64 -> other */
static inline uint8_t lean_int64_to_int8(uint64_t a) { return (uint8_t)(int8_t)(int64_t)a; }
static inline uint16_t lean_int64_to_int16(uint64_t a) { return (uint16_t)(int16_t)(int64_t)a; }
static inline uint32_t lean_int64_to_int32(uint64_t a) { return (uint32_t)(int32_t)(int64_t)a; }
static inline size_t lean_int64_to_isize(uint64_t a) { return (size_t)(ptrdiff_t)(int64_t)a; }

/* ISize */
LEAN_EXPORT ptrdiff_t lean_isize_of_big_int(b_lean_obj_arg a);
static inline size_t lean_isize_of_int(b_lean_obj_arg a) {
    ptrdiff_t res;

    if (lean_is_scalar(a)) {
        res = (ptrdiff_t)lean_scalar_to_int64(a);
    } else {
        res = lean_isize_of_big_int(a);
    }

    return (size_t)res;
}

static inline size_t lean_isize_of_nat(b_lean_obj_arg a) {
    ptrdiff_t res;

    if (lean_is_scalar(a)) {
        res = (ptrdiff_t)lean_unbox(a);
    } else {
        res = lean_isize_of_big_int(a);
    }

    return (size_t)res;
}

static inline lean_obj_res lean_isize_to_int(size_t a) {
    ptrdiff_t arg = (ptrdiff_t)a;
    return lean_int64_to_int((int64_t)arg);
}

static inline size_t lean_isize_neg(size_t a) {
    // do not cast to `ptrdiff_t`, as there underflow is undefined behavior
    return -a;
}

static inline size_t lean_isize_add(size_t a1, size_t a2) {
    // do not cast to `ptrdiff_t`, as there overflow is undefined behavior
    return a1 + a2;
}

static inline size_t lean_isize_sub(size_t a1, size_t a2) {
    // do not cast to `ptrdiff_t`, as there overflow is undefined behavior
    return a1 - a2;
}

static inline size_t lean_isize_mul(size_t a1, size_t a2) {
    // do not cast to `ptrdiff_t`, as there overflow is undefined behavior
    return 1U * a1 * a2;
}

static inline size_t lean_isize_div(size_t a1, size_t a2) {
    ptrdiff_t lhs = (ptrdiff_t)a1;
    ptrdiff_t rhs = (ptrdiff_t)a2;
    if (rhs == 0) return 0;
    // Check for overflow: PTRDIFF_MIN / -1 would trap on x86 idiv
    if (lhs == PTRDIFF_MIN && rhs == -1) return (size_t)PTRDIFF_MIN;
    return (size_t)(lhs / rhs);
}

static inline size_t lean_isize_mod(size_t a1, size_t a2) {
    ptrdiff_t lhs = (ptrdiff_t)a1;
    ptrdiff_t rhs = (ptrdiff_t)a2;
    if (rhs == 0) return (size_t)lhs;
    // Check for overflow: PTRDIFF_MIN / -1 would trap on x86 idiv
    if (lhs == PTRDIFF_MIN && rhs == -1) return 0;
    return (size_t)(lhs % rhs);
}

static inline size_t lean_isize_land(size_t a1, size_t a2) {
    ptrdiff_t lhs = (ptrdiff_t)a1;
    ptrdiff_t rhs = (ptrdiff_t)a2;

    return (size_t)(lhs & rhs);
}

static inline size_t lean_isize_lor(size_t a1, size_t a2) {
    ptrdiff_t lhs = (ptrdiff_t)a1;
    ptrdiff_t rhs = (ptrdiff_t)a2;

    return (size_t)(lhs | rhs);
}

static inline size_t lean_isize_xor(size_t a1, size_t a2) {
    ptrdiff_t lhs = (ptrdiff_t)a1;
    ptrdiff_t rhs = (ptrdiff_t)a2;

    return (size_t)(lhs ^ rhs);
}

static inline size_t lean_isize_shift_right(size_t a1, size_t a2) {
    ptrdiff_t lhs = (ptrdiff_t)a1;
    ptrdiff_t size = sizeof(ptrdiff_t) * 8;
    ptrdiff_t rhs = (((ptrdiff_t)a2 % size) + size) % size; // this is smod

    return (size_t)(lhs >> rhs);
}

static inline size_t lean_isize_shift_left(size_t a1, size_t a2) {
    ptrdiff_t size = sizeof(ptrdiff_t) * 8;
    ptrdiff_t rhs = (((ptrdiff_t)a2 % size) + size) % size; // this is smod

    // do not cast to `int64_t`, as there negative `a1` is undefined behavior
    return a1 << (size_t)rhs;
}

static inline size_t lean_isize_complement(size_t a) {
    ptrdiff_t arg = (ptrdiff_t)a;

    return (size_t)(~arg);
}

static inline size_t lean_isize_abs(size_t a) {
    // do not cast to `ptrdiff_t` to negate, as there underflow is undefined behavior
    return (ptrdiff_t)a < 0 ? -a : a;
}

static inline uint8_t lean_isize_dec_eq(size_t a1, size_t a2) {
    ptrdiff_t lhs = (ptrdiff_t)a1;
    ptrdiff_t rhs = (ptrdiff_t)a2;

    return lhs == rhs;
}

static inline uint8_t lean_isize_dec_lt(size_t a1, size_t a2) {
    ptrdiff_t lhs = (ptrdiff_t)a1;
    ptrdiff_t rhs = (ptrdiff_t)a2;

    return lhs < rhs;
}

static inline uint8_t lean_isize_dec_le(size_t a1, size_t a2) {
    ptrdiff_t lhs = (ptrdiff_t)a1;
    ptrdiff_t rhs = (ptrdiff_t)a2;

    return lhs <= rhs;
}

/* ISize -> other */
static inline uint8_t lean_isize_to_int8(size_t a) { return (uint8_t)(int8_t)(ptrdiff_t)a; }
static inline uint16_t lean_isize_to_int16(size_t a) { return (uint16_t)(int16_t)(ptrdiff_t)a; }
static inline uint32_t lean_isize_to_int32(size_t a) { return (uint32_t)(int32_t)(ptrdiff_t)a; }
static inline uint64_t lean_isize_to_int64(size_t a) { return (uint64_t)(int64_t)(ptrdiff_t)a; }

/* Float */

LEAN_EXPORT lean_obj_res lean_float_to_string(double a);
LEAN_EXPORT double lean_float_scaleb(double a, b_lean_obj_arg b);
LEAN_EXPORT uint8_t lean_float_isnan(double a);
LEAN_EXPORT uint8_t lean_float_isfinite(double a);
LEAN_EXPORT uint8_t lean_float_isinf(double a);
LEAN_EXPORT lean_obj_res lean_float_frexp(double a);

/* Float32 */

LEAN_EXPORT lean_obj_res lean_float32_to_string(float a);
LEAN_EXPORT float lean_float32_scaleb(float a, b_lean_obj_arg b);
LEAN_EXPORT uint8_t lean_float32_isnan(float a);
LEAN_EXPORT uint8_t lean_float32_isfinite(float a);
LEAN_EXPORT uint8_t lean_float32_isinf(float a);
LEAN_EXPORT lean_obj_res lean_float32_frexp(float a);

/* Boxing primitives */

static inline lean_obj_res lean_box_uint32(uint32_t v) {
    if (sizeof(void*) == 4) {
        /* 32-bit implementation */
        lean_obj_res r = lean_alloc_ctor(0, 0, sizeof(uint32_t));
        lean_ctor_set_uint32(r, 0, v);
        return r;
    } else {
        /* 64-bit implementation */
        return lean_box(v);
    }
}

static inline unsigned lean_unbox_uint32(b_lean_obj_arg o) {
    if (sizeof(void*) == 4) {
        /* 32-bit implementation */
        return lean_ctor_get_uint32(o, 0);
    } else {
        /* 64-bit implementation */
        return lean_unbox(o);
    }
}

static inline lean_obj_res lean_box_uint64(uint64_t v) {
    lean_obj_res r = lean_alloc_ctor(0, 0, sizeof(uint64_t));
    lean_ctor_set_uint64(r, 0, v);
    return r;
}

/* Older compilers assume lean_box_uint64 always returns a heap pointer. */
static inline lean_obj_res lean_box_uint64_tagged(uint64_t v) {
    if (LEAN_LIKELY(v <= LEAN_MAX_SMALL_NAT)) return lean_box((size_t)v);
    return lean_box_uint64(v);
}

static inline uint64_t lean_unbox_uint64(b_lean_obj_arg o) {
    if (LEAN_LIKELY(lean_is_scalar(o))) return lean_unbox(o);
    return lean_ctor_get_uint64(o, 0);
}

static inline lean_obj_res lean_box_usize(size_t v) {
    if (LEAN_LIKELY(v <= LEAN_MAX_SMALL_NAT)) return lean_box(v);
    lean_obj_res r = lean_alloc_ctor(0, 0, sizeof(size_t));
    lean_ctor_set_usize(r, 0, v);
    return r;
}

static inline size_t lean_unbox_usize(b_lean_obj_arg o) {
    if (LEAN_LIKELY(lean_is_scalar(o))) return lean_unbox(o);
    return lean_ctor_get_usize(o, 0);
}

static inline lean_obj_res lean_box_float(double v) {
    lean_obj_res r = lean_alloc_ctor(0, 0, sizeof(double)); // NOLINT
    lean_ctor_set_float(r, 0, v);
    return r;
}

static inline double lean_unbox_float(b_lean_obj_arg o) {
    return lean_ctor_get_float(o, 0);
}

static inline lean_obj_res lean_box_float32(float v) {
    lean_obj_res r = lean_alloc_ctor(0, 0, sizeof(float)); // NOLINT
    lean_ctor_set_float32(r, 0, v);
    return r;
}

static inline float lean_unbox_float32(b_lean_obj_arg o) {
    return lean_ctor_get_float32(o, 0);
}

/* Debugging helper functions */

LEAN_EXPORT lean_object * lean_dbg_trace(lean_obj_arg s, lean_obj_arg fn);
LEAN_EXPORT lean_object * lean_dbg_sleep(uint32_t ms, lean_obj_arg fn);
LEAN_EXPORT lean_object * lean_dbg_trace_if_shared(b_lean_obj_arg s, lean_obj_arg a);

/* IO Helper functions */

LEAN_EXPORT lean_obj_res lean_decode_io_error(int errnum, b_lean_obj_arg fname);
LEAN_EXPORT lean_obj_res lean_decode_uv_error(int errnum, b_lean_obj_arg fname);

static inline lean_obj_res lean_io_mk_world() { return lean_box(0); }

static inline lean_obj_res lean_void_mk(lean_obj_arg a) {
    lean_dec(a);
    return lean_box(0);
}

static inline bool lean_io_result_is_ok(b_lean_obj_arg r) { return lean_ptr_tag(r) == 0; }
static inline bool lean_io_result_is_error(b_lean_obj_arg r) { return lean_ptr_tag(r) == 1; }
static inline b_lean_obj_res lean_io_result_get_value(b_lean_obj_arg r) { assert(lean_io_result_is_ok(r)); return lean_ctor_get(r, 0); }
static inline b_lean_obj_res lean_io_result_get_error(b_lean_obj_arg r) { assert(lean_io_result_is_error(r)); return lean_ctor_get(r, 0); }

static inline lean_obj_res lean_io_result_take_value(lean_obj_arg r) {
    assert(lean_io_result_is_ok(r));
    lean_object* v = lean_ctor_get(r, 0);
    if (LEAN_LIKELY(lean_is_exclusive(r))) {
        lean_free_ctor(r);
    } else {
        lean_inc(v);
        lean_dec_ref(r);
    }
    return v;
}

LEAN_EXPORT void lean_io_result_show_error(b_lean_obj_arg r);
LEAN_EXPORT void lean_io_mark_end_initialization(void);
static inline lean_obj_res lean_io_result_mk_ok(lean_obj_arg a) {
    lean_object * r = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(r, 0, a);
    return r;
}
static inline lean_obj_res lean_io_result_mk_error(lean_obj_arg e) {
    lean_object * r = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(r, 0, e);
    return r;
}

LEAN_EXPORT lean_obj_res lean_mk_io_error_already_exists(uint32_t, lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_mk_io_error_already_exists_file(lean_obj_arg, uint32_t, lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_mk_io_error_eof(lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_mk_io_error_hardware_fault(uint32_t, lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_mk_io_error_illegal_operation(uint32_t, lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_mk_io_error_inappropriate_type(uint32_t, lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_mk_io_error_inappropriate_type_file(lean_obj_arg, uint32_t, lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_mk_io_error_interrupted(lean_obj_arg, uint32_t, lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_mk_io_error_invalid_argument(uint32_t, lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_mk_io_error_invalid_argument_file(lean_obj_arg, uint32_t, lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_mk_io_error_no_file_or_directory(lean_obj_arg, uint32_t, lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_mk_io_error_no_such_thing(uint32_t, lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_mk_io_error_no_such_thing_file(lean_obj_arg, uint32_t, lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_mk_io_error_other_error(uint32_t, lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_mk_io_error_permission_denied(uint32_t, lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_mk_io_error_permission_denied_file(lean_obj_arg, uint32_t, lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_mk_io_error_protocol_error(uint32_t, lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_mk_io_error_resource_busy(uint32_t, lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_mk_io_error_resource_exhausted(uint32_t, lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_mk_io_error_resource_exhausted_file(lean_obj_arg, uint32_t, lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_mk_io_error_resource_vanished(uint32_t, lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_mk_io_error_time_expired(uint32_t, lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_mk_io_error_unsatisfied_constraints(uint32_t, lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_mk_io_error_unsupported_operation(uint32_t, lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_mk_io_user_error(lean_obj_arg str);


/* ST Ref primitives */
LEAN_EXPORT lean_obj_res lean_st_mk_ref(lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_st_ref_get(b_lean_obj_arg);

/* A boxed scalar has no RC token to acquire. A null slot belongs to an
   outstanding take or exchange, so use the usual synchronization in that case. */
static inline lean_obj_res lean_st_ref_get_scalar(b_lean_obj_arg ref) {
    LEAN_USING_STD
    lean_object * value = atomic_load((_Atomic(lean_object *) *)&lean_to_ref(ref)->m_value);
    if (LEAN_UNLIKELY(value == NULL)) return lean_st_ref_get(ref);
    assert(lean_is_scalar(value));
    return value;
}

/* Valid until the next write to this local reference. Shared and persistent
   references require the synchronized snapshot protocol in lean_st_ref_get. */
static inline b_lean_obj_res lean_st_ref_get_borrowed(b_lean_obj_arg ref) {
    assert(lean_is_st(ref));
    lean_object * value = lean_to_ref(ref)->m_value;
    if (LEAN_UNLIKELY(value == NULL)) lean_internal_panic("null reference read");
    return value;
}

LEAN_EXPORT lean_obj_res lean_st_ref_put(b_lean_obj_arg, lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_st_ref_take(b_lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_st_ref_swap(b_lean_obj_arg, lean_obj_arg);

static inline lean_obj_res lean_st_ref_get_local(b_lean_obj_arg ref) {
    lean_object * value = lean_st_ref_get_borrowed(ref);
    lean_inc(value);
    return value;
}

static inline lean_obj_res lean_st_ref_take_local(b_lean_obj_arg ref) {
    lean_object * value = lean_st_ref_get_borrowed(ref);
    lean_to_ref(ref)->m_value = NULL;
    return value;
}

static inline lean_obj_res lean_st_ref_put_local(b_lean_obj_arg ref, lean_obj_arg value) {
    assert(lean_is_st(ref));
    lean_object * old = lean_to_ref(ref)->m_value;
    if (old != NULL) lean_dec(old);
    lean_to_ref(ref)->m_value = value;
    return lean_box(0);
}

/* Shared and persistent references must retain the runtime's synchronized access protocol. */
static inline lean_obj_res lean_st_ref_get_inline(b_lean_obj_arg ref) {
    return LEAN_LIKELY(lean_is_st(ref)) ? lean_st_ref_get_local(ref) : lean_st_ref_get(ref);
}

static inline lean_obj_res lean_st_ref_take_inline(b_lean_obj_arg ref) {
    return LEAN_LIKELY(lean_is_st(ref)) ? lean_st_ref_take_local(ref) : lean_st_ref_take(ref);
}

static inline lean_obj_res lean_st_ref_put_inline(b_lean_obj_arg ref, lean_obj_arg value) {
    return LEAN_LIKELY(lean_is_st(ref)) ? lean_st_ref_put_local(ref, value) : lean_st_ref_put(ref, value);
}

/* pointer address unsafe primitive  */
static inline size_t lean_ptr_addr(b_lean_obj_arg a) { return (size_t)a; }

/* Name primitives */
LEAN_EXPORT uint8_t lean_name_eq_cold(b_lean_obj_arg n1, b_lean_obj_arg n2);

static inline uint64_t lean_name_hash_ptr(b_lean_obj_arg n) {
    assert(!lean_is_scalar(n));
    return lean_ctor_get_uint64(n, sizeof(lean_object*)*2);
}

static inline uint8_t lean_name_eq(b_lean_obj_arg n1, b_lean_obj_arg n2) {
    if (n1 == n2) return true;
    // The only scalar name is anonymous.
    if (lean_is_scalar(n1) != lean_is_scalar(n2) ||
        lean_name_hash_ptr(n1) != lean_name_hash_ptr(n2))
        return false;
    return lean_name_eq_cold(n1, n2);
}

static inline uint64_t lean_name_hash(b_lean_obj_arg n) {
    if (lean_is_scalar(n))
        return 1723;
    else
        return lean_name_hash_ptr(n);
}

/* float primitives */

// Here is how casting a float to an integral type works according to the standard:
// * Separate the float into integral parts and fractional parts. The fractional part
//   has the same sign as the float, so the integral part is the result of rounding the
//   float towards zero.
// * If the integral part fits into the target type, that is the result of the cast.
// * Otherwise, the result is undefined behavior.
static inline uint8_t lean_float_to_uint8(double a) {
    return 0. <= a ? (a < 256. ? (uint8_t)a : UINT8_MAX) : 0;
}
static inline uint16_t lean_float_to_uint16(double a) {
    return 0. <= a ? (a < 65536. ? (uint16_t)a : UINT16_MAX) : 0;
}
static inline uint32_t lean_float_to_uint32(double a) {
    return 0. <= a ? (a < 4294967296. ? (uint32_t)a : UINT32_MAX) : 0;
}
static inline uint64_t lean_float_to_uint64(double a) {
    return 0. <= a ? (a < 18446744073709551616. ? (uint64_t)a : UINT64_MAX) : 0;
}
static inline size_t lean_float_to_usize(double a) {
    if (sizeof(size_t) == sizeof(uint64_t)) // NOLINT
        return (size_t) lean_float_to_uint64(a); // NOLINT
    else
        return (size_t) lean_float_to_uint32(a); // NOLINT
}
static inline uint8_t lean_float_to_int8(double a) {
    int8_t result;
    if (lean_float_isnan(a)) result = 0;
    else result = -129. < a ? (a < 128. ? (int8_t)a : INT8_MAX) : INT8_MIN;
    return (uint8_t)result;
}
static inline uint16_t lean_float_to_int16(double a) {
    int16_t result;
    if (lean_float_isnan(a)) result = 0;
    else result = -32769. < a ? (a < 32768. ? (int16_t)a : INT16_MAX) : INT16_MIN;
    return (uint16_t)result;
}
static inline uint32_t lean_float_to_int32(double a) {
    int32_t result;
    if (lean_float_isnan(a)) result = 0;
    else result = -2147483649. < a ? (a < 2147483648. ? (int32_t)a : INT32_MAX) : INT32_MIN;
    return (uint32_t)result;
}
static inline uint64_t lean_float_to_int64(double a) {
    int64_t result;
    if (lean_float_isnan(a)) result = 0;
    else result = -9223372036854775809. < a ? (a < 9223372036854775808. ? (int64_t)a : INT64_MAX) : INT64_MIN;
    return (uint64_t)result;
}
static inline size_t lean_float_to_isize(double a) {
    if (sizeof(size_t) == sizeof(uint64_t)) {
        ptrdiff_t result;
        if (lean_float_isnan(a)) result = 0;
        else result = -9223372036854775809. < a ? (a < 9223372036854775808. ? (ptrdiff_t)a : INT64_MAX) : INT64_MIN;
        return (size_t)result;
    } else {
        ptrdiff_t result;
        if (lean_float_isnan(a)) result = 0;
        else result = -2147483649. < a ? (a < 2147483648. ? (ptrdiff_t)a : INT32_MAX) : INT32_MIN;
        return (size_t)result;
    }
}
static inline double lean_float_of_bits(uint64_t u) {
    double r;
    __builtin_memcpy(&r, &u, sizeof(r));
    return __builtin_isnan(r) ? __builtin_nan("") : r;
}
LEAN_EXPORT uint64_t lean_float_to_bits(double d);
static inline double lean_float_add(double a, double b) { return a + b; }
static inline double lean_float_sub(double a, double b) { return a - b; }
static inline double lean_float_mul(double a, double b) { return a * b; }
static inline double lean_float_div(double a, double b) { return a / b; }
static inline double lean_float_negate(double a) { return -a; }
static inline uint8_t lean_float_beq(double a, double b) { return a == b; }
static inline uint8_t lean_float_decLe(double a, double b) { return a <= b; }
static inline uint8_t lean_float_decLt(double a, double b) { return a < b; }
static inline double lean_uint8_to_float(uint8_t a) { return (double) a; }
static inline double lean_uint16_to_float(uint16_t a) { return (double) a; }
static inline double lean_uint32_to_float(uint32_t a) { return (double) a; }
static inline double lean_uint64_to_float(uint64_t a) { return (double) a; }
static inline double lean_usize_to_float(size_t a) { return (double) a; }
static inline double lean_int8_to_float(uint8_t a) { return (double)(int8_t) a; }
static inline double lean_int16_to_float(uint16_t a) { return (double)(int16_t) a; }
static inline double lean_int32_to_float(uint32_t a) { return (double)(int32_t) a; }
static inline double lean_int64_to_float(uint64_t a) { return (double)(int64_t) a; }
static inline double lean_isize_to_float(size_t a) { return (double)(ptrdiff_t) a; }

static inline double lean_float_minimum(double a, double b) {
#if __has_builtin(__builtin_elementwise_minimum)
    // This path is taken when building Lean with our bundled LLVM toolchain, so you get this in
    // all nightlies and release builds.
    //
    // This function is also part of the C23 standard as `fminimum`, but it will be a while until
    // we can assume that this is available
    return __builtin_elementwise_minimum(a, b);
#else
    // This is a fallback path taken if you build Lean using your system compiler and it does not
    // have the intrinsic above (i.e. your compiler is an older Clang or a different C compiler)
    if (isnan(a) || isnan(b))
        return a + b;
    if (a == b)
        return signbit(a) ? a : b;
    return a < b ? a : b;
#endif
}

static inline double lean_float_minimum_number(double a, double b) {
#if __has_builtin(__builtin_elementwise_minimumnum)
    // This path is taken when building Lean with our bundled LLVM toolchain, so you get this in
    // all nightlies and release builds.
    //
    // This function is also part of the C23 standard as `fminimum_num`, but it will be a while
    // until we can assume that this is available
    return __builtin_elementwise_minimumnum(a, b);
#else
    // This is a fallback path taken if you build Lean using your system compiler and it does not
    // have the intrinsic above (i.e. your compiler is an older Clang or a different C compiler)
    if (isnan(a) || isnan(b)) {
        if (isnan(a) && isnan(b))
            return a + b;
        (void)(a == b);
        return isnan(a) ? b : a;
    }
    if (a == b)
        return signbit(a) ? a : b;
    return a < b ? a : b;
#endif
}

static inline double lean_float_maximum(double a, double b) {
#if __has_builtin(__builtin_elementwise_maximum)
    // This path is taken when building Lean with our bundled LLVM toolchain, so you get this in
    // all nightlies and release builds.
    //
    // This function is also part of the C23 standard as `fmaximum`, but it will be a while until
    // we can assume that this is available
    return __builtin_elementwise_maximum(a, b);
#else
    // This is a fallback path taken if you build Lean using your system compiler and it does not
    // have the intrinsic above (i.e. your compiler is an older Clang or a different C compiler)
    if (isnan(a) || isnan(b))
        return a + b;
    if (a == b)
        return signbit(a) ? b : a;
    return a > b ? a : b;
#endif
}

static inline double lean_float_maximum_number(double a, double b) {
#if __has_builtin(__builtin_elementwise_maximumnum)
    // This path is taken when building Lean with our bundled LLVM toolchain, so you get this in
    // all nightlies and release builds.
    //
    // This function is also part of the C23 standard as `fmaximum_num`, but it will be a while
    // until we can assume that this is available
    return __builtin_elementwise_maximumnum(a, b);
#else
    // This is a fallback path taken if you build Lean using your system compiler and it does not
    // have the intrinsic above (i.e. your compiler is an older Clang or a different C compiler)
    if (isnan(a) || isnan(b)) {
        if (isnan(a) && isnan(b))
            return a + b;
        (void)(a == b);
        return isnan(a) ? b : a;
    }
    if (a == b)
        return signbit(a) ? b : a;
    return a > b ? a : b;
#endif
}

/* float32 primitives */
static inline uint8_t lean_float32_to_uint8(float a) {
    return 0. <= a ? (a < 256. ? (uint8_t)a : UINT8_MAX) : 0;
}
static inline uint16_t lean_float32_to_uint16(float a) {
    return 0. <= a ? (a < 65536. ? (uint16_t)a : UINT16_MAX) : 0;
}
static inline uint32_t lean_float32_to_uint32(float a) {
    return 0. <= a ? (a < 4294967296. ? (uint32_t)a : UINT32_MAX) : 0;
}
static inline uint64_t lean_float32_to_uint64(float a) {
    return 0. <= a ? (a < 18446744073709551616. ? (uint64_t)a : UINT64_MAX) : 0;
}
static inline size_t lean_float32_to_usize(float a) {
    if (sizeof(size_t) == sizeof(uint64_t)) // NOLINT
        return (size_t) lean_float32_to_uint64(a); // NOLINT
    else
        return (size_t) lean_float32_to_uint32(a); // NOLINT
}
static inline uint8_t lean_float32_to_int8(float a) {
    int8_t result;
    if (lean_float32_isnan(a)) result = 0;
    else result = -129. < a ? (a < 128. ? (int8_t)a : INT8_MAX) : INT8_MIN;
    return (uint8_t)result;
}
static inline uint16_t lean_float32_to_int16(float a) {
    int16_t result;
    if (lean_float32_isnan(a)) result = 0;
    else result = -32769. < a ? (a < 32768. ? (int16_t)a : INT16_MAX) : INT16_MIN;
    return (uint16_t)result;
}
static inline uint32_t lean_float32_to_int32(float a) {
    int32_t result;
    if (lean_float32_isnan(a)) result = 0;
    else result = -2147483649. < a ? (a < 2147483648. ? (int32_t)a : INT32_MAX) : INT32_MIN;
    return (uint32_t)result;
}
static inline uint64_t lean_float32_to_int64(float a) {
    int64_t result;
    if (lean_float32_isnan(a)) result = 0;
    else result = -9223372036854775809. < a ? (a < 9223372036854775808. ? (int64_t)a : INT64_MAX) : INT64_MIN;
    return (uint64_t)result;
}
static inline size_t lean_float32_to_isize(float a) {
    if (sizeof(size_t) == sizeof(uint64_t)) {
        ptrdiff_t result;
        if (lean_float32_isnan(a)) result = 0;
        else result = -9223372036854775809. < a ? (a < 9223372036854775808. ? (ptrdiff_t)a : INT64_MAX) : INT64_MIN;
        return (size_t)result;
    } else {
        ptrdiff_t result;
        if (lean_float32_isnan(a)) result = 0;
        else result = -2147483649. < a ? (a < 2147483648. ? (ptrdiff_t)a : INT32_MAX) : INT32_MIN;
        return (size_t)result;
    }
}
static inline float lean_float32_of_bits(uint32_t u) {
    float r;
    __builtin_memcpy(&r, &u, sizeof(r));
    return __builtin_isnan(r) ? __builtin_nanf("") : r;
}
LEAN_EXPORT uint32_t lean_float32_to_bits(float d);
static inline float lean_float32_add(float a, float b) { return a + b; }
static inline float lean_float32_sub(float a, float b) { return a - b; }
static inline float lean_float32_mul(float a, float b) { return a * b; }
static inline float lean_float32_div(float a, float b) { return a / b; }
static inline float lean_float32_negate(float a) { return -a; }
static inline uint8_t lean_float32_beq(float a, float b) { return a == b; }
static inline uint8_t lean_float32_decLe(float a, float b) { return a <= b; }
static inline uint8_t lean_float32_decLt(float a, float b) { return a < b; }
static inline float lean_uint8_to_float32(uint8_t a) { return (float) a; }
static inline float lean_uint16_to_float32(uint16_t a) { return (float) a; }
static inline float lean_uint32_to_float32(uint32_t a) { return (float) a; }
static inline float lean_uint64_to_float32(uint64_t a) { return (float) a; }
static inline float lean_usize_to_float32(size_t a) { return (float) a; }
static inline float lean_int8_to_float32(uint8_t a) { return (float)(int8_t) a; }
static inline float lean_int16_to_float32(uint16_t a) { return (float)(int16_t) a; }
static inline float lean_int32_to_float32(uint32_t a) { return (float)(int32_t) a; }
static inline float lean_int64_to_float32(uint64_t a) { return (float)(int64_t) a; }
static inline float lean_isize_to_float32(size_t a) { return (float)(ptrdiff_t) a; }

static inline float lean_float_to_float32(double a) { return (float)a; }
static inline double lean_float32_to_float(float a) { return (double)a; }

static inline float lean_float32_minimum(float a, float b) {
#if __has_builtin(__builtin_elementwise_minimum)
    // This path is taken when building Lean with our bundled LLVM toolchain, so you get this in
    // all nightlies and release builds.
    //
    // This function is also part of the C23 standard as `fminimum`, but it will be a while until
    // we can assume that this is available
    return __builtin_elementwise_minimum(a, b);
#else
    // This is a fallback path taken if you build Lean using your system compiler and it does not
    // have the intrinsic above (i.e. your compiler is an older Clang or a different C compiler)
    if (isnan(a) || isnan(b))
        return a + b;
    if (a == b)
        return signbit(a) ? a : b;
    return a < b ? a : b;
#endif
}

static inline float lean_float32_minimum_number(float a, float b) {
#if __has_builtin(__builtin_elementwise_minimumnum)
    // This path is taken when building Lean with our bundled LLVM toolchain, so you get this in
    // all nightlies and release builds.
    //
    // This function is also part of the C23 standard as `fminimum_num`, but it will be a while
    // until we can assume that this is available
    return __builtin_elementwise_minimumnum(a, b);
#else
    // This is a fallback path taken if you build Lean using your system compiler and it does not
    // have the intrinsic above (i.e. your compiler is an older Clang or a different C compiler)
    if (isnan(a) || isnan(b)) {
        if (isnan(a) && isnan(b))
            return a + b;
        (void)(a == b);
        return isnan(a) ? b : a;
    }
    if (a == b)
        return signbit(a) ? a : b;
    return a < b ? a : b;
#endif
}

static inline float lean_float32_maximum(float a, float b) {
#if __has_builtin(__builtin_elementwise_maximum)
    // This path is taken when building Lean with our bundled LLVM toolchain, so you get this in
    // all nightlies and release builds.
    //
    // This function is also part of the C23 standard as `fmaximum`, but it will be a while until
    // we can assume that this is available
    return __builtin_elementwise_maximum(a, b);
#else
    // This is a fallback path taken if you build Lean using your system compiler and it does not
    // have the intrinsic above (i.e. your compiler is an older Clang or a different C compiler)
    if (isnan(a) || isnan(b))
        return a + b;
    if (a == b)
        return signbit(a) ? b : a;
    return a > b ? a : b;
#endif
}

static inline float lean_float32_maximum_number(float a, float b) {
#if __has_builtin(__builtin_elementwise_maximumnum)
    // This path is taken when building Lean with our bundled LLVM toolchain, so you get this in
    // all nightlies and release builds.
    //
    // This function is also part of the C23 standard as `fmaximum_num`, but it will be a while
    // until we can assume that this is available
    return __builtin_elementwise_maximumnum(a, b);
#else
    // This is a fallback path taken if you build Lean using your system compiler and it does not
    // have the intrinsic above (i.e. your compiler is an older Clang or a different C compiler)
    if (isnan(a) || isnan(b)) {
        if (isnan(a) && isnan(b))
            return a + b;
        (void)(a == b);
        return isnan(a) ? b : a;
    }
    if (a == b)
        return signbit(a) ? b : a;
    return a > b ? a : b;
#endif
}

/* Efficient C implementations of defns used by the compiler */
static inline size_t lean_hashmap_mk_idx(lean_obj_arg sz, uint64_t hash) {
    return (size_t)(hash & (lean_unbox(sz) - 1));
}

static inline size_t lean_hashset_mk_idx(lean_obj_arg sz, uint64_t hash) {
    return (size_t)(hash & (lean_unbox(sz) - 1));
}

static inline uint64_t lean_expr_data(lean_obj_arg expr) {
    return lean_ctor_get_uint64(expr, lean_ctor_num_objs(expr)*sizeof(void*));
}

/* Pointer identity and the low 32 bits of the cached expression data suffice for
   the fast cases of both unbudgeted comparisons. */
LEAN_EXPORT uint8_t lean_expr_eqv_cold(b_lean_obj_arg a, b_lean_obj_arg b);
static inline uint8_t lean_expr_eqv_inline(b_lean_obj_arg a, b_lean_obj_arg b) {
    if (a == b) return 1;
    if ((uint32_t)lean_expr_data(a) != (uint32_t)lean_expr_data(b)) return 0;
    return lean_expr_eqv_cold(a, b);
}

LEAN_EXPORT uint8_t lean_expr_equal_cold(b_lean_obj_arg a, b_lean_obj_arg b);
static inline uint8_t lean_expr_equal_inline(b_lean_obj_arg a, b_lean_obj_arg b) {
    if (a == b) return 1;
    if ((uint32_t)lean_expr_data(a) != (uint32_t)lean_expr_data(b)) return 0;
    return lean_expr_equal_cold(a, b);
}

static inline uint64_t lean_expr_mk_app_data_core(uint64_t fData, uint64_t aData) {
    uint32_t f = fData >> 32;
    uint32_t a = aData >> 32;
    uint32_t depth = (f & 255) > (a & 255) ? (f & 255) : (a & 255);
    depth = depth + 1 > 255 ? 255 : depth + 1;
    uint32_t flags = (f | a) & 0xf00;
    /* The range occupies the most significant bits, so take the maximum before masking. */
    uint32_t range = (f > a ? f : a) & 0xfffff000;
    uint32_t h = lean_uint32_mix_hash((uint32_t)fData, (uint32_t)aData);
    return ((uint64_t)(range | flags | depth) << 32) | h;
}

static inline void lean_init_expr_app(lean_object * o, lean_obj_arg f, lean_obj_arg a) {
    lean_ctor_set(o, 0, f);
    lean_ctor_set(o, 1, a);
    lean_ctor_set_uint64(o, 2 * sizeof(void *),
        lean_expr_mk_app_data_core(lean_expr_data(f), lean_expr_data(a)));
}

#if defined(LEAN_MIMALLOC) && !defined(LEAN_TSAN)
LEAN_EXPORT lean_obj_res lean_mk_expr_app(lean_obj_arg f, lean_obj_arg a);
#else
static inline lean_obj_res lean_mk_expr_app(lean_obj_arg f, lean_obj_arg a) {
    lean_object * o = lean_alloc_ctor_5_2_8();
    lean_init_expr_app(o, f, a);
    return o;
}
#endif

/* Ends the `-Wconversion` exemption from the top of this file. This must precede the pragma below, which would be undone by a later `pop`. */
#ifdef __clang__
#pragma clang diagnostic pop
#endif

// eliding unused parameter names is C23+, so ignore warning instead in the following
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#endif

static inline lean_obj_res lean_get_max_ctor_num_objs(lean_obj_arg _unit) {
    return lean_box(LEAN_MAX_CTOR_NUM_OBJS);
}

static inline lean_obj_res lean_get_max_ctor_scalars_size(lean_obj_arg _unit) {
    return lean_box(LEAN_MAX_CTOR_SCALARS_SIZE);
}

static inline lean_obj_res lean_get_usize_size(lean_obj_arg _unit) {
    return lean_box(sizeof(size_t));
}

static inline lean_obj_res lean_get_max_ctor_tag(lean_obj_arg _unit) {
    return lean_box(LeanMaxCtorTag);
}

static inline uint8_t lean_strict_or(uint8_t b1, uint8_t b2) {
    return b1 || b2;
}

static inline uint8_t lean_strict_and(uint8_t b1, uint8_t b2) {
    return b1 && b2;
}

static inline lean_obj_res lean_version_get_major(lean_obj_arg _unit) {
    return lean_box(LEAN_VERSION_MAJOR);
}

static inline lean_obj_res lean_version_get_minor(lean_obj_arg _unit) {
    return lean_box(LEAN_VERSION_MINOR);
}

static inline lean_obj_res lean_version_get_patch(lean_obj_arg _unit) {
    return lean_box(LEAN_VERSION_PATCH);
}

static inline uint8_t lean_version_get_is_release(lean_obj_arg _unit) {
    return LEAN_VERSION_IS_RELEASE;
}

static inline lean_obj_res lean_version_get_special_desc(lean_obj_arg _unit) {
    return lean_mk_string(LEAN_SPECIAL_VERSION_DESC);
}

static inline lean_obj_res lean_system_platform_target(lean_obj_arg _unit) {
    return lean_mk_string(LEAN_PLATFORM_TARGET);
}

static inline uint8_t lean_internal_is_stage0(lean_obj_arg _unit) {
    return LEAN_IS_STAGE0;
}

static inline lean_obj_res lean_nat_pred(b_lean_obj_arg n) {
    return lean_nat_sub(n, lean_box(1));
}

static inline lean_obj_res lean_manual_get_root(lean_obj_arg _unit) {
    return lean_mk_string(LEAN_MANUAL_ROOT);
}

static inline lean_obj_res lean_runtime_hold(b_lean_obj_arg a) {
    return lean_box(0);
}

// The compiler writes the scalar fields of static constructor objects 8 bytes at a time with this
// macro, as one `m_objs` slot where pointers have 8 bytes and as two where they have 4.
#if UINTPTR_MAX == UINT32_MAX
#define LEAN_SCALAR_PTR_LITERAL(b1, b2, b3, b4, b5, b6, b7, b8) (lean_object*)((uint32_t)b1 | ((uint32_t)b2 << 8) | ((uint32_t)b3 << 16) | ((uint32_t)b4 << 24)), (lean_object*)((uint32_t)b5 | ((uint32_t)b6 << 8) | ((uint32_t)b7 << 16) | ((uint32_t)b8 << 24))
#else
#define LEAN_SCALAR_PTR_LITERAL(b1, b2, b3, b4, b5, b6, b7, b8) (lean_object*)((uint64_t)b1 | ((uint64_t)b2 << 8) | ((uint64_t)b3 << 16) | ((uint64_t)b4 << 24) | ((uint64_t)b5 << 32) | ((uint64_t)b6 << 40) | ((uint64_t)b7 << 48) | ((uint64_t)b8 << 56))
#endif

typedef struct {
    _Atomic(int) state;
    _Atomic(int) lock;
} lean_once_cell_t;

#define LEAN_ONCE_CELL_INITIALIZER { .state = 0, .lock = 0 }

LEAN_EXPORT lean_object* lean_obj_once_cold(lean_object** loc, lean_once_cell_t* tok, lean_object* (*init)(void));

static inline lean_object* lean_obj_once(lean_object** loc, lean_once_cell_t* tok, lean_object* (*init)(void)) {
    if (LEAN_LIKELY(tok->state == 1)) {
        return *loc;
    }
    return lean_obj_once_cold(loc, tok, init);
}

LEAN_EXPORT uint8_t lean_uint8_once_cold(uint8_t* loc, lean_once_cell_t* tok, uint8_t (*init)(void));

static inline uint8_t lean_uint8_once(uint8_t* loc, lean_once_cell_t* tok, uint8_t (*init)(void)) {
    if (LEAN_LIKELY(tok->state == 1)) {
        return *loc;
    }
    return lean_uint8_once_cold(loc, tok, init);
}

LEAN_EXPORT uint16_t lean_uint16_once_cold(uint16_t* loc, lean_once_cell_t* tok, uint16_t (*init)(void));

static inline uint16_t lean_uint16_once(uint16_t* loc, lean_once_cell_t* tok, uint16_t (*init)(void)) {
    if (LEAN_LIKELY(tok->state == 1)) {
        return *loc;
    }
    return lean_uint16_once_cold(loc, tok, init);
}

LEAN_EXPORT uint32_t lean_uint32_once_cold(uint32_t* loc, lean_once_cell_t* tok, uint32_t (*init)(void));

static inline uint32_t lean_uint32_once(uint32_t* loc, lean_once_cell_t* tok, uint32_t (*init)(void)) {
    if (LEAN_LIKELY(tok->state == 1)) {
        return *loc;
    }
    return lean_uint32_once_cold(loc, tok, init);
}

LEAN_EXPORT uint64_t lean_uint64_once_cold(uint64_t* loc, lean_once_cell_t* tok, uint64_t (*init)(void));

static inline uint64_t lean_uint64_once(uint64_t* loc, lean_once_cell_t* tok, uint64_t (*init)(void)) {
    if (LEAN_LIKELY(tok->state == 1)) {
        return *loc;
    }
    return lean_uint64_once_cold(loc, tok, init);
}

LEAN_EXPORT size_t lean_usize_once_cold(size_t* loc, lean_once_cell_t* tok, size_t (*init)(void));

static inline size_t lean_usize_once(size_t* loc, lean_once_cell_t* tok, size_t (*init)(void)) {
    if (LEAN_LIKELY(tok->state == 1)) {
        return *loc;
    }
    return lean_usize_once_cold(loc, tok, init);
}

LEAN_EXPORT float lean_float32_once_cold(float* loc, lean_once_cell_t* tok, float (*init)(void));

static inline float lean_float32_once(float* loc, lean_once_cell_t* tok, float (*init)(void)) {
    if (LEAN_LIKELY(tok->state == 1)) {
        return *loc;
    }
    return lean_float32_once_cold(loc, tok, init);
}

LEAN_EXPORT double lean_float_once_cold(double* loc, lean_once_cell_t* tok, double (*init)(void));

static inline double lean_float_once(double* loc, lean_once_cell_t* tok, double (*init)(void)) {
    if (LEAN_LIKELY(tok->state == 1)) {
        return *loc;
    }
    return lean_float_once_cold(loc, tok, init);
}

LEAN_EXPORT lean_object * lean_run_main(lean_object * (*main_fn)(int, char **), int argc, char ** argv);

#ifdef __cplusplus
}
#endif
