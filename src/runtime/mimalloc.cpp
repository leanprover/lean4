/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Julia Himmel
*/

/*
Compiles all of mimalloc (`static.c`) together with the runtime's small-object allocation entry
point in a single translation unit so that mimalloc's allocation fast path inlines into it:
compiled Lean code reaches the allocator, including the heartbeat update, with a single call.
`static.c` must come first so that mimalloc's headers configure themselves from this variant's
`MI_*` flags (see `add_mimalloc_variant` in `CMakeLists.txt`) before `lean/mimalloc.h` is seen.
*/
#include <static.c>

// mimalloc's `atomic.h` already defined `_Atomic` for C++; `lean.h` redefines it identically
#undef _Atomic

#include <lean/lean.h>
#include "runtime/alloc.h"
#include "runtime/debug.h"
#include "runtime/thread.h"
#if defined(__SSE4_1__) && defined(__x86_64__)
#include <immintrin.h>
#endif

/* The initial cache value is mimalloc's read-only empty theap — the same sentinel mimalloc uses
   for its own default-theap thread-local: its free-page lookup always misses, routing allocations
   into the generic path, which handles an uninitialized theap. This keeps the fast path free of
   an initialization check while threads that skip `lean_mi_theap_cache_init` stay correct. The
   sentinel is internal to mimalloc but part of this translation unit. */
#ifdef _MSC_VER
extern "C" __declspec(thread) lean_runtime_tls lean_g_tls = { 0, (mi_theap_t*)&_mi_theap_empty, {}, 0 };
#else
extern "C" __thread lean_runtime_tls lean_g_tls = { 0, (mi_theap_t*)&_mi_theap_empty, {}, 0 };
#endif

static void flush_ctor_spares(void *) {
    lean_g_tls.spare_limit = 0;
    for (auto & p : lean_g_tls.spare_ctor) {
        if (p) mi_free(p);
        p = nullptr;
    }
}

extern "C" void lean_mi_theap_cache_init(void) {
    lean_g_tls.mi_theap_default = mi_theap_get_default();
    // Threads that never register a finalizer still release all their objects immediately.
    if (!MI_TRACK_ENABLED && !lean_g_tls.spare_limit) {
        lean::register_thread_finalizer(flush_ctor_spares, nullptr);
        lean_g_tls.spare_limit = 5 * LEAN_OBJECT_SIZE_DELTA;
    }
}

// A queued constructor has lost its allocation size. Even the largest legal
// constructor fits on a small page if its padded and profiled request, rounded
// up to the next size class (at most twice the request), fits there.
void lean::free_queued_ctor(lean_object * o) {
#if !MI_GUARDED && MI_PAGE_META_SMALL_IS_ALIGNED
    constexpr size_t max_ctor = sizeof(lean_ctor_object) + LEAN_MAX_CTOR_NUM_OBJS * sizeof(void*)
        + LEAN_MAX_CTOR_SCALARS_SIZE + LEAN_OBJECT_SIZE_DELTA - 1;
#if MI_PROFILE
    constexpr size_t profile = sizeof(mi_block_t) + sizeof(mi_profiler_sample_data_t)
        + MI_PROFILE_SAMPLE_DATA_MAX_SIZE + MI_MAX_ALIGN_SIZE;
#else
    constexpr size_t profile = 0;
#endif
    if (2 * (max_ctor + MI_PADDING_SIZE + profile) <= MI_SMALL_MAX_OBJ_SIZE) {
        mi_page_t * page = nullptr;
        if (mi_ptr_page_is_valid_ex(o, "free_queued_ctor", true, false, &page))
            mi_free_nonnull(o, page, nullptr, true);
        return;
    }
#endif
    mi_free(o);
}

extern "C" LEAN_EXPORT void lean_release_ctor(lean_object *o) {
    unsigned sz = lean_small_object_size(o);
    // Constructors carry the aligned size set by lean_alloc_ctor_memory or init_small_ctor.
    lean_assert(sz % LEAN_OBJECT_SIZE_DELTA == 0);
    LEAN_ASSUME(sz % LEAN_OBJECT_SIZE_DELTA == 0);
    lean_assert(sz > 0);
    if (sz <= lean_g_tls.spare_limit) {
        void *& p = lean_g_tls.spare_ctor[sz / LEAN_OBJECT_SIZE_DELTA];
        if (!p) {
            p = o;
            return;
        }
    }
    mi_free_csize_nonnull(o, sz);
}

static inline mi_theap_t * prepare_small_alloc(size_t sz) {
    lean_runtime_tls * tls = &lean_g_tls;
    tls->heartbeat++;
    lean_assert(sz > 0 && sz % LEAN_OBJECT_SIZE_DELTA == 0 && sz <= MI_SMALL_SIZE_MAX);
    /* Alignment makes mimalloc's byte offset for `pages_free_direct` equal to `sz` on x86-64. */
    LEAN_ASSUME(sz % LEAN_OBJECT_SIZE_DELTA == 0);
    /* Feeding the cached theap into mimalloc saves the load of mimalloc's own thread-local: the
       heartbeat update and the theap read share one TLS address computation. */
    return tls->mi_theap_default;
}

static inline lean_object * alloc_small(mi_theap_t * theap, size_t sz) {
    void * mem = mi_theap_malloc_small(theap, sz);
    if (LEAN_UNLIKELY(mem == NULL)) lean_internal_panic_out_of_memory();
    return (lean_object *)mem;
}

extern "C" LEAN_EXPORT LEAN_ATTR_MALLOC lean_object * lean_alloc_small_object_core(unsigned sz) {
    lean_object * o = alloc_small(prepare_small_alloc(sz), sz);
    /* `m_cs_sz` must be the exact (aligned) requested size, not mimalloc's potentially larger
       block size: `lean_small_object_size` and `leangz` rely on it. */
    o->m_cs_sz = sz;
    return o;
}

static inline lean_object * init_small_ctor(lean_object * o, lean_ctor_header header) {
    *o = { 1, header.size, header.num_objs, header.tag };
    return o;
}

static inline lean_object * init_small_ctor(lean_object * o, lean_ctor_header header, lean_obj_arg x) {
    init_small_ctor(o, header);
    lean_ctor_set(o, 0, x);
    return o;
}

static inline lean_object * init_small_ctor(lean_object * o, lean_ctor_header header,
                                            lean_obj_arg x, lean_obj_arg y) {
    init_small_ctor(o, header, x);
    lean_ctor_set(o, 1, y);
    return o;
}

struct app_fields {
    lean_obj_arg fn;
    lean_obj_arg arg;
};

static inline lean_object * init_small_ctor(lean_object * o, lean_ctor_header header, app_fields fields) {
    init_small_ctor(o, header);
#if defined(__SSE4_1__) && defined(__x86_64__)
    lean_ctor_set(o, 0, fields.fn);
    lean_ctor_set(o, 1, fields.arg);
    uint64_t f = lean_expr_data(fields.fn);
    uint64_t a = lean_expr_data(fields.arg);
    uint32_t hash = lean_uint32_mix_hash((uint32_t)f, (uint32_t)a);
    // As in lean_expr_mk_app_data_core, the high word holds range, flags and depth.
    // Unsigned byte saturation implements min(255, max(fnDepth, argDepth) + 1).
    __m128i x = _mm_cvtsi64_si128(f), y = _mm_cvtsi64_si128(a);
    __m128i depth = _mm_adds_epu8(_mm_max_epu8(x, y), _mm_set1_epi8(1));
    __m128i flags = _mm_or_si128(x, y);
    __m128i range = _mm_max_epu32(x, y);
#if defined(__AVX512F__) && defined(__AVX512VL__)
    // Truth table 0xe4 selects the first operand where the third operand has a one.
    __m128i data = _mm_ternarylogic_epi32(range, flags, _mm_set1_epi32(-4096), 0xe4);
    data = _mm_ternarylogic_epi32(depth, data, _mm_set1_epi32(255), 0xe4);
#else
    __m128i data = _mm_or_si128(_mm_and_si128(range, _mm_set1_epi32(-4096)),
                                _mm_and_si128(flags, _mm_set1_epi32(0xf00)));
    data = _mm_or_si128(data, _mm_and_si128(depth, _mm_set1_epi32(0xff)));
#endif
    uint32_t high = (uint32_t)_mm_extract_epi32(data, 1);
    // On x86 the low word is the hash. Store it directly from the integer register.
    auto * bytes = reinterpret_cast<uint8_t *>(lean_ctor_obj_cptr(o) + 2);
    memcpy(bytes, &hash, sizeof(uint32_t));
    memcpy(bytes + sizeof(uint32_t), &high, sizeof(uint32_t));
#else
    lean_init_expr_app(o, fields.fn, fields.arg);
#endif
    return o;
}

template<typename... Fields>
static mi_decl_noinline lean_object * alloc_small_ctor_slow(Fields... fields, lean_ctor_header header, mi_theap_t * theap) {
    return init_small_ctor(alloc_small(theap, header.size), header, fields...);
}

template<typename... Fields>
static inline lean_object * alloc_ctor_core(lean_ctor_header header, Fields... fields) {
    // Pass fields first so they stay in their incoming registers up to the refill tail call.
    size_t sz = header.size;
    mi_theap_t * theap = prepare_small_alloc(sz);
    if (sz <= 5 * LEAN_OBJECT_SIZE_DELTA) {
        auto & p = lean_g_tls.spare_ctor[sz / LEAN_OBJECT_SIZE_DELTA];
        if (p) {
            auto * o = static_cast<lean_object *>(p);
            p = nullptr;
            return init_small_ctor(o, header, fields...);
        }
    }
    // Mirror mi_theap_malloc_small's page lookup so Clang can tail-call the refill path
    // without saving the header on every allocation. Both paths use the same allocator,
    // so a change to mimalloc's lookup can only affect this optimization.
    auto * page = mi_theap_get_free_small_page(theap, sz + MI_PADDING_SIZE, false);
    if (LEAN_UNLIKELY(page->free == nullptr)) return alloc_small_ctor_slow<Fields...>(fields..., header, theap);
    return init_small_ctor(alloc_small(theap, header.size), header, fields...);
}

extern "C" LEAN_EXPORT LEAN_ATTR_MALLOC lean_object * lean_alloc_small_ctor(lean_ctor_header header) {
    return alloc_ctor_core(header);
}

template<typename... Fields>
static inline lean_object * alloc_fixed_ctor(uint8_t tag, uint8_t num_objs, unsigned scalar_sz, Fields... fields) {
    unsigned sz = sizeof(lean_ctor_object) + num_objs * sizeof(void*) + scalar_sz;
    unsigned aligned = lean_align(sz, LEAN_OBJECT_SIZE_DELTA);
    lean_object * o = alloc_ctor_core({(uint16_t)aligned, num_objs, tag}, fields...);
    lean_init_ctor_padding(o, sz, aligned);
    return o;
}

#define LEAN_DEFINE_CTOR(t, n, b) \
    extern "C" LEAN_EXPORT LEAN_ATTR_MALLOC lean_object * lean_alloc_small_ctor_##t##_##n##_##b(void) { \
        return alloc_fixed_ctor(t, n, b); \
    }
LEAN_FOR_EACH_SPECIALIZED_CTOR(LEAN_DEFINE_CTOR)
#undef LEAN_DEFINE_CTOR

#ifndef LEAN_TSAN
extern "C" LEAN_EXPORT lean_obj_res lean_mk_expr_app(lean_obj_arg f, lean_obj_arg a) {
    return alloc_fixed_ctor(5, 2, 8, app_fields{f, a});
}

extern "C" LEAN_EXPORT lean_obj_res lean_mk_ctor_0_1_0(lean_obj_arg x) {
    return alloc_fixed_ctor(0, 1, 0, x);
}

extern "C" LEAN_EXPORT lean_obj_res lean_mk_ctor_1_1_0(lean_obj_arg x) {
    return alloc_fixed_ctor(1, 1, 0, x);
}

extern "C" LEAN_EXPORT lean_obj_res lean_mk_ctor_0_2_0(lean_obj_arg x, lean_obj_arg y) {
    return alloc_fixed_ctor(0, 2, 0, x, y);
}

extern "C" LEAN_EXPORT lean_obj_res lean_mk_ctor_1_2_0(lean_obj_arg x, lean_obj_arg y) {
    return alloc_fixed_ctor(1, 2, 0, x, y);
}
#endif
