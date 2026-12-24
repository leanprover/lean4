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

/* The initial cache value is mimalloc's read-only empty theap — the same sentinel mimalloc uses
   for its own default-theap thread-local: its free-page lookup always misses, routing allocations
   into the generic path, which handles an uninitialized theap. This keeps the fast path free of
   an initialization check while threads that skip `lean_mi_theap_cache_init` stay correct. The
   sentinel is internal to mimalloc but part of this translation unit. */
#ifdef _MSC_VER
extern "C" __declspec(thread) lean_runtime_tls lean_g_tls = { 0, (mi_theap_t*)&_mi_theap_empty };
#else
extern "C" __thread lean_runtime_tls lean_g_tls = { 0, (mi_theap_t*)&_mi_theap_empty };
#endif

extern "C" void lean_mi_theap_cache_init(void) {
    lean_g_tls.mi_theap_default = mi_theap_get_default();
}

extern "C" LEAN_EXPORT LEAN_ATTR_MALLOC lean_object * lean_alloc_small_object_core(unsigned sz) {
    lean_runtime_tls * tls = &lean_g_tls;
    tls->heartbeat++;
    lean_assert(sz > 0 && sz % LEAN_OBJECT_SIZE_DELTA == 0 && sz <= MI_SMALL_SIZE_MAX);
    /* `lean_alloc_small_object` already aligns `sz`. In mimalloc's inlined fast path,
       `mi_wsize_from_size` rounds the byte count up to whole words to index `pages_free_direct`.
       Stating the alignment on the widened `size_t` lets Clang simplify the byte offset
       `((size + 7) / 8) * 8` to `size` in x86-64 release builds. */
    size_t size = sz;
    LEAN_ASSUME(size % LEAN_OBJECT_SIZE_DELTA == 0);
    /* Feeding the cached theap into mimalloc saves the load of mimalloc's own thread-local: the
       heartbeat update and the theap read share one TLS address computation. */
    void * mem = mi_theap_malloc_small(tls->mi_theap_default, size);
    if (LEAN_UNLIKELY(mem == NULL)) lean_internal_panic_out_of_memory();
    lean_object * o = (lean_object *)mem;
    /* `m_cs_sz` must be the exact (aligned) requested size, not mimalloc's potentially larger
       block size: `lean_small_object_size` and `leangz` rely on it. */
    o->m_cs_sz = sz;
    return o;
}

static inline void lean_mi_free_fast(void * o) {
    lean_assert(o != NULL);
    mi_page_t * page = NULL;
    if (mi_likely(mi_ptr_page_is_valid_ex(o, "lean_mi_free_fast", false, false, &page))) {
        mi_free_nonnull(o, page, NULL, true);
    }
}

extern "C" LEAN_EXPORT void lean_dealloc(void * o, size_t) {
    lean_mi_free_fast(o);
}

extern "C" LEAN_EXPORT void lean_free_object(lean_object * o) {
    lean_mi_free_fast(o);
}
