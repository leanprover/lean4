/*
Copyright (c) 2018 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#pragma once
#include <algorithm>
#include <bit>
#include <cstdlib>
#include <cstring>
#include <new>
#include <string>
#include <type_traits>
#include <utility>
#include <vector>
#include "runtime/object.h"

namespace lean {
typedef lean_object * object_offset;

class region_reader;

/** Information about a loaded library, used for closure function pointer relocation. */
struct lib_info {
    size_t base_addr;
    // Loader-reported identity, used as an opaque key to match a saved library against a
    // currently-loaded one
    std::string id;
};

/** Builds the sorted table of all currently loaded libraries. */
LEAN_EXPORT std::vector<lib_info> get_loaded_libs();

/** A lightweight, non-owning view of a compacted region's address range, used as a cross-region
    pointer-relocation dependency. The owning buffer is managed on the Lean side (`CompactedRegion`),
    not here. `begin`/`size` give the physical data range; `base_addr` is the logical base its
    pointers are relative to. */
struct region_view {
    void * begin;
    size_t size;
    void * base_addr;
};

/* Open-addressed hash table for the compactor. We never remove entries. `S` is the type of the slots.
   It must be trivially copyable, and all bits are zero in empty slots. It provides `bool empty()`
   and `uint64_t hash()`. The most significant bits of the hash code select the slot.
   Uses `std::calloc`/`std::free` directly so multi-MiB tables obtain demand-zeroed OS pages and
   do not trigger mimalloc page-purge contention across parallel processes. */
template<typename S>
class compactor_table {
    static_assert(std::is_trivially_copyable_v<S>, "compactor_table slot must be trivially copyable");
    static constexpr unsigned kInitBits = 10;

    size_t   m_mask     = (size_t(1) << kInitBits) - 1;
    size_t   m_size     = 0;
    size_t   m_max_size = (2 * (size_t(1) << kInitBits)) / 3;
    unsigned m_shift    = 64 - kInitBits; // 64 - log2(m_mask + 1)
    S *      m_slots    = alloc_slots(size_t(1) << kInitBits);

    static S * alloc_slots(size_t cap) {
        void * r = std::calloc(cap, sizeof(S));
        if (LEAN_UNLIKELY(!r)) throw std::bad_alloc();
        return static_cast<S *>(r);
    }

    __attribute__((noinline))
    void grow() {
        S * old = m_slots;
        size_t old_cap = m_mask + 1;
        // Grow 4x while <= 64k slots to avoid repeated L2-resident rehashes, then 2x to bound memory and page faults.
        unsigned step = old_cap < (size_t(1) << 16) ? 2 : 1;
        size_t new_cap = old_cap << step;
        S * slots = alloc_slots(new_cap);
        size_t mask = new_cap - 1;
        unsigned shift = m_shift - step;
        for (size_t i = 0; i < old_cap; i++) {
            if (!old[i].empty()) {
                size_t j = static_cast<size_t>(old[i].hash() >> shift);
                while (!slots[j].empty())
                    j = (j + 1) & mask;
                slots[j] = old[i];
            }
        }
        m_slots    = slots;
        m_mask     = mask;
        m_max_size = (2 * new_cap) / 3;
        m_shift    = shift;
        std::free(old);
    }
public:
    compactor_table() = default;
    compactor_table(compactor_table const &) = delete;
    compactor_table & operator=(compactor_table const &) = delete;
    ~compactor_table() { std::free(m_slots); }
    size_t size() const { return m_size; }
    /* The slot with hash code `h` that satisfies `eq`, or the empty slot where it belongs. */
    template<typename Eq>
    LEAN_ALWAYS_INLINE S * find(uint64_t h, Eq const & eq) {
        S * slots = m_slots;
        size_t mask = m_mask;
        size_t i = static_cast<size_t>(h >> m_shift);
        while (!slots[i].empty() && !eq(slots[i]))
            i = (i + 1) & mask;
        return slots + i;
    }
    /* The empty slot where a known-absent entry with hash code `h` belongs. */
    LEAN_ALWAYS_INLINE S * find_empty(uint64_t h) {
        S * slots = m_slots;
        size_t mask = m_mask;
        size_t i = static_cast<size_t>(h >> m_shift);
        while (!slots[i].empty())
            i = (i + 1) & mask;
        return slots + i;
    }
    /* Fill `slot`, an empty slot returned by `find` or `find_empty`. Invalidates slot pointers. */
    LEAN_ALWAYS_INLINE void insert(S * slot, S const & s) {
        *slot = s;
        if (LEAN_UNLIKELY(++m_size > m_max_size))
            grow();
    }
};

class object_compactor {
    static constexpr unsigned kMaxRecDepth = 512;
    // Maps the objects we have already processed to their offsets.
    struct obj_slot {
        object *      m_obj;
        object_offset m_offset;
        bool empty() const { return m_obj == nullptr; }
        static uint64_t hash(object * o) { return reinterpret_cast<uintptr_t>(o) * 0x9E3779B97F4A7C15ull; }
        uint64_t hash() const { return hash(m_obj); }
    };
    // Compacted objects in the buffer, indexed by content (16 bytes per slot; 4 slots per cache line).
    // Compacted headers are prefix-free, so `m_pos_plus1` (0 when empty; `pos + 1` otherwise) suffices
    // without storing the object size in every slot.
    struct sharing_slot {
        uint64_t m_hash;
        size_t   m_pos_plus1;
        bool empty() const { return m_pos_plus1 == 0; }
        size_t pos() const { return m_pos_plus1 - 1; }
        uint64_t hash() const { return m_hash; }
    };
    // Uninitialized scratch stack for child offsets of arrays, closures, and >8-field constructors.
    class scratch_stack {
        object_offset * m_data = nullptr;
        size_t          m_size = 0;
        size_t          m_cap  = 0;
        __attribute__((noinline))
        void grow(size_t needed) {
            size_t new_cap = m_cap ? m_cap : 256;
            while (new_cap < needed) new_cap *= 2;
            void * p = std::realloc(m_data, new_cap * sizeof(object_offset));
            if (LEAN_UNLIKELY(!p)) lean_internal_panic_out_of_memory();
            m_data = static_cast<object_offset *>(p);
            m_cap  = new_cap;
        }
    public:
        scratch_stack() = default;
        scratch_stack(scratch_stack const &) = delete;
        scratch_stack & operator=(scratch_stack const &) = delete;
        ~scratch_stack() { std::free(m_data); }
        bool empty() const { return m_size == 0; }
        LEAN_ALWAYS_INLINE size_t push_frame(size_t n) {
            size_t base = m_size;
            size_t new_size = base + n;
            if (LEAN_UNLIKELY(new_size > m_cap)) grow(new_size);
            m_size = new_size;
            return base;
        }
        LEAN_ALWAYS_INLINE void pop_frame(size_t base) { m_size = base; }
        LEAN_ALWAYS_INLINE object_offset * ptr(size_t base) { return m_data + base; }
        LEAN_ALWAYS_INLINE object_offset & operator[](size_t idx) { return m_data[idx]; }
    };

    compactor_table<obj_slot>     m_obj_table;
    compactor_table<sharing_slot> m_max_sharing_table;
    scratch_stack                 m_tmp;
    // Dependency regions sorted by `begin` address for binary search in `find_in_dep_regions`
    std::vector<region_view> m_dep_regions;
    // Buffer-relative byte offsets of every compacted closure's `m_fun` field
    std::vector<size_t> m_closure_offsets;
    bool     m_allow_closures = false;
    unsigned m_rec_depth      = 0;
    // On-disk base address used for `mmap`ing compacted regions without relocations
    // References within the compacted region are rewritten by subtracting `m_begin` and adding `m_base_addr`
    // In the simplest case `base_addr == nullptr`, we get region-relative pointers
    void * m_base_addr;
    void * m_begin;
    void * m_end;
    void * m_capacity;

    size_t capacity() const { return static_cast<char*>(m_capacity) - static_cast<char*>(m_begin); }
    LEAN_ALWAYS_INLINE object_offset offset_at(size_t pos) const {
        return reinterpret_cast<object_offset>(pos + reinterpret_cast<size_t>(m_base_addr));
    }
    LEAN_ALWAYS_INLINE object_offset offset_of(void const * new_o) const {
        lean_assert(m_begin <= new_o && new_o < m_end);
        return offset_at(static_cast<size_t>(static_cast<char const *>(new_o) - static_cast<char const *>(m_begin)));
    }
    void grow_buffer(size_t aligned);
    LEAN_ALWAYS_INLINE void * alloc_aligned(size_t aligned) {
        lean_assert(aligned % sizeof(void*) == 0);
        if (LEAN_UNLIKELY(static_cast<size_t>(static_cast<char*>(m_capacity) - static_cast<char*>(m_end)) < aligned))
            grow_buffer(aligned);
        void * r = m_end;
        m_end = static_cast<char*>(r) + aligned;
        return r;
    }
    // Allocate `sz` bytes. Any trailing bytes added to reach `sizeof(void*)` alignment are zeroed.
    LEAN_ALWAYS_INLINE void * alloc_uninit(size_t sz) {
        if (LEAN_UNLIKELY(sz > SIZE_MAX - (sizeof(void*) - 1)))
            lean_internal_panic_out_of_memory();
        size_t aligned = (sz + sizeof(void*) - 1) & ~(sizeof(void*) - 1);
        void * r = alloc_aligned(aligned);
        if (aligned > sz)
            std::memset(static_cast<char*>(r) + aligned - sizeof(void*), 0, sizeof(void*));
        return r;
    }

    object_offset save_max_sharing(object * new_o, size_t new_o_sz);
#if defined(__SIZEOF_INT128__)
    static constexpr uint64_t kHashC0 = 0xA0761D6478BD642Full;
    static constexpr uint64_t kHashC1 = 0xE7037ED1A0B428DBull;
    static constexpr uint64_t kHashC2 = 0x8EBC6AF09C88C6E3ull;
    static constexpr uint64_t kHashC3 = 0x589965CC75374CC3ull;

    static LEAN_ALWAYS_INLINE uint64_t hash_mum(uint64_t a, uint64_t b) {
        __uint128_t r = static_cast<__uint128_t>(a) * b;
        return static_cast<uint64_t>(r) ^ static_cast<uint64_t>(r >> 64);
    }
    static LEAN_ALWAYS_INLINE uint64_t hash_words_2(uint64_t w0, uint64_t w1) {
        return hash_mum(hash_mum(w0 ^ kHashC0, w1 ^ kHashC1), 16 ^ kHashC3);
    }
    static LEAN_ALWAYS_INLINE uint64_t hash_words_3(uint64_t w0, uint64_t w1, uint64_t w2) {
        return hash_mum(hash_mum(w0 ^ kHashC0, w1 ^ kHashC1) ^ (w2 ^ kHashC2), 24 ^ kHashC3);
    }
    static LEAN_ALWAYS_INLINE uint64_t hash_words_4(uint64_t w0, uint64_t w1, uint64_t w2, uint64_t w3) {
        return hash_mum(hash_mum(w0 ^ kHashC0, w1 ^ kHashC1), hash_mum(w2 ^ kHashC2, w3 ^ kHashC3));
    }
    static LEAN_ALWAYS_INLINE uint64_t hash_words_5(uint64_t w0, uint64_t w1, uint64_t w2, uint64_t w3, uint64_t w4) {
        return hash_mum(hash_mum(w0 ^ kHashC0, w1 ^ kHashC1) ^ hash_mum(w2 ^ kHashC2, w3 ^ kHashC3),
                        hash_mum(w4 ^ 40, kHashC3));
    }

    object_offset save_words_2(uint64_t w0, uint64_t w1);
    object_offset save_words_3(uint64_t w0, uint64_t w1, uint64_t w2);
    object_offset save_words_4(uint64_t w0, uint64_t w1, uint64_t w2, uint64_t w3);
    object_offset save_words_5(uint64_t w0, uint64_t w1, uint64_t w2, uint64_t w3, uint64_t w4);
#endif
    LEAN_ALWAYS_INLINE object_offset to_offset(object * o) {
        return lean_is_scalar(o) ? o : to_offset_non_scalar(o);
    }
    object_offset to_offset_non_scalar(object * o);
    bool find_in_dep_regions(object * o, object_offset & off) const;
    object_offset compact_miss(object * o, uint64_t h, obj_slot * s);
    object_offset compact_deep(object * root);
    object_offset compact_special(object * o, uint8_t tag);
    object_offset insert_constructor(object * o, uint8_t tag);
    object_offset insert_generic_constructor(object * o, uint8_t tag, unsigned num_objs, size_t sz);
    object_offset insert_array(object * o);
    object_offset insert_sarray(object * o);
    object_offset insert_string(object * o);
    object_offset insert_thunk(object * o);
    object_offset insert_task(object * o);
    object_offset insert_promise(object * o);
    object_offset insert_ref(object * o);
    object_offset insert_closure(object * o);
public:
    LEAN_EXPORT object_compactor(void * base_addr = nullptr, std::vector<region_view> dep_regions = {},
                                 bool allow_closures = false);
    object_compactor(object_compactor const &) = delete;
    object_compactor(object_compactor &&) = delete;
    LEAN_EXPORT ~object_compactor();
    object_compactor & operator=(object_compactor const &) = delete;
    object_compactor & operator=(object_compactor &&) = delete;
    LEAN_EXPORT void operator()(object * o);
    size_t size() const { return static_cast<char*>(m_end) - static_cast<char*>(m_begin); }
    void const * data() const { return m_begin; }
    // Allocate `sz` bytes of zeroed memory (rounded up to `sizeof(void*)`).
    LEAN_EXPORT void * alloc(size_t sz);
    void const * base_addr() const { return m_base_addr; }
    /** Returns the distinct loaded libraries that contain a compacted closure's `m_fun` pointer
        — the subset of loaded libraries needed to relocate this region's closures on load.
        Throws if a closure's fn pointer lies in no loaded library. */
    LEAN_EXPORT std::vector<lib_info> used_libs() const;
    /** Buffer-relative offsets of all closure `m_fun` fields compacted so far. */
    std::vector<size_t> & closure_offsets() { return m_closure_offsets; }
    /* Hash `sz` bytes at word-aligned `p`. Any trailing bytes up to the next multiple of `sizeof(void*)` must be 0. */
    static inline uint64_t hash_object(char const * p, size_t sz) {
#if defined(__SIZEOF_INT128__)
        if constexpr (sizeof(void*) == 8) {
            if (sz == 32) {
                uint64_t w0, w1, w2, w3;
                std::memcpy(&w0, p, 8); std::memcpy(&w1, p + 8, 8);
                std::memcpy(&w2, p + 16, 8); std::memcpy(&w3, p + 24, 8);
                return hash_words_4(w0, w1, w2, w3);
            }
            if (sz == 24) {
                uint64_t w0, w1, w2;
                std::memcpy(&w0, p, 8); std::memcpy(&w1, p + 8, 8); std::memcpy(&w2, p + 16, 8);
                return hash_words_3(w0, w1, w2);
            }
            if (sz == 16) {
                uint64_t w0, w1;
                std::memcpy(&w0, p, 8); std::memcpy(&w1, p + 8, 8);
                return hash_words_2(w0, w1);
            }
            if (sz == 40) {
                uint64_t w0, w1, w2, w3, w4;
                std::memcpy(&w0, p, 8); std::memcpy(&w1, p + 8, 8);
                std::memcpy(&w2, p + 16, 8); std::memcpy(&w3, p + 24, 8); std::memcpy(&w4, p + 32, 8);
                return hash_words_5(w0, w1, w2, w3, w4);
            }
            size_t aligned = (sz + 7) & ~size_t(7);
            uint64_t h = sz ^ kHashC0;
            size_t i = 0;
            for (; i + 16 <= aligned; i += 16) {
                uint64_t w0, w1;
                std::memcpy(&w0, p + i, 8);
                std::memcpy(&w1, p + i + 8, 8);
                h = hash_mum(w0 ^ h, w1 ^ kHashC1);
            }
            if (i < aligned) {
                uint64_t w0;
                std::memcpy(&w0, p + i, 8);
                h = hash_mum(w0 ^ h, kHashC2);
            }
            return hash_mum(h, sz ^ kHashC3);
        }
#endif
        uint64_t h = sz;
        for (size_t i = 0; i < sz; i += 8) {
            uint64_t w = 0;
            std::memcpy(&w, p + i, sizeof(void*) == 8 ? 8 : std::min<size_t>(8, sz - i));
            h = (std::rotl(h, 5) ^ w) * 0x9E3779B97F4A7C15ull;
        }
        h ^= h >> 30;
        h *= 0xBF58476D1CE4E5B9ull;
        return h ^ (h >> 31);
    }
};

// A transient, non-owning read context: it walks a just-mapped buffer to fix up its pointers
// (`read`), then is discarded. The buffer itself is owned by the Lean `CompactedRegion` and freed
// via `lean_compacted_region_free`, not here, so this class holds no finalizer.
class region_reader {
    size_t m_size;
    // see `object_compactor::m_base_addr`
    void * m_base_addr;
    void * m_begin;
    void * m_next;
    void * m_end;
    // Dependency regions for cross-region pointer fixup
    std::vector<region_view> m_dep_regions;
    // Sorted (old_base, delta) pairs for closure function pointer relocation
    std::vector<std::pair<size_t, ptrdiff_t>> m_lib_relocs;
    // Data-relative byte offsets of every closure's `m_fun` field. Used to patch fn
    // pointers on load without scanning the compacted region. Empty if no closures.
    std::vector<size_t> m_closure_offsets;
    void sort_and_validate_dep_regions();
    void move(size_t d);
    object * fix_dep_object_ptr(size_t addr) const;
    object * fix_object_ptr(object * o);
    void fix_constructor(object * o);
    void fix_array(object * o);
    void fix_thunk(object * o);
    void fix_ref(object * o);
    void fix_task(object * o);
    void fix_promise(object * o);
    void fix_closure(object * o);
public:
    /* Creates a read context over the given just-mapped buffer. Does not take ownership of the
       buffer; see the class comment. */
    LEAN_EXPORT region_reader(size_t sz, void * data, void * base_addr,
                              std::vector<region_view> dep_regions = {},
                              std::vector<std::pair<size_t, ptrdiff_t>> lib_relocs = {},
                              std::vector<size_t> closure_offsets = {});
    region_reader(region_reader const &) = delete;
    region_reader(region_reader &&) = delete;
    region_reader & operator=(region_reader const &) = delete;
    region_reader & operator=(region_reader &&) = delete;
    LEAN_EXPORT object * read();
};
}
