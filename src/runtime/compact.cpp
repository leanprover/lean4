/*
Copyright (c) 2018 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#include <algorithm>
#include <bit>
#include <cstddef>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <lean/lean.h>
#include "runtime/compact.h"
#include "runtime/exception.h"

#ifdef LEAN_WINDOWS
#include <windows.h>  // must precede <psapi.h>: it relies on `WINBOOL`/`DWORD`/`WINAPI` from here
#include <psapi.h>
#else
#include <sys/mman.h>
#include <dlfcn.h>
#endif

#ifdef __APPLE__
#include <mach-o/dyld.h>
#include <mach-o/getsect.h>
#elif !defined(LEAN_WINDOWS)
#include <link.h>
#endif

#define LEAN_COMPACTOR_INIT_SZ (1024 * 1024)

// uncomment to track the number of each kind of object in an .olean file
// #define LEAN_TAG_COUNTERS

namespace lean {

#ifdef LEAN_TAG_COUNTERS
static size_t g_tag_counters[256];

struct tag_counter_manager {
    static void display_kind(char const * msg, unsigned k) {
        if (g_tag_counters[k] != 0)
            std::cout << msg << " " << g_tag_counters[k] << "\n";
    }

    tag_counter_manager() {
        for (unsigned i = 0; i < 256; i++) g_tag_counters[i] = 0;
    }

    ~tag_counter_manager() {
        display_kind("#closure:  ", LeanClosure);
        display_kind("#array:    ", LeanArray);
        display_kind("#sarray:   ", LeanStructArray);
        display_kind("#scarray:  ", LeanScalarArray);
        display_kind("#string:   ", LeanString);
        display_kind("#thunk:    ", LeanThunk);
        display_kind("#task:     ", LeanTask);
        display_kind("#promise:  ", LeanPromise);
        display_kind("#ref:      ", LeanRef);
        display_kind("#external: ", LeanExternal);

        size_t num_ctors = 0;
        for (unsigned i = 0; i <= LeanMaxCtorTag; i++)
            num_ctors += g_tag_counters[i];
        std::cout << "#ctors:     " << num_ctors << "\n";
    }
};

tag_counter_manager g_tag_counter_manager;
#endif

LEAN_EXPORT std::vector<lib_info> get_loaded_libs() {
    std::vector<lib_info> libs;
#ifdef LEAN_WINDOWS
    HANDLE proc = GetCurrentProcess();
    std::vector<HMODULE> mods(128);
    DWORD needed;
    if (!EnumProcessModules(proc, mods.data(), mods.size() * sizeof(HMODULE), &needed))
        return libs;
    unsigned n = needed / sizeof(HMODULE);
    if (n > mods.size()) {
        mods.resize(n);
        if (!EnumProcessModules(proc, mods.data(), mods.size() * sizeof(HMODULE), &needed))
            return libs;
    } else {
        mods.resize(n);
    }
    for (HMODULE h : mods) {
        MODULEINFO mi;
        if (!GetModuleInformation(proc, h, &mi, sizeof(mi))) continue;
        char path[MAX_PATH];
        if (!GetModuleFileNameA(h, path, sizeof(path))) continue;
        libs.push_back({reinterpret_cast<size_t>(mi.lpBaseOfDll), path});
    }
#elif defined(__APPLE__)
    uint32_t n = _dyld_image_count();
    for (uint32_t i = 0; i < n; i++) {
        const struct mach_header * hdr = _dyld_get_image_header(i);
        if (!hdr) continue;
        const char * name = _dyld_get_image_name(i);
        if (!name) continue;
        libs.push_back({reinterpret_cast<size_t>(hdr), name});
    }
#else
    // Linux: use dl_iterate_phdr
    dl_iterate_phdr([](struct dl_phdr_info * info, size_t, void * data) -> int {
        std::vector<lib_info> * libs = static_cast<std::vector<lib_info> *>(data);
        const char * name = info->dlpi_name;
        libs->push_back({info->dlpi_addr, name ? name : ""});
        return 0;
    }, &libs);
#endif
    std::sort(libs.begin(), libs.end(), [](lib_info const & a, lib_info const & b) { return a.base_addr < b.base_addr; });
    return libs;
}

std::vector<lib_info> object_compactor::used_libs() const {
    if (m_closure_offsets.empty())
        return {};
    std::vector<lib_info> libs = get_loaded_libs();
    // Mark each loaded library that contains a compacted closure's `m_fun` pointer. The recorded
    // offsets are relative to `m_begin`, and `m_fun` still holds the raw (un-relocated) code
    // pointer at this point, so it identifies the library directly.
    std::vector<bool> used(libs.size(), false);
    for (size_t off : m_closure_offsets) {
        size_t fn = reinterpret_cast<size_t>(
            *reinterpret_cast<void * const *>(static_cast<char const *>(m_begin) + off));
        std::vector<lib_info>::const_iterator it =
            std::upper_bound(libs.begin(), libs.end(), fn,
                [](size_t addr, lib_info const & lib) { return addr < lib.base_addr; });
        if (it == libs.begin())
            throw exception("closure function pointer does not belong to any loaded library");
        used[(it - 1) - libs.begin()] = true;
    }
    std::vector<lib_info> result;
    for (size_t i = 0; i < libs.size(); i++)
        if (used[i]) result.push_back(std::move(libs[i]));
    return result;
}

object_compactor::object_compactor(void * base_addr, std::vector<region_view> dep_regions,
                                   bool allow_closures):
    m_dep_regions(std::move(dep_regions)),
    m_allow_closures(allow_closures),
    m_base_addr(base_addr),
    m_begin(std::malloc(LEAN_COMPACTOR_INIT_SZ)),
    m_end(m_begin) {
    if (LEAN_UNLIKELY(!m_begin))
        lean_internal_panic_out_of_memory();
    m_capacity = static_cast<char*>(m_begin) + LEAN_COMPACTOR_INIT_SZ;
    if (!m_dep_regions.empty()) {
        std::sort(m_dep_regions.begin(), m_dep_regions.end(),
                  [](region_view const & a, region_view const & b) { return a.begin < b.begin; });
    }
}

object_compactor::~object_compactor() {
    std::free(m_begin);
}

__attribute__((noinline))
void object_compactor::grow_buffer(size_t aligned) {
    size_t old_capacity = capacity();
    size_t used         = size();
    if (LEAN_UNLIKELY(aligned > SIZE_MAX - used))
        lean_internal_panic_out_of_memory();
    size_t min_capacity = used + aligned;
    size_t new_capacity = old_capacity;
    while (new_capacity < min_capacity) {
        if (LEAN_UNLIKELY(new_capacity > SIZE_MAX / 2)) {
            new_capacity = min_capacity;
            break;
        }
        new_capacity *= 2;
    }
    // `std::realloc` lets glibc expand mmap-backed buffers via `mremap` without physical `memcpy`.
    void * new_begin = std::realloc(m_begin, new_capacity);
    if (LEAN_UNLIKELY(!new_begin))
        lean_internal_panic_out_of_memory();
    m_begin    = new_begin;
    m_end      = static_cast<char *>(new_begin) + used;
    m_capacity = static_cast<char *>(new_begin) + new_capacity;
}

void * object_compactor::alloc(size_t sz) {
    if (LEAN_UNLIKELY(sz > SIZE_MAX - (sizeof(void*) - 1)))
        lean_internal_panic_out_of_memory();
    size_t aligned = (sz + sizeof(void*) - 1) & ~(sizeof(void*) - 1);
    void * r = alloc_aligned(aligned);
    std::memset(r, 0, aligned);
    return r;
}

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
#endif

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

/* Compare `sz` bytes at word-aligned `a` and `b`, where `a < b` inside `[m_begin, m_end)` and
   trailing alignment bytes up to `sizeof(void*)` are 0. */
static LEAN_ALWAYS_INLINE bool eq_object(char const * a, char const * b, size_t sz) {
    if constexpr (sizeof(void*) == 8) {
        if (LEAN_LIKELY(sz <= 64)) {
            for (size_t i = 0; i < sz; i += 8) {
                uint64_t wa, wb;
                std::memcpy(&wa, a + i, 8);
                std::memcpy(&wb, b + i, 8);
                if (wa != wb) return false;
            }
            return true;
        }
    }
    return std::memcmp(a, b, sz) == 0;
}

object_offset object_compactor::save_max_sharing(object * new_o, size_t new_o_sz) {
    char const * p = reinterpret_cast<char const *>(new_o);
    char const * begin = static_cast<char const *>(m_begin);
    uint64_t h = hash_object(p, new_o_sz);
    sharing_slot * s = m_max_sharing_table.find(h, [=](sharing_slot const & s) {
        return s.m_hash == h && eq_object(begin + s.pos(), p, new_o_sz);
    });
    size_t pos;
    if (!s->empty()) {
        m_end = new_o;
        pos = s->pos();
    } else {
        pos = static_cast<size_t>(p - begin);
        m_max_sharing_table.insert(s, {h, pos + 1});
    }
    return offset_at(pos);
}

#if defined(__SIZEOF_INT128__)
/* Small constructor fast paths: `w0` is a constructor header whose `m_cs_sz` equals the byte size,
   so matching `q0 == w0` first guarantees `[q, q + sz)` lies within the existing object `q`. */
object_offset object_compactor::save_words_2(uint64_t w0, uint64_t w1) {
    uint64_t h = hash_words_2(w0, w1);
    char const * begin = static_cast<char const *>(m_begin);
    sharing_slot * s = m_max_sharing_table.find(h, [=](sharing_slot const & s) {
        if (s.m_hash != h) return false;
        char const * q = begin + s.pos();
        uint64_t q0, q1;
        std::memcpy(&q0, q, 8);
        if (q0 != w0) return false;
        std::memcpy(&q1, q + 8, 8);
        return q1 == w1;
    });
    size_t pos;
    if (!s->empty()) {
        pos = s->pos();
    } else {
        char * p = static_cast<char *>(alloc_aligned(16));
        std::memcpy(p, &w0, 8);
        std::memcpy(p + 8, &w1, 8);
        pos = static_cast<size_t>(p - static_cast<char const *>(m_begin));
        m_max_sharing_table.insert(s, {h, pos + 1});
    }
    return offset_at(pos);
}

object_offset object_compactor::save_words_3(uint64_t w0, uint64_t w1, uint64_t w2) {
    uint64_t h = hash_words_3(w0, w1, w2);
    char const * begin = static_cast<char const *>(m_begin);
    sharing_slot * s = m_max_sharing_table.find(h, [=](sharing_slot const & s) {
        if (s.m_hash != h) return false;
        char const * q = begin + s.pos();
        uint64_t q0, q1, q2;
        std::memcpy(&q0, q, 8);
        if (q0 != w0) return false;
        std::memcpy(&q1, q + 8, 8);
        std::memcpy(&q2, q + 16, 8);
        return ((q1 ^ w1) | (q2 ^ w2)) == 0;
    });
    size_t pos;
    if (!s->empty()) {
        pos = s->pos();
    } else {
        char * p = static_cast<char *>(alloc_aligned(24));
        std::memcpy(p, &w0, 8);
        std::memcpy(p + 8, &w1, 8);
        std::memcpy(p + 16, &w2, 8);
        pos = static_cast<size_t>(p - static_cast<char const *>(m_begin));
        m_max_sharing_table.insert(s, {h, pos + 1});
    }
    return offset_at(pos);
}

object_offset object_compactor::save_words_4(uint64_t w0, uint64_t w1, uint64_t w2, uint64_t w3) {
    uint64_t h = hash_words_4(w0, w1, w2, w3);
    char const * begin = static_cast<char const *>(m_begin);
    sharing_slot * s = m_max_sharing_table.find(h, [=](sharing_slot const & s) {
        if (s.m_hash != h) return false;
        char const * q = begin + s.pos();
        uint64_t q0, q1, q2, q3;
        std::memcpy(&q0, q, 8);
        if (q0 != w0) return false;
        std::memcpy(&q1, q + 8, 8);
        std::memcpy(&q2, q + 16, 8);
        std::memcpy(&q3, q + 24, 8);
        return ((q1 ^ w1) | (q2 ^ w2) | (q3 ^ w3)) == 0;
    });
    size_t pos;
    if (!s->empty()) {
        pos = s->pos();
    } else {
        char * p = static_cast<char *>(alloc_aligned(32));
        std::memcpy(p, &w0, 8);
        std::memcpy(p + 8, &w1, 8);
        std::memcpy(p + 16, &w2, 8);
        std::memcpy(p + 24, &w3, 8);
        pos = static_cast<size_t>(p - static_cast<char const *>(m_begin));
        m_max_sharing_table.insert(s, {h, pos + 1});
    }
    return offset_at(pos);
}

object_offset object_compactor::save_words_5(uint64_t w0, uint64_t w1, uint64_t w2, uint64_t w3, uint64_t w4) {
    uint64_t h = hash_words_5(w0, w1, w2, w3, w4);
    char const * begin = static_cast<char const *>(m_begin);
    sharing_slot * s = m_max_sharing_table.find(h, [=](sharing_slot const & s) {
        if (s.m_hash != h) return false;
        char const * q = begin + s.pos();
        uint64_t q0, q1, q2, q3, q4;
        std::memcpy(&q0, q, 8);
        if (q0 != w0) return false;
        std::memcpy(&q1, q + 8, 8);
        std::memcpy(&q2, q + 16, 8);
        std::memcpy(&q3, q + 24, 8);
        std::memcpy(&q4, q + 32, 8);
        return ((q1 ^ w1) | (q2 ^ w2) | (q3 ^ w3) | (q4 ^ w4)) == 0;
    });
    size_t pos;
    if (!s->empty()) {
        pos = s->pos();
    } else {
        char * p = static_cast<char *>(alloc_aligned(40));
        std::memcpy(p, &w0, 8);
        std::memcpy(p + 8, &w1, 8);
        std::memcpy(p + 16, &w2, 8);
        std::memcpy(p + 24, &w3, 8);
        std::memcpy(p + 32, &w4, 8);
        pos = static_cast<size_t>(p - static_cast<char const *>(m_begin));
        m_max_sharing_table.insert(s, {h, pos + 1});
    }
    return offset_at(pos);
}
#endif

__attribute__((noinline))
bool object_compactor::find_in_dep_regions(object * o, object_offset & off) const {
    char * addr = reinterpret_cast<char *>(o);
    if (addr < static_cast<char *>(m_dep_regions.front().begin))
        return false;
    std::vector<region_view>::const_iterator upper = std::upper_bound(
        m_dep_regions.begin(), m_dep_regions.end(), addr,
        [](char * a, region_view const & r) { return a < static_cast<char *>(r.begin); });
    region_view const & region = *(upper - 1);
    char * region_end = static_cast<char *>(region.begin) + region.size;
    if (addr < region_end) {
        off = reinterpret_cast<object_offset>(
            reinterpret_cast<size_t>(region.base_addr) + (addr - static_cast<char *>(region.begin)));
        return true;
    }
    return false;
}

object_offset object_compactor::to_offset_non_scalar(object * o) {
    lean_assert(!lean_is_scalar(o));
    uint64_t h = obj_slot::hash(o);
    obj_slot * s = m_obj_table.find(h, [=](obj_slot const & s) { return s.m_obj == o; });
    if (LEAN_LIKELY(!s->empty()))
        return s->m_offset;
    return compact_miss(o, h, s);
}

__attribute__((noinline))
object_offset object_compactor::compact_miss(object * o, uint64_t h, obj_slot * s) {
    if (LEAN_UNLIKELY(!m_dep_regions.empty()) && !lean_has_rc(o)) {
        object_offset off;
        if (find_in_dep_regions(o, off)) {
            m_obj_table.insert(s, obj_slot{o, off});
            return off;
        }
    }
    if (LEAN_UNLIKELY(m_rec_depth >= kMaxRecDepth))
        return compact_deep(o);
    m_rec_depth++;
    size_t sz_before = m_obj_table.size();
    uint8_t tag = lean_ptr_tag(o);
#ifdef LEAN_TAG_COUNTERS
    g_tag_counters[tag]++;
#endif
    object_offset off = LEAN_LIKELY(tag <= LeanMaxCtorTag)
        ? insert_constructor(o, tag)
        : compact_special(o, tag);
    m_rec_depth--;
    // `m_obj_table` is insert-only: if its size did not change while compacting `o`'s children,
    // `s` is still valid and empty, skipping a second hash probe.
    if (m_obj_table.size() != sz_before)
        s = m_obj_table.find_empty(h);
    m_obj_table.insert(s, obj_slot{o, off});
    return off;
}

__attribute__((noinline))
object_offset object_compactor::compact_deep(object * root) {
    struct deep_frame {
        object *         m_obj;
        object * const * m_children;
        object *         m_single_child;
        size_t           m_tmp_base;
        size_t           m_idx;
        size_t           m_num_children;
    };
    std::vector<deep_frame> stack;

    auto enter_node = [&](object * cur, object_offset & out_off) -> bool {
        if (lean_is_scalar(cur)) {
            out_off = cur;
            return true;
        }
        uint64_t ch = obj_slot::hash(cur);
        obj_slot * cs = m_obj_table.find(ch, [=](obj_slot const & s) { return s.m_obj == cur; });
        if (!cs->empty()) {
            out_off = cs->m_offset;
            return true;
        }
        if (LEAN_UNLIKELY(!m_dep_regions.empty()) && !lean_has_rc(cur)) {
            if (find_in_dep_regions(cur, out_off)) {
                m_obj_table.insert(cs, obj_slot{cur, out_off});
                return true;
            }
        }
        uint8_t tag = lean_ptr_tag(cur);
#ifdef LEAN_TAG_COUNTERS
        g_tag_counters[tag]++;
#endif
        if (LEAN_LIKELY(tag <= LeanMaxCtorTag)) {
            unsigned n = lean_ctor_num_objs(cur);
            if (n == 0) {
                out_off = insert_generic_constructor(cur, tag, 0, small_object_byte_size(cur));
                m_obj_table.insert(cs, obj_slot{cur, out_off});
                return true;
            }
            if (stack.empty()) stack.reserve(256);
            stack.push_back({cur, lean_ctor_obj_cptr(cur), nullptr, m_tmp.push_frame(n), 0, n});
            return false;
        }
        switch (tag) {
        case LeanString:
            out_off = insert_string(cur);
            m_obj_table.insert(cs, obj_slot{cur, out_off});
            return true;
        case LeanScalarArray:
            out_off = insert_sarray(cur);
            m_obj_table.insert(cs, obj_slot{cur, out_off});
            return true;
        case LeanArray: {
            size_t n = array_size(cur);
            if (n == 0) {
                out_off = insert_array(cur);
                m_obj_table.insert(cs, obj_slot{cur, out_off});
                return true;
            }
            if (stack.empty()) stack.reserve(256);
            stack.push_back({cur, lean_array_cptr(cur), nullptr, m_tmp.push_frame(n), 0, n});
            return false;
        }
        case LeanThunk:
            if (stack.empty()) stack.reserve(256);
            stack.push_back({cur, nullptr, lean_thunk_get(cur), m_tmp.push_frame(1), 0, 1});
            return false;
        case LeanTask:
            if (stack.empty()) stack.reserve(256);
            stack.push_back({cur, nullptr, lean_task_get(cur), m_tmp.push_frame(1), 0, 1});
            return false;
        case LeanPromise:
            if (stack.empty()) stack.reserve(256);
            stack.push_back({cur, nullptr, reinterpret_cast<object *>(lean_to_promise(cur)->m_result),
                             m_tmp.push_frame(1), 0, 1});
            return false;
        case LeanRef:
            if (stack.empty()) stack.reserve(256);
            stack.push_back({cur, nullptr, lean_to_ref(cur)->m_value, m_tmp.push_frame(1), 0, 1});
            return false;
        case LeanClosure: {
            if (!m_allow_closures) {
                throw exception("Closures cannot be compacted (unless explicitly calling "
                                "`CompactedRegion.save (allowClosures := true)`). One possible cause of this error is "
                                "trying to store a function in a persistent environment extension.");
            }
            unsigned n = lean_to_closure(cur)->m_num_fixed;
            if (n == 0) {
                out_off = insert_closure(cur);
                m_obj_table.insert(cs, obj_slot{cur, out_off});
                return true;
            }
            if (stack.empty()) stack.reserve(256);
            stack.push_back({cur, lean_to_closure(cur)->m_objs, nullptr, m_tmp.push_frame(n), 0, n});
            return false;
        }
        case LeanExternal:
            throw exception("external objects cannot be compacted");
        default:
            lean_unreachable();
        }
    };

    object_offset root_off;
    if (enter_node(root, root_off))
        return root_off;

    while (true) {
        deep_frame & f = stack.back();
        if (f.m_idx < f.m_num_children) {
            object * child = f.m_children ? f.m_children[f.m_idx] : f.m_single_child;
            object_offset child_off;
            if (enter_node(child, child_off)) {
                m_tmp[f.m_tmp_base + f.m_idx] = child_off;
                f.m_idx++;
            }
            continue;
        }

        deep_frame done = f;
        stack.pop_back();
        object * cur = done.m_obj;
        size_t base  = done.m_tmp_base;
        size_t n     = done.m_num_children;
        uint8_t tag  = lean_ptr_tag(cur);
        object_offset off;

        if (LEAN_LIKELY(tag <= LeanMaxCtorTag)) {
            size_t sz = small_object_byte_size(cur);
            size_t objs_end = sizeof(lean_object) + n * sizeof(void*);
            object * new_o = static_cast<object *>(alloc_uninit(sz));
            lean_set_non_heap_header(new_o, sz, tag, static_cast<unsigned>(n));
            std::memcpy(lean_ctor_obj_cptr(new_o), m_tmp.ptr(base), n * sizeof(void*));
            if (sz > objs_end)
                std::memcpy(reinterpret_cast<char *>(new_o) + objs_end,
                            reinterpret_cast<char const *>(cur) + objs_end,
                            sz - objs_end);
            m_tmp.pop_frame(base);
            off = save_max_sharing(new_o, sz);
        } else {
            switch (tag) {
            case LeanArray: {
                size_t obj_sz = sizeof(lean_array_object) + sizeof(void*) * n;
                lean_array_object * new_o = static_cast<lean_array_object *>(alloc_aligned(obj_sz));
                lean_set_non_heap_header_for_big(&new_o->m_header, LeanArray, 0);
                new_o->m_size     = n;
                new_o->m_capacity = n;
                std::memcpy(new_o->m_data, m_tmp.ptr(base), n * sizeof(void*));
                m_tmp.pop_frame(base);
                off = save_max_sharing(&new_o->m_header, obj_sz);
                break;
            }
            case LeanThunk: {
                object_offset c = m_tmp[base];
                m_tmp.pop_frame(base);
                constexpr size_t sz = sizeof(lean_thunk_object);
                lean_thunk_object * r = static_cast<lean_thunk_object *>(alloc_aligned(sz));
                lean_set_non_heap_header(&r->m_header, sz, LeanThunk, lean_ptr_other(cur));
                r->m_value.store(c, std::memory_order_relaxed);
                r->m_closure.store(nullptr, std::memory_order_relaxed);
                off = save_max_sharing(&r->m_header, sz);
                break;
            }
            case LeanTask: {
                object_offset c = m_tmp[base];
                m_tmp.pop_frame(base);
                lean_assert(lean_to_task(cur)->m_imp.load(std::memory_order_relaxed) == nullptr);
                constexpr size_t sz = sizeof(lean_task_object);
                lean_task_object * r = static_cast<lean_task_object *>(alloc_aligned(sz));
                lean_set_non_heap_header(&r->m_header, sz, LeanTask, lean_ptr_other(cur));
                r->m_value.store(c, std::memory_order_relaxed);
                r->m_imp.store(nullptr, std::memory_order_relaxed);
                off = save_max_sharing(&r->m_header, sz);
                break;
            }
            case LeanPromise: {
                object_offset c = m_tmp[base];
                m_tmp.pop_frame(base);
                constexpr size_t sz = sizeof(lean_promise_object);
                lean_promise_object * r = static_cast<lean_promise_object *>(alloc_aligned(sz));
                lean_set_non_heap_header(&r->m_header, sz, LeanPromise, lean_ptr_other(cur));
                r->m_result = reinterpret_cast<lean_task_object *>(c);
                off = save_max_sharing(&r->m_header, sz);
                break;
            }
            case LeanRef: {
                object_offset c = m_tmp[base];
                m_tmp.pop_frame(base);
                constexpr size_t sz = sizeof(lean_ref_object);
                lean_ref_object * r = static_cast<lean_ref_object *>(alloc_aligned(sz));
                lean_set_non_heap_header(&r->m_header, sz, LeanRef, lean_ptr_other(cur));
                r->m_value = c;
                off = offset_of(&r->m_header);
                break;
            }
            case LeanClosure: {
                lean_closure_object * src = lean_to_closure(cur);
                size_t sz = sizeof(lean_closure_object) + sizeof(void*) * n;
                lean_closure_object * r = static_cast<lean_closure_object *>(alloc_aligned(sz));
                lean_set_non_heap_header(&r->m_header, sz, LeanClosure, lean_ptr_other(cur));
                r->m_fun = src->m_fun;
                std::memset(reinterpret_cast<char *>(r) + offsetof(lean_closure_object, m_arity), 0,
                            offsetof(lean_closure_object, m_objs) - offsetof(lean_closure_object, m_arity));
                r->m_arity     = src->m_arity;
                r->m_num_fixed = src->m_num_fixed;
                std::memcpy(r->m_objs, m_tmp.ptr(base), n * sizeof(void*));
                m_tmp.pop_frame(base);
                size_t fn_field_off = reinterpret_cast<char *>(&r->m_fun) - reinterpret_cast<char *>(m_begin);
                m_closure_offsets.push_back(fn_field_off);
                off = offset_of(&r->m_header);
                break;
            }
            default:
                lean_unreachable();
            }
        }

        uint64_t ch = obj_slot::hash(cur);
        m_obj_table.insert(m_obj_table.find_empty(ch), obj_slot{cur, off});
        if (stack.empty())
            return off;
        deep_frame & parent = stack.back();
        m_tmp[parent.m_tmp_base + parent.m_idx] = off;
        parent.m_idx++;
    }
}

__attribute__((noinline))
object_offset object_compactor::compact_special(object * o, uint8_t tag) {
    switch (tag) {
    case LeanString:          return insert_string(o);
    case LeanArray:           return insert_array(o);
    case LeanScalarArray:     return insert_sarray(o);
    case LeanThunk:           return insert_thunk(o);
    case LeanTask:            return insert_task(o);
    case LeanPromise:         return insert_promise(o);
    case LeanRef:             return insert_ref(o);
    case LeanClosure:         return insert_closure(o);
    case LeanExternal:        throw exception("external objects cannot be compacted");
    default:                  lean_unreachable();
    }
}

object_offset object_compactor::insert_sarray(object * o) {
    size_t sz        = lean_sarray_size(o);
    unsigned elem_sz = lean_sarray_elem_size(o);
    size_t data_sz   = elem_sz * sz;
    size_t obj_sz    = sizeof(lean_sarray_object) + data_sz;
    lean_sarray_object * new_o = static_cast<lean_sarray_object *>(alloc_uninit(obj_sz));
    lean_set_non_heap_header_for_big(&new_o->m_header, LeanScalarArray, elem_sz);
    new_o->m_size     = sz;
    new_o->m_capacity = sz;
    if (data_sz > 0)
        std::memcpy(new_o->m_data, lean_to_sarray(o)->m_data, data_sz);
    return save_max_sharing(&new_o->m_header, obj_sz);
}

object_offset object_compactor::insert_string(object * o) {
    size_t sz     = lean_string_size(o);
    size_t len    = lean_string_len(o);
    size_t obj_sz = sizeof(lean_string_object) + sz;
    lean_string_object * new_o = static_cast<lean_string_object *>(alloc_uninit(obj_sz));
    lean_set_non_heap_header_for_big(&new_o->m_header, LeanString, 0);
    new_o->m_size     = sz;
    new_o->m_capacity = sz;
    new_o->m_length   = len;
    std::memcpy(new_o->m_data, lean_to_string(o)->m_data, sz);
    return save_max_sharing(&new_o->m_header, obj_sz);
}

__attribute__((noinline))
object_offset object_compactor::insert_generic_constructor(object * o, uint8_t tag, unsigned num_objs, size_t sz) {
    size_t objs_end = sizeof(lean_object) + num_objs * sizeof(void*);
    if (num_objs == 0) {
        object * new_o = static_cast<object *>(alloc_uninit(sz));
        lean_set_non_heap_header(new_o, sz, tag, 0);
        if (sz > sizeof(lean_object))
            std::memcpy(reinterpret_cast<char *>(new_o) + sizeof(lean_object),
                        reinterpret_cast<char const *>(o) + sizeof(lean_object),
                        sz - sizeof(lean_object));
        return save_max_sharing(new_o, sz);
    }
    object * const * fields = lean_ctor_obj_cptr(o);
    size_t base = m_tmp.push_frame(num_objs);
    for (unsigned i = 0; i < num_objs; i++) {
        object_offset c = to_offset(fields[i]);
        m_tmp[base + i] = c;
    }
    object * new_o = static_cast<object *>(alloc_uninit(sz));
    lean_set_non_heap_header(new_o, sz, tag, num_objs);
    std::memcpy(lean_ctor_obj_cptr(new_o), m_tmp.ptr(base), num_objs * sizeof(void*));
    if (sz > objs_end)
        std::memcpy(reinterpret_cast<char *>(new_o) + objs_end,
                    reinterpret_cast<char const *>(o) + objs_end,
                    sz - objs_end);
    m_tmp.pop_frame(base);
    return save_max_sharing(new_o, sz);
}

LEAN_ALWAYS_INLINE object_offset object_compactor::insert_constructor(object * o, uint8_t tag) {
    unsigned num_objs = lean_ctor_num_objs(o);
    size_t sz = small_object_byte_size(o);
#if defined(__SIZEOF_INT128__)
    if constexpr (sizeof(void*) == 8) {
        object * const * fields = lean_ctor_obj_cptr(o);
        if (num_objs == 2) {
            if (LEAN_LIKELY(sz == 32)) {
                object_offset c0 = to_offset(fields[0]);
                object_offset c1 = to_offset(fields[1]);
                lean_object hdr;
                lean_set_non_heap_header(&hdr, 32, tag, 2);
                uint64_t w0, w3;
                std::memcpy(&w0, &hdr, 8);
                std::memcpy(&w3, reinterpret_cast<char const *>(o) + 24, 8);
                return save_words_4(w0, reinterpret_cast<uint64_t>(c0), reinterpret_cast<uint64_t>(c1), w3);
            }
            if (sz == 24) {
                object_offset c0 = to_offset(fields[0]);
                object_offset c1 = to_offset(fields[1]);
                lean_object hdr;
                lean_set_non_heap_header(&hdr, 24, tag, 2);
                uint64_t w0;
                std::memcpy(&w0, &hdr, 8);
                return save_words_3(w0, reinterpret_cast<uint64_t>(c0), reinterpret_cast<uint64_t>(c1));
            }
        } else if (num_objs == 1) {
            if (sz == 24) {
                object_offset c0 = to_offset(fields[0]);
                lean_object hdr;
                lean_set_non_heap_header(&hdr, 24, tag, 1);
                uint64_t w0, w2;
                std::memcpy(&w0, &hdr, 8);
                std::memcpy(&w2, reinterpret_cast<char const *>(o) + 16, 8);
                return save_words_3(w0, reinterpret_cast<uint64_t>(c0), w2);
            }
            if (sz == 16) {
                object_offset c0 = to_offset(fields[0]);
                lean_object hdr;
                lean_set_non_heap_header(&hdr, 16, tag, 1);
                uint64_t w0;
                std::memcpy(&w0, &hdr, 8);
                return save_words_2(w0, reinterpret_cast<uint64_t>(c0));
            }
        } else if (num_objs == 3 && sz == 40) {
            object_offset c0 = to_offset(fields[0]);
            object_offset c1 = to_offset(fields[1]);
            object_offset c2 = to_offset(fields[2]);
            lean_object hdr;
            lean_set_non_heap_header(&hdr, 40, tag, 3);
            uint64_t w0, w4;
            std::memcpy(&w0, &hdr, 8);
            std::memcpy(&w4, reinterpret_cast<char const *>(o) + 32, 8);
            return save_words_5(w0, reinterpret_cast<uint64_t>(c0), reinterpret_cast<uint64_t>(c1),
                                reinterpret_cast<uint64_t>(c2), w4);
        }
    }
#endif
    return insert_generic_constructor(o, tag, num_objs, sz);
}

object_offset object_compactor::insert_array(object * o) {
    size_t sz = array_size(o);
    size_t obj_sz = sizeof(lean_array_object) + sizeof(void*) * sz;
    if (sz == 0) {
        lean_array_object * new_o = static_cast<lean_array_object *>(alloc_aligned(sizeof(lean_array_object)));
        lean_set_non_heap_header_for_big(&new_o->m_header, LeanArray, 0);
        new_o->m_size     = 0;
        new_o->m_capacity = 0;
        return save_max_sharing(&new_o->m_header, sizeof(lean_array_object));
    }
    object * const * src = lean_array_cptr(o);
    size_t base = m_tmp.push_frame(sz);
    for (size_t i = 0; i < sz; i++) {
        object_offset c = to_offset(src[i]);
        m_tmp[base + i] = c;
    }
    lean_array_object * new_o = static_cast<lean_array_object *>(alloc_aligned(obj_sz));
    lean_set_non_heap_header_for_big(&new_o->m_header, LeanArray, 0);
    new_o->m_size     = sz;
    new_o->m_capacity = sz;
    std::memcpy(new_o->m_data, m_tmp.ptr(base), sz * sizeof(void*));
    m_tmp.pop_frame(base);
    return save_max_sharing(&new_o->m_header, obj_sz);
}

object_offset object_compactor::insert_thunk(object * o) {
    object_offset c = to_offset(lean_thunk_get(o));
    constexpr size_t sz = sizeof(lean_thunk_object);
    lean_thunk_object * r = static_cast<lean_thunk_object *>(alloc_aligned(sz));
    lean_set_non_heap_header(&r->m_header, sz, LeanThunk, lean_ptr_other(o));
    r->m_value.store(c, std::memory_order_relaxed);
    r->m_closure.store(nullptr, std::memory_order_relaxed);
    return save_max_sharing(&r->m_header, sz);
}

object_offset object_compactor::insert_ref(object * o) {
    object_offset c = to_offset(lean_to_ref(o)->m_value);
    constexpr size_t sz = sizeof(lean_ref_object);
    lean_ref_object * r = static_cast<lean_ref_object *>(alloc_aligned(sz));
    lean_set_non_heap_header(&r->m_header, sz, LeanRef, lean_ptr_other(o));
    r->m_value = c;
    // must NOT be max-shared
    return offset_of(&r->m_header);
}

object_offset object_compactor::insert_task(object * o) {
    object_offset c = to_offset(lean_task_get(o));
    lean_assert(lean_to_task(o)->m_imp.load(std::memory_order_relaxed) == nullptr);
    constexpr size_t sz = sizeof(lean_task_object);
    lean_task_object * r = static_cast<lean_task_object *>(alloc_aligned(sz));
    lean_set_non_heap_header(&r->m_header, sz, LeanTask, lean_ptr_other(o));
    r->m_value.store(c, std::memory_order_relaxed);
    r->m_imp.store(nullptr, std::memory_order_relaxed);
    return save_max_sharing(&r->m_header, sz);
}

object_offset object_compactor::insert_closure(object * o) {
    if (!m_allow_closures) {
        throw exception("Closures cannot be compacted (unless explicitly calling "
                        "`CompactedRegion.save (allowClosures := true)`). One possible cause of this error is "
                        "trying to store a function in a persistent environment extension.");
    }
    lean_closure_object * src = lean_to_closure(o);
    unsigned n = src->m_num_fixed;
    size_t base = m_tmp.push_frame(n);
    for (unsigned i = 0; i < n; i++) {
        object_offset c = to_offset(src->m_objs[i]);
        m_tmp[base + i] = c;
    }
    size_t sz = sizeof(lean_closure_object) + sizeof(void*) * n;
    lean_closure_object * r = static_cast<lean_closure_object *>(alloc_aligned(sz));
    lean_set_non_heap_header(&r->m_header, sz, LeanClosure, lean_ptr_other(o));
    r->m_fun = src->m_fun;
    std::memset(reinterpret_cast<char *>(r) + offsetof(lean_closure_object, m_arity), 0,
                offsetof(lean_closure_object, m_objs) - offsetof(lean_closure_object, m_arity));
    r->m_arity     = src->m_arity;
    r->m_num_fixed = src->m_num_fixed;
    if (n > 0)
        std::memcpy(r->m_objs, m_tmp.ptr(base), n * sizeof(void*));
    m_tmp.pop_frame(base);
    // Record the buffer-relative offset of `r`'s `m_fun` field so the reader can patch
    // closure fn pointers on load without scanning the compacted region.
    size_t fn_field_off = reinterpret_cast<char *>(&r->m_fun) - reinterpret_cast<char *>(m_begin);
    m_closure_offsets.push_back(fn_field_off);
    return offset_of(&r->m_header);
}

object_offset object_compactor::insert_promise(object * o) {
    object_offset c = to_offset(reinterpret_cast<object *>(lean_to_promise(o)->m_result));
    constexpr size_t sz = sizeof(lean_promise_object);
    lean_promise_object * r = static_cast<lean_promise_object *>(alloc_aligned(sz));
    lean_set_non_heap_header(&r->m_header, sz, LeanPromise, lean_ptr_other(o));
    r->m_result = reinterpret_cast<lean_task_object *>(c);
    return save_max_sharing(&r->m_header, sz);
}

void object_compactor::operator()(object * o) {
    lean_assert(m_tmp.empty());
    m_rec_depth = 0;
    try {
        // Allocate the root-address slot first (see below). We store an offset rather
        // than a pointer because `m_begin` may be reallocated while compacting `o`.
        size_t root_offset =
            static_cast<char *>(alloc(sizeof(object_offset))) - static_cast<char *>(m_begin);
        object_offset off = to_offset(o);
        object_offset * root = reinterpret_cast<object_offset *>(static_cast<char *>(m_begin) + root_offset);
        *root = off;
    } catch (...) {
        m_tmp.pop_frame(0);
        m_rec_depth = 0;
        throw;
    }
}

region_reader::region_reader(size_t sz, void * data, void * base_addr,
                             std::vector<region_view> dep_regions,
                             std::vector<std::pair<size_t, ptrdiff_t>> lib_relocs,
                             std::vector<size_t> closure_offsets):
    m_size(sz),
    m_base_addr(base_addr),
    m_begin(data),
    m_next(data),
    m_end(static_cast<char*>(data) + sz),
    m_dep_regions(std::move(dep_regions)),
    m_lib_relocs(std::move(lib_relocs)),
    m_closure_offsets(std::move(closure_offsets)) {
    // Sort + overlap validation are deferred to `sort_and_validate_dep_regions()`: needed only
    // before the fixup walk; the fast path in `read()` skips both. Doing them eagerly here was
    // an O(N log N) per construction over a `dep_regions` array that grows linearly across
    // successive `CompactedRegion.read` calls (e.g. `--incr-load` chaining 9000+ dep oleans).
}

void region_reader::sort_and_validate_dep_regions() {
    std::sort(m_dep_regions.begin(), m_dep_regions.end(),
              [](region_view const & a, region_view const & b) { return a.base_addr < b.base_addr; });
    // Reject overlapping saved address ranges: `fix_object_ptr` resolves cross-region pointers
    // by binary-searching `base_addr`s, and would silently translate via the wrong region if
    // two deps overlap (or if a dep overlaps our own range).
    for (size_t i = 1; i < m_dep_regions.size(); i++) {
        region_view const & prev = m_dep_regions[i - 1];
        region_view const & curr = m_dep_regions[i];
        if (reinterpret_cast<size_t>(prev.base_addr) + prev.size
                > reinterpret_cast<size_t>(curr.base_addr)) {
            throw exception("region_reader: dep regions have overlapping `base_addr` ranges");
        }
    }
    size_t self_base = reinterpret_cast<size_t>(m_base_addr);
    size_t self_end = self_base + m_size;
    for (region_view const & dep : m_dep_regions) {
        size_t dep_base = reinterpret_cast<size_t>(dep.base_addr);
        size_t dep_end = dep_base + dep.size;
        if (self_base < dep_end && dep_base < self_end) {
            throw exception("region_reader: own region overlaps a dep region's `base_addr` range");
        }
    }
}

__attribute__((noinline))
object * region_reader::fix_dep_object_ptr(size_t addr) const {
    char * addr_ptr = reinterpret_cast<char *>(addr);
    std::vector<region_view>::const_iterator upper = std::upper_bound(
        m_dep_regions.begin(), m_dep_regions.end(), addr_ptr,
        [](char * a, region_view const & r) { return a < static_cast<char *>(r.base_addr); });
    if (upper != m_dep_regions.begin()) {
        region_view const & dep = *(upper - 1);
        size_t dep_base = reinterpret_cast<size_t>(dep.base_addr);
        if (addr < dep_base + dep.size) {
            return reinterpret_cast<object*>(static_cast<char*>(dep.begin) + (addr - dep_base));
        }
    }
    lean_unreachable();
}

LEAN_ALWAYS_INLINE object * region_reader::fix_object_ptr(object * o) {
    if (lean_is_scalar(o)) return o;
    size_t addr = reinterpret_cast<size_t>(o);
    size_t self_off = addr - reinterpret_cast<size_t>(m_base_addr);
    if (LEAN_LIKELY(self_off < m_size)) {
        return reinterpret_cast<object*>(static_cast<char*>(m_begin) + self_off);
    }
    return fix_dep_object_ptr(addr);
}

LEAN_ALWAYS_INLINE void region_reader::move(size_t d) {
    lean_assert(m_next < m_end);
    d = (d + sizeof(void*) - 1) & ~(sizeof(void*) - 1);
    m_next = static_cast<char*>(m_next) + d;
}

inline void region_reader::fix_constructor(object * o) {
    lean_assert(!lean_has_rc(o));
    object ** it  = lean_ctor_obj_cptr(o);
    object ** end = it + lean_ctor_num_objs(o);
    for (; it != end; it++) {
        *it = fix_object_ptr(*it);
    }
    lean_assert(o->m_cs_sz > 0 && o->m_cs_sz < 4192);
    move(o->m_cs_sz);
}

inline void region_reader::fix_array(object * o) {
    object ** it  = lean_array_cptr(o);
    object ** end = it + lean_array_size(o);
    for (; it != end; it++) {
        *it = fix_object_ptr(*it);
    }
    m_next = end;
}

inline void region_reader::fix_thunk(object * o) {
    lean_thunk_object * t = lean_to_thunk(o);
    t->m_value.store(fix_object_ptr(t->m_value.load(std::memory_order_relaxed)), std::memory_order_relaxed);
    move(sizeof(lean_thunk_object));
}

inline void region_reader::fix_ref(object * o) {
    lean_to_ref(o)->m_value = fix_object_ptr(lean_to_ref(o)->m_value);
    move(sizeof(lean_ref_object));
}

inline void region_reader::fix_task(object * o) {
    lean_task_object * t = lean_to_task(o);
    t->m_value.store(fix_object_ptr(t->m_value.load(std::memory_order_relaxed)), std::memory_order_relaxed);
    move(sizeof(lean_task_object));
}

inline void region_reader::fix_promise(object * o) {
    lean_to_promise(o)->m_result = reinterpret_cast<lean_task_object *>(
        fix_object_ptr(reinterpret_cast<lean_object *>(lean_to_promise(o)->m_result)));
    move(sizeof(lean_promise_object));
}

inline void region_reader::fix_closure(object * o) {
    // Fix captured object pointers. The closure's `m_fun` is relocated separately
    // via `m_closure_offsets` before the walk runs.
    object ** it  = lean_closure_arg_cptr(o);
    object ** end = it + lean_closure_num_fixed(o);
    for (; it != end; it++)
        *it = fix_object_ptr(*it);
    m_next = end;
}

object * region_reader::read() {
    if (m_next == m_end)
        return nullptr; /* all objects have been read */

    // Check if any closure fn ptr relocation is actually needed
    bool needs_fn_reloc = false;
    for (std::pair<size_t, ptrdiff_t> const & reloc : m_lib_relocs) {
        if (reloc.second != 0) { needs_fn_reloc = true; break; }
    }

    // Apply closure fn-pointer relocations directly via the offset list rather than
    // by scanning the compacted region for closure tags.
    if (needs_fn_reloc && !m_closure_offsets.empty()) {
        char * begin = static_cast<char *>(m_begin);
        for (size_t off : m_closure_offsets) {
            void ** fn_field = reinterpret_cast<void **>(begin + off);
            size_t fn = reinterpret_cast<size_t>(*fn_field);
            std::vector<std::pair<size_t, ptrdiff_t>>::const_iterator upper =
                std::upper_bound(m_lib_relocs.begin(), m_lib_relocs.end(), fn,
                    [](size_t addr, std::pair<size_t, ptrdiff_t> const & e) { return addr < e.first; });
            if (upper != m_lib_relocs.begin()) {
                ptrdiff_t delta = (upper - 1)->second;
                if (delta != 0)
                    *fn_field = reinterpret_cast<void *>(static_cast<ptrdiff_t>(fn) + delta);
            }
        }
    }

    if (m_begin == m_base_addr) {
        bool needs_dep_reloc = false;
        for (region_view const & dep : m_dep_regions) {
            if (dep.begin != dep.base_addr) { needs_dep_reloc = true; break; }
        }
        if (!needs_dep_reloc) {
            // Fast path: own pointers and all dep pointers are already correct, so the saved root
            // pointer needs no fixup and the structural walk can be skipped entirely. This also
            // lets us avoid sorting and validating `m_dep_regions` (the dominant cost when chaining
            // many dep oleans into a single `region_reader`).
            object * root = *static_cast<object_offset *>(m_next);
            m_end = m_next;
            return root;
        }
    }

    // Slow path: dep-region fixup needed. Sort and validate dep regions now.
    sort_and_validate_dep_regions();
    object * root = fix_object_ptr(*static_cast<object_offset *>(m_next));
    move(sizeof(object_offset));

    while (m_next < m_end) {
        object * curr = reinterpret_cast<object*>(m_next);
        uint8 tag = lean_ptr_tag(curr);
        if (LEAN_LIKELY(tag <= LeanMaxCtorTag)) {
            fix_constructor(curr);
        } else {
            switch (tag) {
            case LeanClosure:         fix_closure(curr); break;
            case LeanArray:           fix_array(curr); break;
            case LeanScalarArray:     move(lean_sarray_byte_size(curr)); break;
            case LeanString:          move(lean_string_byte_size(curr)); break;
            case LeanThunk:           fix_thunk(curr); break;
            case LeanRef:             fix_ref(curr); break;
            case LeanTask:            fix_task(curr); break;
            case LeanPromise:         fix_promise(curr); break;
            case LeanExternal:        lean_unreachable();
            default:                  lean_unreachable();
            }
        }
    }
    return root;
}

}
