/*
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#include <cstring>
#include <new>
#include <vector>
#include "runtime/sharecommon.h"
#include "runtime/hash.h"

namespace lean {

extern "C" LEAN_EXPORT uint8 lean_sharecommon_eq(b_obj_arg o1, b_obj_arg o2) {
    lean_assert(!lean_is_scalar(o1));
    lean_assert(!lean_is_scalar(o2));
    // compare relevant parts of the header
    uint8_t tag = lean_ptr_tag(o1);
    if (tag != lean_ptr_tag(o2)) return false;
    if (lean_ptr_other(o1) != lean_ptr_other(o2)) return false;
    size_t sz1 = object_data_byte_size(o1);
    size_t sz2 = object_data_byte_size(o2);
    if (sz1 != sz2) return false;
    if (tag == LeanScalarArray) {
        // Ignore the capacity, which differs e.g. between equal big numbers.
        return memcmp(lean_sarray_cptr(o1), lean_sarray_cptr(o2), sz1 - sizeof(lean_sarray_object)) == 0;
    } else {
        size_t header_sz = sizeof(lean_object);
        lean_assert(sz1 >= header_sz);
        // compare objects' bodies
        return memcmp(reinterpret_cast<char*>(o1) + header_sz, reinterpret_cast<char*>(o2) + header_sz, sz1 - header_sz) == 0;
    }
}

extern "C" LEAN_EXPORT uint64_t lean_sharecommon_hash(b_obj_arg o) {
    lean_assert(!lean_is_scalar(o));
    size_t sz = object_data_byte_size(o);
    size_t header_sz = sizeof(lean_object);
    uint8_t tag = lean_ptr_tag(o);
    if (tag == LeanScalarArray) {
        // Ignore the capacity, as in `lean_sharecommon_eq`.
        return hash_str(sz - sizeof(lean_sarray_object), lean_sarray_cptr(o), hash(tag, lean_ptr_other(o)));
    } else {
        // hash relevant parts of the header
        unsigned init = hash(tag, lean_ptr_other(o));
        // hash body
        return hash_str(sz - header_sz, reinterpret_cast<unsigned char const *>(o) + header_sz, init);
    }
}

static obj_res mk_pair(obj_arg a, obj_arg b) {
    object * r = alloc_cnstr(0, 2, 0);
    lean_ctor_set(r, 0, a);
    lean_ctor_set(r, 1, b);
    // std::cout << "mk_pair " << a << " " << b << std::endl;
    return r;
}

class sharecommon_state {
protected:
    object * m_map_find;
    object * m_map_insert;
    object * m_set_find;
    object * m_set_insert;
    object * m_map;
    object * m_set;
public:
    sharecommon_state(b_obj_arg tc, obj_arg s) {
        m_map_find   = lean_ctor_get(tc, 1);
        m_map_insert = lean_ctor_get(tc, 2);
        m_set_find   = lean_ctor_get(tc, 3);
        m_set_insert = lean_ctor_get(tc, 4);
        m_map = lean_ctor_get(s, 0); lean_inc(m_map);
        m_set = lean_ctor_get(s, 1); lean_inc(m_set);
        // std::cout << "sharecommon_state " << m_map << " " << m_set << std::endl;
        lean_dec(s);
    }

    ~sharecommon_state() {
        lean_dec(m_map);
        lean_dec(m_set);
    }

    obj_res pack(obj_arg a) {
        obj_res r = mk_pair(a, mk_pair(m_map, m_set));
        m_map = lean_box(0);
        m_set = lean_box(0);
        return r;
    }

    obj_res map_find(b_obj_arg k) {
        lean_inc(m_map_find); lean_inc(m_map); lean_inc(k);
        return lean_apply_2(m_map_find, m_map, k);
    }

    void map_insert(obj_arg k, obj_arg v) {
        lean_inc(m_map_insert);
        m_map = lean_apply_3(m_map_insert, m_map, k, v);
    }

    obj_res set_find(b_obj_arg o) {
        lean_inc(m_set_find); lean_inc(m_set); lean_inc(o);
        return lean_apply_2(m_set_find, m_set, o);
    }

    void set_insert(obj_arg o) {
        lean_inc(m_set_insert);
        m_set = lean_apply_2(m_set_insert, m_set, o);
    }
};

class sharecommon_fn {
    sharecommon_state         m_state;
    std::vector<lean_object*> m_children;
    std::vector<lean_object*> m_todo;

    void clear_children() {
        m_children.clear();
    }

    bool push_child(b_obj_arg a) {
        if (lean_is_scalar(a)) {
            m_children.push_back(a);
            return true;
        }
        switch (lean_ptr_tag(a)) {
        case LeanReserved:
            lean_unreachable();
        // We do not maximize sharing for the following kinds of objects
        case LeanThunk:
        case LeanTask:     case LeanRef:
        case LeanExternal: case LeanClosure:
        case LeanPromise:
            m_children.push_back(a);
            return true;
        default:
            break;
        }

        // Check whether we have already maximized sharing for `a`
        obj_res o = m_state.map_find(a);
        if (o != lean_box(0)) {
            obj_res r = lean_ctor_get(o, 0);
            lean_dec(o);
            // The map still has a reference to `r`
            m_children.push_back(r);
            // std::cout << "cached maximized " << r << "\n";
            return true;
        }

        m_todo.push_back(a);
        return false;
    }

    void save(b_obj_arg a, obj_arg new_a) {
        lean_assert(m_todo.size() > 0);
        lean_assert(m_todo.back() == a);
        m_todo.pop_back();
        obj_res opt_new_r = m_state.set_find(new_a);
        if (opt_new_r != lean_box(0)) {
            lean_dec(new_a); // we already have a maximally shared term equivalent to `new_a`
            new_a = lean_ctor_get(opt_new_r, 0);
            lean_inc(new_a);
            lean_dec(opt_new_r);
            lean_inc(a);
            m_state.map_insert(a, new_a);
            // std::cout << "already maximized " << new_a << "\n";
        } else {
            lean_inc(a);
            lean_inc_n(new_a, 3);
            m_state.set_insert(new_a);        // `new_a` is a new maximally shared term
            m_state.map_insert(a, new_a);     // `new_a` is the maximally shared representation for `a`
            m_state.map_insert(new_a, new_a); // `new_a` is the maximally shared representation for itself
            // std::cout << "new maximized " << new_a << "\n";
        }
    }

    void visit_array(b_obj_arg a) {
        clear_children();
        bool missing_children = false;
        size_t sz = array_size(a);
        for (size_t i = 0; i < sz; i++) {
            if (!push_child(lean_array_get_core(a, i))) {
                missing_children = true;
            }
        }
        if (missing_children)
            return;
        lean_array_object * new_a = (lean_array_object*)lean_alloc_array(sz, sz);
        for (size_t i = 0; i < sz; i++) {
            lean_inc(m_children[i]);
            lean_array_set_core((lean_object*)new_a, i, m_children[i]);
        }
        save(a, (lean_object*)new_a);
    }

    void visit_sarray(b_obj_arg a) {
        size_t sz        = lean_sarray_size(a);
        unsigned elem_sz = lean_sarray_elem_size(a);
        lean_sarray_object * new_a = (lean_sarray_object*)lean_alloc_sarray(elem_sz, sz, sz);
        memcpy(new_a->m_data, lean_to_sarray(a)->m_data, elem_sz*sz);
        save(a, (lean_object*)new_a);
    }

    void visit_string(b_obj_arg a) {
        size_t sz     = lean_string_size(a);
        size_t len    = lean_string_len(a);
        lean_string_object * new_a = (lean_string_object*)lean_alloc_string(sz, sz, len);
        lean_set_st_header((lean_object*)new_a, LeanString, 0);
        new_a->m_size     = sz;
        new_a->m_capacity = sz;
        new_a->m_length   = len;
        memcpy(new_a->m_data, lean_to_string(a)->m_data, sz);
        save(a, (lean_object*)new_a);
    }

    void visit_ctor(b_obj_arg a) {
        clear_children();
        unsigned num_objs  = lean_ctor_num_objs(a);
        bool missing_child = false;
        for (unsigned i = 0; i < num_objs; i++) {
            if (!push_child(lean_ctor_get(a, i))) {
                // std::cout << "missing_child " << a << " #" << i << " := " << lean_ctor_get(a, i) << std::endl;
                missing_child = true;
                lean_assert(m_todo.back() == lean_ctor_get(a, i));
            }
        }
        if (missing_child)
            return;
        unsigned tag           = lean_ptr_tag(a);
        unsigned sz            = small_object_byte_size(a);
        unsigned scalar_offset = sizeof(lean_object) + num_objs*sizeof(void*);
        unsigned scalar_sz     = sz - scalar_offset;
        lean_object * new_a    = lean_alloc_ctor(tag, num_objs, scalar_sz);
        for (unsigned i = 0; i < num_objs; i++) {
            lean_inc(m_children[i]);
            lean_ctor_set(new_a, i, m_children[i]);
        }
        if (scalar_sz > 0) {
            memcpy(reinterpret_cast<char*>(new_a) + scalar_offset, reinterpret_cast<char*>(a) + scalar_offset, scalar_sz);
        }
        save(a, new_a);
    }

public:
    sharecommon_fn(b_obj_arg tc, obj_arg s):m_state(tc, s) {}

    obj_res operator()(obj_arg a) {
        if (push_child(a)) {
            object * r = m_children.back();
            lean_inc(r);
            lean_dec(a);
            return m_state.pack(r);
        }
        while (!m_todo.empty()) {
            b_obj_arg curr = m_todo.back();
            // std::cout << "visiting " << curr << " " << static_cast<unsigned>(lean_ptr_tag(curr)) << "\n";
            switch (lean_ptr_tag(curr)) {
            case LeanClosure:         lean_unreachable();
            case LeanArray:           visit_array(curr); break;
            case LeanScalarArray:     visit_sarray(curr); break;
            case LeanString:          visit_string(curr); break;
            case LeanThunk:           lean_unreachable();
            case LeanTask:            lean_unreachable();
            case LeanPromise:         lean_unreachable();
            case LeanRef:             lean_unreachable();
            case LeanExternal:        lean_unreachable();
            case LeanReserved:        lean_unreachable();
            default:                  visit_ctor(curr); break;
            }
        }

        obj_res o = m_state.map_find(a);
        lean_assert(o != lean_box(0));
        obj_res r = lean_ctor_get(o, 0);
        lean_inc(r);
        lean_dec(o);
        lean_dec(a);
        return m_state.pack(r);
    }
};

// def State.shareCommon {α} {σ : @& StateFactory} (s : State σ) (a : α) : α × State σ
extern "C" LEAN_EXPORT obj_res lean_state_sharecommon(b_obj_arg tc, obj_arg s, obj_arg a) {
    return sharecommon_fn(tc, s)(a);
}


/*
  Both tables borrow their entries. The input keeps cache keys alive, and the result
  retains the canonical objects, including any strings or scalar arrays from the input.
*/

/*
  Only rebuilt constructors and arrays use this increment. These objects are single-threaded.
  Overflowing the count panics instead of wrapping into the sticky range, since further
  increments here would walk the count back out of it.
*/
static inline void inc_st(lean_object * o) {
#if defined(__GNUC__) || defined(__clang__)
    int rc;
    bool overflow = __builtin_add_overflow(lean_internal_get_rc(o), 1, &rc);
    // Storing before the test lets the increment stay a single instruction on the count.
    lean_internal_set_rc(o, rc);
    if (LEAN_UNLIKELY(overflow))
        lean_internal_panic_rc_overflow();
#else
    int rc = lean_internal_get_rc(o);
    if (LEAN_UNLIKELY(rc == INT_MAX))
        lean_internal_panic_rc_overflow();
    lean_internal_set_rc(o, rc + 1);
#endif
}

void sharecommon_quick_fn::grow_set() {
    decltype(m_set) slots(m_set.empty() ? 64 : 2 * m_set.size());
    size_t mask = slots.size() - 1;
    for (auto const & entry : m_set) {
        if (!entry.m_obj)
            continue;
        size_t i = entry.m_hash & mask;
        while (slots[i].m_obj)
            i = (i + 1) & mask;
        slots[i] = entry;
    }
    m_set.swap(slots);
    m_set_mask = mask;
}

// Keep the hash so growth need not read object contents.
template<sharecommon_quick_fn::intern_mode mode, unsigned num_objs, unsigned scalar_sz>
lean_object * sharecommon_quick_fn::intern(lean_object * a) {
    size_t h = lean_sharecommon_hash(a);
    size_t i = h & m_set_mask;
    if (m_set_mask) {
        while (lean_object * o = m_set[i].m_obj) {
            if (m_set[i].m_hash == h && lean_sharecommon_eq(o, a)) {
                if constexpr (mode == intern_mode::copy_small) {
                    // The temporary key owns its children, and the table borrows them.
                    for (unsigned j = 0; j < num_objs; ++j)
                        lean_dec(lean_ctor_get(a, j));
                    inc_st(o);
                }
                return o;
            }
            i = (i + 1) & m_set_mask;
        }
    }
    if constexpr (mode == intern_mode::lookup)
        return nullptr;
    if (3 * m_set_size >= 2 * m_set.size()) {
        grow_set();
        i = h & m_set_mask;
        while (m_set[i].m_obj)
            i = (i + 1) & m_set_mask;
    }
    if constexpr (mode == intern_mode::copy_small) {
        lean_object * copy = lean_alloc_ctor(lean_ptr_tag(a), num_objs, scalar_sz);
        memcpy(lean_ctor_obj_cptr(copy), lean_ctor_obj_cptr(a), num_objs * sizeof(void *) + scalar_sz);
        a = copy;
    }
    m_set[i] = {a, h};
    ++m_set_size;
    return a;
}

// Keep the optional structural lookup out of the pointer cache fast path.
__attribute__((noinline))
lean_object * sharecommon_quick_fn::lookup_shared(lean_object * a) {
    lean_object * result = intern<intern_mode::lookup>(a);
    if (result) {
        lean_assert(lean_is_st(result));
        inc_st(result);
    }
    return result;
}

lean_object * sharecommon_quick_fn::check_cache(lean_object * a) {
    if (!lean_is_exclusive(a)) {
        // We only check the cache if `a` is a shared object
        auto it = m_cache.find(a);
        if (it != m_cache.end()) {
            // All objects stored in the range of `m_cache` are single threaded.
            lean_assert(lean_is_st(it->second));
            // We increment the reference counter because this object
            // will be returned by `lean_sharecommon_quick` or stored into a new object.
            inc_st(it->second);
            return it->second;
        }
        if (m_check_set)
            return lookup_shared(a);
    }
    return nullptr;
}

/*
  `new_a` is a new object that is equal to `a`, but its subobjects are maximally shared.
*/
lean_object * sharecommon_quick_fn::save(lean_object * a, lean_object * new_a) {
    lean_assert(lean_is_st(new_a));
    lean_assert(lean_internal_get_rc(new_a) == 1);
    lean_object * result = intern<intern_mode::insert>(new_a);
    if (result != new_a) {
        DEBUG_CODE({
                if (lean_is_ctor(new_a)) {
                    lean_assert(lean_is_ctor(result));
                    unsigned num_objs = lean_ctor_num_objs(new_a);
                    lean_assert(lean_ctor_num_objs(result) == num_objs);
                    for (unsigned i = 0; i < num_objs; i++) {
                        lean_assert(lean_ctor_get(result, i) == lean_ctor_get(new_a, i));
                    }
                }
            });
        // The duplicate is exclusive and its children are still reachable through the result.
        if (lean_is_ctor(new_a)) {
            for (unsigned i = 0, n = lean_ctor_num_objs(new_a); i < n; ++i)
                lean_dec(lean_ctor_get(new_a, i));
            lean_free_small_object(new_a);
        } else {
            lean_dec_ref(new_a);
        }
        lean_assert(lean_is_st(result));
        inc_st(result);
        lean_assert(lean_internal_get_rc(result) > 1);
    }
    if (!lean_is_exclusive(a)) {
        // We only cache the result if `a` is a shared object.
        m_cache.insert(std::make_pair(a, result));
    }
    lean_assert(result == new_a || lean_internal_get_rc(result) > 1);
    lean_assert(result != new_a || lean_internal_get_rc(result) == 1);
    return result;
}

// `sarray` and `string`
lean_object * sharecommon_quick_fn::visit_terminal(lean_object * a) {
    a = intern<intern_mode::insert>(a);
    lean_inc_ref(a);
    return a;
}

lean_object * sharecommon_quick_fn::visit_array(lean_object * a) {
    lean_object * r = check_cache(a);
    if (r != nullptr) { lean_assert(lean_internal_get_rc(r) > 1); return r; }

    size_t sz = array_size(a);
    lean_array_object * new_a = (lean_array_object*)lean_alloc_array(sz, sz);
    for (size_t i = 0; i < sz; i++) {
        lean_array_set_core((lean_object*)new_a, i, visit(lean_array_get_core(a, i)));
    }
    return save(a, (lean_object*)new_a);
}

// Keep the temporary key out of recursive traversal frames.
template<unsigned scalar_sz, typename... Fields>
__attribute__((noinline))
lean_object * sharecommon_quick_fn::save_small(lean_object * a, Fields... fields) {
    constexpr unsigned num_objs = sizeof...(fields);
    constexpr size_t sz = sizeof(lean_ctor_object) + num_objs * sizeof(void *) + scalar_sz;
    alignas(lean_ctor_object) unsigned char storage[sz];
    lean_object * key = &(new (storage) lean_ctor_object)->m_header;
    lean_set_non_heap_header(key, sz, lean_ptr_tag(a), num_objs);
    unsigned i = 0;
    (lean_ctor_set(key, i++, fields), ...);
    if constexpr (scalar_sz > 0)
        memcpy(lean_ctor_scalar_cptr(key), lean_ctor_scalar_cptr(a), scalar_sz);
    lean_object * result = intern<intern_mode::copy_small, num_objs, scalar_sz>(key);
    if (!lean_is_exclusive(a))
        m_cache.insert(std::make_pair(a, result));
    return result;
}

lean_object * sharecommon_quick_fn::visit_ctor(lean_object * a) {
    lean_object * r = check_cache(a);
    if (r != nullptr) { lean_assert(lean_internal_get_rc(r) > 1); return r; }
    unsigned num_objs      = lean_ctor_num_objs(a);
    unsigned sz            = small_object_byte_size(a);
    constexpr size_t pair_size = sizeof(lean_ctor_object) + 2 * sizeof(void *);
    // This layout includes `Expr.app` and `Name.str`.
    if (LEAN_LIKELY(num_objs == 2 && sz == pair_size + 8)) {
        lean_object * x = visit(lean_ctor_get(a, 0));
        lean_object * y = visit(lean_ctor_get(a, 1));
        return save_small<8>(a, x, y);
    }
    if (num_objs == 2 && sz == pair_size) {
        lean_object * x = visit(lean_ctor_get(a, 0));
        lean_object * y = visit(lean_ctor_get(a, 1));
        return save_small<0>(a, x, y);
    }
    unsigned scalar_offset = sizeof(lean_object) + num_objs*sizeof(void*);
    unsigned scalar_sz     = sz - scalar_offset;
    if (num_objs == 1 && (scalar_sz == 8 || scalar_sz == 0)) {
        lean_object * x = visit(lean_ctor_get(a, 0));
        return scalar_sz == 8 ? save_small<8>(a, x) : save_small<0>(a, x);
    }
    unsigned tag = lean_ptr_tag(a);
    lean_object * new_a    = lean_alloc_ctor(tag, num_objs, scalar_sz);
    for (unsigned i = 0; i < num_objs; i++) {
        lean_ctor_set(new_a, i, visit(lean_ctor_get(a, i)));
    }
    if (scalar_sz > 0) {
        memcpy(reinterpret_cast<char*>(new_a) + scalar_offset, reinterpret_cast<char*>(a) + scalar_offset, scalar_sz);
    }
    return save(a, new_a);
}

/*
Recursion depth is the depth of the object graph. There is no stack overflow check: this relies
on the large default thread stack size (see `LEAN_DEFAULT_THREAD_STACK_SIZE`).
*/
lean_object * sharecommon_quick_fn::visit(lean_object * a) {
    if (lean_is_scalar(a)) {
        return a;
    }
    switch (lean_ptr_tag(a)) {
    /*
      Similarly to `sharecommon_fn`, we only maximally share arrays, scalar arrays, strings, and
      constructor objects.
    */
    case LeanClosure:         lean_inc_ref(a); return a;
    case LeanThunk:           lean_inc_ref(a); return a;
    case LeanTask:            lean_inc_ref(a); return a;
    case LeanPromise:         lean_inc_ref(a); return a;
    case LeanRef:             lean_inc_ref(a); return a;
    case LeanExternal:        lean_inc_ref(a); return a;
    case LeanReserved:        lean_inc_ref(a); return a;
    case LeanScalarArray:     return visit_terminal(a);
    case LeanString:          return visit_terminal(a);
    case LeanArray:           return visit_array(a);
    default:                  return visit_ctor(a);
    }
}

// def ShareCommon.shareCommon (a : @& α) : α := a
extern "C" LEAN_EXPORT obj_res lean_sharecommon_quick(obj_arg a) {
    return sharecommon_quick_fn()(a);
}
};
