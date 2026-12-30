/*
Copyright (c) 2024 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#pragma once
#include <vector>
#include "runtime/object.h"
#include "util/flat_table.h"

namespace lean {
extern "C" LEAN_EXPORT uint8 lean_sharecommon_eq(b_obj_arg o1, b_obj_arg o2);
extern "C" LEAN_EXPORT uint64_t lean_sharecommon_hash(b_obj_arg o);

/*
A faster version of `sharecommon_fn` which only uses a local state.
It optimizes the number of RC operations, the strategy for caching results,
and uses C++ hashmap.
*/
class LEAN_EXPORT sharecommon_quick_fn {
protected:
    /*
    We use `m_cache` to ensure we do **not** traverse a DAG as a tree.
    We use pointer equality for this collection.
    */
    struct cache_slot {
        lean_object * m_key; // `nullptr` if empty
        lean_object * m_val;
        bool empty() const { return m_key == nullptr; }
        static uint64_t hash(lean_object * o) { return reinterpret_cast<uintptr_t>(o) * 0x9E3779B97F4A7C15ull; }
        uint64_t hash() const { return hash(m_key); }
    };
    flat_table<cache_slot, 6> m_cache;
    // The hash-consing table uses linear probing and never removes entries.
    // A null pointer marks an empty slot. The mask is zero until the first insertion.
    struct shared_entry {
        lean_object * m_obj;
        size_t m_hash;
    };
    std::vector<shared_entry> m_set;
    size_t m_set_size = 0;
    size_t m_set_mask = 0;
    void grow_set();

    // Both modes return the canonical object. `direct` stores the supplied object on a miss
    // and leaves reference counting to the caller. `copy_small` returns an owned reference
    // and consumes the stack key's child references, transferring them to a heap copy on
    // a miss or releasing them on a hit.
    enum class insert_mode { direct, copy_small };
    template<insert_mode mode, unsigned num_objs = 0, unsigned scalar_sz = 0>
    lean_object * insert(lean_object * a);
    template<unsigned scalar_sz, typename... Fields>
    lean_object * save_small(lean_object * a, Fields... fields);

    lean_object * check_cache(lean_object * a);
    lean_object * save(lean_object * a, lean_object * new_a);
    lean_object * visit_terminal(lean_object * a);
    lean_object * visit_array(lean_object * a);
    lean_object * visit_ctor(lean_object * a);
    lean_object * visit(lean_object * a);
public:
    lean_object * operator()(lean_object * a) {
        return visit(a);
    }
};

};
