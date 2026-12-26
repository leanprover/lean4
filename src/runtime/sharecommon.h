/*
Copyright (c) 2024 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#pragma once
#include <vector>
#include "runtime/object.h"
#include "util/alloc.h"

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
    lean::unordered_map<lean_object *, lean_object *> m_cache;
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
    enum class intern_mode { lookup, insert, copy_small };
    template<intern_mode mode, unsigned num_objs = 0, unsigned scalar_sz = 0>
    lean_object * intern(lean_object * a);
    template<unsigned scalar_sz, typename... Fields>
    lean_object * save_small(lean_object * a, Fields... fields);
    lean_object * lookup_shared(lean_object * a);
    /*
    If `true`, `check_cache` will also check `m_set`.
    This is useful when the input term may contain terms that have already
    been hashconsed.
    */
    bool m_check_set;

    lean_object * check_cache(lean_object * a);
    lean_object * save(lean_object * a, lean_object * new_a);
    lean_object * visit_terminal(lean_object * a);
    lean_object * visit_array(lean_object * a);
    lean_object * visit_ctor(lean_object * a);
    lean_object * visit(lean_object * a);
public:
    sharecommon_quick_fn(bool s = false):m_check_set(s) {}
    void set_check_set(bool f) { m_check_set = f; }
    lean_object * operator()(lean_object * a) {
        return visit(a);
    }
};

};
