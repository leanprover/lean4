/*
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#pragma once
#include "util/flat_table.h"
#include "kernel/expr.h"

namespace lean {
/* Tables for the caches of the type checker. Keys are compared using structural equality.
   They retain their keys and values. */
class expr_table_core {
protected:
    struct slot {
        object * m_a;    // `nullptr` if empty
        object * m_b;
        uint64_t m_hash; // we store it to avoid reading `m_a` when probing
        bool empty() const { return m_a == nullptr; }
        uint64_t hash() const { return m_hash; }
    };
    flat_table<slot, 5> m_table;
    static uint64_t mix(uint64_t h) { return h * 0x9E3779B97F4A7C15ull; }
    void insert_core(object * a, object * b, uint64_t h) {
        m_table.insert_new(slot{a, b, h});
        lean_inc(a);
        lean_inc(b);
    }
    expr_table_core() {}
    ~expr_table_core() { m_table.for_each([](slot const & s) { lean_dec(s.m_a); lean_dec(s.m_b); }); }
};

/* Map from expressions to objects. */
class expr_table : expr_table_core {
public:
    /* The value for `e`, or `nullptr`. The table retains it. */
    b_obj_res find(expr const & e) const {
        uint64_t h = mix(hash(e));
        slot const * s = m_table.find(h, [&](slot const & s) { return s.m_hash == h && TO_REF(expr, s.m_a) == e; });
        return s ? s->m_b : nullptr;
    }
    /* If there is already a value for `e`, keep it. Reducing `e` can reach `e` again and insert one. */
    void insert(expr const & e, b_obj_arg v) {
        if (!find(e)) insert_core(e.raw(), v, mix(hash(e)));
    }
};

/* Set of unordered pairs of expressions. */
class expr_pair_table : expr_table_core {
    static uint64_t hash_pair(expr const & t, expr const & s) {
        // Commutative, so we do not need to order the pair. The product separates pairs with the same sum.
        uint64_t h1 = hash(t), h2 = hash(s);
        return mix((h1 + h2) ^ mix(h1 * h2));
    }
public:
    bool contains(expr const & t, expr const & s) const {
        uint64_t h = hash_pair(t, s);
        return m_table.find(h, [&](slot const & e) {
                if (e.m_hash != h) return false;
                expr const & a = TO_REF(expr, e.m_a);
                expr const & b = TO_REF(expr, e.m_b);
                return (a == t && b == s) || (a == s && b == t);
            }) != nullptr;
    }
    void insert(expr const & t, expr const & s) {
        if (!contains(t, s)) insert_core(t.raw(), s.raw(), hash_pair(t, s));
    }
};
}
