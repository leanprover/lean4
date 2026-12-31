/*
Copyright (c) 2014 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#include <vector>
#include <memory>
#include <optional>
#include "runtime/alloc.h"
#include "runtime/interrupt.h"
#include "runtime/thread.h"
#include "kernel/expr.h"
#include "kernel/expr_sets.h"
#include "kernel/ptr_pair_set.h"
#include "util/alloc.h"

namespace lean {
/**
\brief Functional object for comparing expressions.

Remark if CompareBinderInfo is true, then functional object will also compare
binder information attached to lambda and Pi expressions
*/
template<bool CompareBinderInfo>
class expr_eq_fn {
    /* Most tests finish after a few nodes. Start remembering the pairs of shared subterms after this
       number of nodes. A larger comparison may repeat some of the first ones, but no more than that. */
    static constexpr size_t uncached_nodes = 32;
    std::optional<ptr_pair_set> m_cache;
    size_t m_counter = 0;

    bool check_cache(b_obj_arg a, b_obj_arg b) {
        if (lean_is_exclusive(a) || lean_is_exclusive(b))
            return false;
        if (!m_cache) m_cache.emplace();
        return !m_cache->insert(a, reinterpret_cast<uintptr_t>(b));
    }
    LEAN_ALWAYS_INLINE bool apply(b_obj_arg a, b_obj_arg b) {
        // The cached data of structurally equal terms is the same. It includes the hash code.
        return a == b || (get_data_core(a) == get_data_core(b) && apply_core(a, b));
    }
    __attribute__((noinline))
    bool apply_core(b_obj_arg a_, b_obj_arg b_) {
        expr const & a = TO_REF(expr, a_);
        expr const & b = TO_REF(expr, b_);
        if (a.kind() != b.kind())  return false;
        switch (a.kind()) {
        case expr_kind::BVar: return bvar_idx(a) == bvar_idx(b);
        case expr_kind::Lit:  return lit_value(a) == lit_value(b);
        case expr_kind::MVar: return mvar_name(a) == mvar_name(b);
        case expr_kind::FVar: return fvar_name(a) == fvar_name(b);
        case expr_kind::Sort: return sort_level(a) == sort_level(b);
        default: break;
        }
        if (m_counter >= uncached_nodes && check_cache(a_, b_)) {
            return true;
        }
        /*
           We increase the number of heartbeats here because some code (e.g., `simp`) may spend a lot of time comparing
           `Expr`s (e.g., checking a cache with many collisions) without allocating any significant amount of memory.
           We use the counter to invoke `add_heartbeats` later. Reason: heartbeat is a thread local storage, and morexpensive to update.
         */
        m_counter++;
        switch (a.kind()) {
        case expr_kind::BVar:
        case expr_kind::Lit:
        case expr_kind::MVar:
        case expr_kind::FVar:
        case expr_kind::Sort:
            lean_unreachable(); // LCOV_EXCL_LINE
        case expr_kind::MData:
            return
                apply(mdata_expr(a).raw(), mdata_expr(b).raw()) &&
                mdata_data(a) == mdata_data(b);
        case expr_kind::Proj:
            return
                apply(proj_expr(a).raw(), proj_expr(b).raw()) &&
                proj_sname(a) == proj_sname(b) &&
                proj_idx(a) == proj_idx(b);
        case expr_kind::Const:
            return
                const_name(a) == const_name(b) &&
                const_levels(a) == const_levels(b);
        case expr_kind::App:
            while (true) {
                if (!apply(lean_ctor_get(a_, 1), lean_ctor_get(b_, 1))) return false;
                a_ = lean_ctor_get(a_, 0);
                b_ = lean_ctor_get(b_, 0);
                if (a_ == b_) return true;
                if (!is_app_core(a_)) return apply(a_, b_);
                if (!is_app_core(b_)) return false;
            }
        case expr_kind::Lambda: case expr_kind::Pi:
            return
                apply(binding_domain(a).raw(), binding_domain(b).raw()) &&
                apply(binding_body(a).raw(), binding_body(b).raw()) &&
                (!CompareBinderInfo || binding_name(a) == binding_name(b)) &&
                (!CompareBinderInfo || binding_info(a) == binding_info(b));
        case expr_kind::Let:
            return
                apply(let_type(a).raw(), let_type(b).raw()) &&
                apply(let_value(a).raw(), let_value(b).raw()) &&
                apply(let_body(a).raw(), let_body(b).raw()) &&
                let_nondep(a) == let_nondep(b) &&
                (!CompareBinderInfo || let_name(a) == let_name(b));
        }
        lean_unreachable(); // LCOV_EXCL_LINE
    }
public:
    expr_eq_fn() {}
    ~expr_eq_fn() {
        if (m_counter > 0) add_heartbeats(m_counter);
    }
    // Keep the pair table out of the stack frame for trivial comparisons.
    __attribute__((noinline))
    static bool compare_root(expr const & a, expr const & b) {
        return expr_eq_fn().apply_core(a.raw(), b.raw());
    }
};

bool is_equal(expr const & a, expr const & b, bool compare_binders) {
    if (is_eqp(a, b))               return true;
    if (get_data(a) != get_data(b)) return false;
    return compare_binders ? expr_eq_fn<true>::compare_root(a, b) : expr_eq_fn<false>::compare_root(a, b);
}

extern "C" LEAN_EXPORT uint8 lean_expr_eqv(b_obj_arg a_, b_obj_arg b_) {
    expr const & a = TO_REF(expr, a_);
    expr const & b = TO_REF(expr, b_);
    if (is_eqp(a, b))               return true;
    if (get_data(a) != get_data(b)) return false;
    return expr_eq_fn<false>::compare_root(a, b);
}

extern "C" LEAN_EXPORT uint8 lean_expr_equal(b_obj_arg a_, b_obj_arg b_) {
    expr const & a = TO_REF(expr, a_);
    expr const & b = TO_REF(expr, b_);
    if (is_eqp(a, b))               return true;
    if (get_data(a) != get_data(b)) return false;
    return expr_eq_fn<true>::compare_root(a, b);
}

template<bool CompareBinderInfo>
class budgeted_expr_eq_fn {
    std::optional<ptr_pair_set> m_cache;
    size_t const m_initial_budget;
    size_t m_remaining;
    bool m_exhausted = false;

    bool check_cache(expr const & a, expr const & b) {
        if (!is_shared(a) || !is_shared(b))
            return false;
        if (!m_cache) m_cache.emplace();
        return !m_cache->insert(a.raw(), reinterpret_cast<uintptr_t>(b.raw()));
    }

    bool consume(size_t n = 1) {
        if (n > m_remaining) {
            m_exhausted = true;
            return false;
        }
        m_remaining -= n;
        return true;
    }

    bool charge_payload(object * o) {
        if (is_scalar(o)) return true;
        if (is_cnstr(o)) {
            unsigned n = cnstr_num_objs(o);
            if (!consume(n)) return false;
            for (unsigned i = 0; i < n; i++)
                if (!charge_payload(cnstr_get(o, i))) return false;
        } else if (is_array(o)) {
            size_t n = array_size(o);
            if (!consume(n)) return false;
            for (size_t i = 0; i < n; i++)
                if (!charge_payload(array_cptr(o)[i])) return false;
        } else if (is_string(o)) {
            return consume(string_size(o));
        } else if (is_sarray(o)) {
            // e.g. a big number literal
            return consume(lean_sarray_size(o));
        } else {
            m_exhausted = true;
            return false;
        }
        return true;
    }

    bool string_eq(string_ref const & s1, string_ref const & s2) {
        if (s1.raw() == s2.raw()) return true;
        size_t n = s1.num_bytes();
        if (n != s2.num_bytes()) return false;
        return consume(n) && s1 == s2;
    }

    bool byte_array_eq(byte_array_ref const & a1, byte_array_ref const & a2) {
        if (a1.raw() == a2.raw()) return true;
        size_t n = a1.size();
        if (n != a2.size()) return false;
        return consume(n) && a1 == a2;
    }

    bool data_value_eq(data_value const & a, data_value const & b) {
        if (a.raw() == b.raw()) return true;
        if (a.kind() != b.kind()) return false;
        switch (a.kind()) {
        case data_value_kind::String:
            return string_eq(a.get_string(), b.get_string());
        case data_value_kind::Syntax:
            // Syntax.structEq revisits shared nodes; bound it by both unfolded trees.
            return charge_payload(a.raw()) && charge_payload(b.raw()) && a == b;
        default:
            return a == b;
        }
    }

    bool mdata_eq(kvmap const & a, kvmap const & b) {
        object * it1 = a.raw();
        object * it2 = b.raw();
        while (!is_scalar(it1) && !is_scalar(it2)) {
            if (it1 == it2) return true;
            if (!consume()) return false;
            kvmap_entry const & e1 = head<kvmap_entry>(it1);
            kvmap_entry const & e2 = head<kvmap_entry>(it2);
            if (e1.fst() != e2.fst() || !data_value_eq(e1.snd(), e2.snd())) return false;
            it1 = cnstr_get(it1, 1);
            it2 = cnstr_get(it2, 1);
        }
        return is_scalar(it1) && is_scalar(it2);
    }

    bool literal_eq(literal const & a, literal const & b) {
        if (a.kind() != b.kind()) return false;
        switch (a.kind()) {
        case literal_kind::Nat:
            return a.get_nat() == b.get_nat();
        case literal_kind::String:
            return string_eq(a.get_string(), b.get_string());
        case literal_kind::ByteArray:
            return byte_array_eq(a.get_byte_array(), b.get_byte_array());
        }
        lean_unreachable(); // LCOV_EXCL_LINE
    }

    bool apply(expr const & a, expr const & b) {
        if (is_eqp(a, b))               return true;
        if (get_data(a) != get_data(b)) return false;
        return apply_core(a, b, false);
    }

    bool apply_core(expr const & a, expr const & b, bool root) {
        if (a.kind() != b.kind())  return false;
        switch (a.kind()) {
        case expr_kind::BVar: return bvar_idx(a) == bvar_idx(b);
        case expr_kind::Lit:  return literal_eq(lit_value(a), lit_value(b));
        case expr_kind::MVar: return mvar_name(a) == mvar_name(b);
        case expr_kind::FVar: return fvar_name(a) == fvar_name(b);
        case expr_kind::Sort: return sort_level(a) == sort_level(b);
        default: break;
        }
        if (!root && check_cache(a, b)) {
            return true;
        }
        if (!consume()) return false;
        switch (a.kind()) {
        case expr_kind::BVar:
        case expr_kind::Lit:
        case expr_kind::MVar:
        case expr_kind::FVar:
        case expr_kind::Sort:
            lean_unreachable(); // LCOV_EXCL_LINE
        case expr_kind::MData:
            return
                apply(mdata_expr(a), mdata_expr(b)) &&
                mdata_eq(mdata_data(a), mdata_data(b));
        case expr_kind::Proj:
            return
                apply(proj_expr(a), proj_expr(b)) &&
                proj_sname(a) == proj_sname(b) &&
                proj_idx(a) == proj_idx(b);
        case expr_kind::Const:
            return
                const_name(a) == const_name(b) &&
                const_levels(a) == const_levels(b);
        case expr_kind::App: {
            if (!apply(app_arg(a), app_arg(b))) return false;
            expr const * curr_a = &app_fn(a);
            expr const * curr_b = &app_fn(b);
            while (true) {
                if (is_eqp(*curr_a, *curr_b)) return true;
                if (!is_app(*curr_a)) break;
                if (!is_app(*curr_b)) return false;
                if (!consume()) return false;
                if (!apply(app_arg(*curr_a), app_arg(*curr_b))) return false;
                curr_a = &app_fn(*curr_a);
                curr_b = &app_fn(*curr_b);
            }
            return apply(*curr_a, *curr_b);
        }
        case expr_kind::Lambda: case expr_kind::Pi:
            return
                apply(binding_domain(a), binding_domain(b)) &&
                apply(binding_body(a), binding_body(b)) &&
                (!CompareBinderInfo || binding_name(a) == binding_name(b)) &&
                (!CompareBinderInfo || binding_info(a) == binding_info(b));
        case expr_kind::Let:
            return
                apply(let_type(a), let_type(b)) &&
                apply(let_value(a), let_value(b)) &&
                apply(let_body(a), let_body(b)) &&
                let_nondep(a) == let_nondep(b) &&
                (!CompareBinderInfo || let_name(a) == let_name(b));
        }
        lean_unreachable(); // LCOV_EXCL_LINE
    }

public:
    explicit budgeted_expr_eq_fn(size_t budget):m_initial_budget(budget), m_remaining(budget) {}
    ~budgeted_expr_eq_fn() {
        size_t consumed = m_initial_budget - m_remaining;
        if (consumed > 0) add_heartbeats(consumed);
    }
    // Keep the pair table out of the stack frame for trivial comparisons.
    __attribute__((noinline))
    static budgeted_eq_result compare_root(expr const & a, expr const & b, size_t budget) {
        budgeted_expr_eq_fn cmp(budget);
        if (cmp.apply_core(a, b, true)) return budgeted_eq_result::True;
        return cmp.m_exhausted ? budgeted_eq_result::Exhausted : budgeted_eq_result::False;
    }
};

budgeted_eq_result is_equal_budgeted(expr const & a, expr const & b, size_t budget) {
    if (is_eqp(a, b))               return budgeted_eq_result::True;
    if (get_data(a) != get_data(b)) return budgeted_eq_result::False;
    return budgeted_expr_eq_fn<false>::compare_root(a, b, budget);
}

extern "C" LEAN_EXPORT uint8 lean_expr_eqv_budgeted(b_obj_arg a_, b_obj_arg b_, size_t budget) {
    expr const & a = TO_REF(expr, a_);
    expr const & b = TO_REF(expr, b_);
    if (is_eqp(a, b))               return static_cast<uint8>(budgeted_eq_result::True);
    if (get_data(a) != get_data(b)) return static_cast<uint8>(budgeted_eq_result::False);
    return static_cast<uint8>(budgeted_expr_eq_fn<false>::compare_root(a, b, budget));
}

extern "C" LEAN_EXPORT uint8 lean_expr_equal_budgeted(b_obj_arg a_, b_obj_arg b_, size_t budget) {
    expr const & a = TO_REF(expr, a_);
    expr const & b = TO_REF(expr, b_);
    if (is_eqp(a, b))               return static_cast<uint8>(budgeted_eq_result::True);
    if (get_data(a) != get_data(b)) return static_cast<uint8>(budgeted_eq_result::False);
    return static_cast<uint8>(budgeted_expr_eq_fn<true>::compare_root(a, b, budget));
}
}
