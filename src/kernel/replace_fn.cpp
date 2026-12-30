/*
Copyright (c) 2013-2014 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#include <vector>
#include <memory>
#include <utility>
#include <exception>
#include <unordered_map>
#include "kernel/replace_fn.h"
#include "util/alloc.h"

namespace lean {

/* Why the traversals here and `replace_rec_fn` can use `borrowed_replace_cache`.
   The input root keeps the keys alive. For the values, the key property of top-down
   replacement is that we decide whether to replace a node before visiting its children.
   If we replace it, we never visit its children. Otherwise we keep every child result.

   For example, when visiting `f a`, the local `new_f` owns the result for `f` while we
   visit `a`. A cache hit in `a` takes its own reference. Then `update_app` either builds
   a new application that owns both results or reuses the original application, in which
   case both results are pointer-identical to its children. The same argument applies
   at each parent, so every cached result stays alive through the last possible lookup.

   This argument would fail if we reduced the application after visiting the children.
   For example, reducing `(fun _ => 42) a` can discard the only reference to the result
   for `a` while a later lookup is still possible. Such traversals need an owning cache. */

expr replace(expr const & e, std::function<optional<expr>(expr const &)> const & f) {
    // `replace_rec_fn` does not support exceptions. After the first one, do not visit any other subterm.
    std::exception_ptr ex;
    auto g = [&](b_obj_arg e, unsigned) -> obj_res {
        if (!ex) {
            try {
                optional<expr> r = f(TO_REF(expr, e));
                return r ? r->steal() : nullptr;
            } catch (...) {
                ex = std::current_exception();
            }
        }
        lean_inc_ref(e);
        return e;
    };
    expr r = replace_rec_fn<false, false, decltype(g), replace_skip_none>(g, replace_skip_none())(e);
    if (ex) std::rethrow_exception(ex);
    return r;
}

extern "C" LEAN_EXPORT obj_res lean_replace_expr(b_obj_arg f, b_obj_arg e) {
    auto g = [=](b_obj_arg e, unsigned) -> obj_res {
        lean_inc_ref(e);
        lean_inc_ref(f);
        lean_object * r = lean_apply_1(f, e);
        if (lean_is_scalar(r)) return nullptr;
        lean_object * e_new = lean_ctor_get(r, 0);
        lean_inc_ref(e_new);
        lean_dec_ref(r);
        return e_new;
    };
    return replace_rec_fn<false, false, decltype(g), replace_skip_none>(g, replace_skip_none())(TO_REF(expr, e)).steal();
}

extern "C" object * lean_level_instantiate_params(obj_arg u, b_obj_arg ps, b_obj_arg us);

/* Instantiates the levels at the atoms of an expression for `Expr.instantiateLevelParams`. Levels
   are instantiated by `Level.instantiateParams`. */
class instantiate_level_params_fn {
    b_obj_arg m_ps;
    b_obj_arg m_us;

    level instantiate(level const & l) {
        // `Level.instantiateParams` returns a level without parameters unchanged and replaces a
        // parameter by its `getParamSubst` value, so only the remaining levels need the call
        if (!has_param(l))
            return l;
        if (is_param(l)) {
            b_obj_arg ps = m_ps;
            b_obj_arg us = m_us;
            while (!lean_is_scalar(ps) && !lean_is_scalar(us)) {
                if (lean_name_eq(lean_ctor_get(ps, 0), param_id(l).raw()))
                    return level(lean_ctor_get(us, 0), true);
                ps = lean_ctor_get(ps, 1);
                us = lean_ctor_get(us, 1);
            }
            return l;
        }
        return level(lean_level_instantiate_params(l.to_obj_arg(), m_ps, m_us));
    }

    // Both lists live as long as the input and output expressions, respectively.
    lean_object * m_last_levels = nullptr;
    lean_object * m_last_result = nullptr;
    lean_object * m_previous_levels = nullptr;
    lean_object * m_previous_result = nullptr;

    // Keep the level buffer out of the recursive traversal's stack frame.
    __attribute__((noinline))
    levels instantiate_levels(levels const & ls) {
        return map_reuse(ls, [&](level const & l) { return instantiate(l); });
    }

    expr instantiate_const(expr const & e) {
        levels const & ls = const_levels(e);
        if (ls.raw() == m_last_levels)
            return update_const(e, levels(m_last_result, true));
        if (ls.raw() == m_previous_levels)
            return update_const(e, levels(m_previous_result, true));
        levels r = instantiate_levels(ls);
        m_previous_levels = m_last_levels;
        m_previous_result = m_last_result;
        m_last_levels = ls.raw();
        m_last_result = r.raw();
        return update_const(e, std::move(r));
    }

public:
    instantiate_level_params_fn(b_obj_arg ps, b_obj_arg us):m_ps(ps), m_us(us) {}
    /* The replacement for an expression without children, see `replace_rec_fn`. */
    obj_res operator()(b_obj_arg e_) {
        expr const & e = TO_REF(expr, e_);
        if (is_const(e))
            return instantiate_const(e).steal();
        else if (is_sort(e))
            return update_sort(e, instantiate(sort_level(e))).steal();
        else
            return nullptr;
    }
};

/* instantiateLevelParamsImpl (e : @& Expr) (paramNames : @& List Name) (lvls : @& List Level) : Expr */
extern "C" LEAN_EXPORT obj_res lean_expr_instantiate_level_params(b_obj_arg e, b_obj_arg ps, b_obj_arg us) {
    expr const & a = TO_REF(expr, e);
    if (!has_param_univ(a))
        return a.to_obj_arg();
    instantiate_level_params_fn fn(ps, us);
    return replace_atoms<false>(a, [&](b_obj_arg e, unsigned) { return fn(e); },
                         [](b_obj_arg e, unsigned) -> b_obj_res { return has_param_univ(TO_REF(expr, e)) ? nullptr : e; }).steal();
}
}
