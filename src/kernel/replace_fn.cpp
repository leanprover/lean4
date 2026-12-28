/*
Copyright (c) 2013-2014 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#include <vector>
#include <memory>
#include <utility>
#include <unordered_map>
#include "kernel/replace_fn.h"
#include "kernel/instantiate.h"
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

expr replace(expr const & e, std::function<optional<expr>(expr const &, unsigned)> const & f, bool use_cache) {
    return replace_tpl(e, f, use_cache);
}

class replace_fn {
    borrowed_replace_cache m_cache;
    lean_object * m_f;

    // See `replace_rec_fn::save_result` for why `insert_new` is safe here.
    expr save_result(expr const & e, expr r, bool shared) {
        if (shared)
            m_cache.insert_new(e.raw(), 0, r);
        return r;
    }

    expr apply(expr const & e) {
        bool shared = false;
        if (is_shared(e)) {
            if (lean_object * r = m_cache.find(e.raw()))
                return retain_expr(r);
            shared = true;
        }
        return visit(e, shared);
    }

    expr visit(expr const & e, bool shared) {
        lean_inc_ref(e.raw());
        lean_inc_ref(m_f);
        lean_object * r = lean_apply_1(m_f, e.raw());
        if (!lean_is_scalar(r)) {
            expr e_new = retain_expr(lean_ctor_get(r, 0));
            lean_dec_ref(r);
            return save_result(e, std::move(e_new), shared);
        }

        switch (e.kind()) {
        case expr_kind::Const: case expr_kind::Sort:
        case expr_kind::BVar:  case expr_kind::Lit:
        case expr_kind::MVar:  case expr_kind::FVar:
            return save_result(e, retain_expr(e.raw()), shared);
        case expr_kind::MData:
            return save_result(e, update_mdata(e, apply(mdata_expr(e))), shared);
        case expr_kind::Proj:
            return save_result(e, update_proj(e, apply(proj_expr(e))), shared);
        case expr_kind::App: {
            expr new_f = apply(app_fn(e));
            expr new_a = apply(app_arg(e));
            return save_result(e, update_app(e, std::move(new_f), std::move(new_a)), shared);
        }
        case expr_kind::Pi: case expr_kind::Lambda: {
            expr new_d = apply(binding_domain(e));
            expr new_b = apply(binding_body(e));
            return save_result(e, update_binding(e, std::move(new_d), std::move(new_b)), shared);
        }
        case expr_kind::Let: {
            expr new_t = apply(let_type(e));
            expr new_v = apply(let_value(e));
            expr new_b = apply(let_body(e));
            return save_result(e, update_let(e, std::move(new_t), std::move(new_v), std::move(new_b)), shared);
        }}
        lean_unreachable();
    }
public:
    replace_fn(lean_object * f):m_f(f) {}
    /* `&&` guards against reusing a named visitor for a second root. Once the first
       input or result is released, the cache may contain dangling pointers. */
    expr operator()(expr const & e) && { return visit(e, false); }
};

extern "C" LEAN_EXPORT obj_res lean_replace_expr(b_obj_arg f, b_obj_arg e) {
    expr r = replace_fn(f)(TO_REF(expr, e));
    return r.steal();
}

extern "C" object * lean_level_instantiate_params(obj_arg u, b_obj_arg ps, b_obj_arg us);

/* Universe substitution is independent of binder depth. Share the traversal and
   its borrowed caches, keeping the kernel level operation separate from the
   implementation of `Lean.Level.instantiateParams`. */
template<bool kernel>
class instantiate_level_params_fn {
    borrowed_replace_cache m_cache;
    b_obj_arg m_ps;
    b_obj_arg m_us;

    // See `replace_rec_fn::save_result` for why `insert_new` is safe here.
    expr save_result(expr const & e, expr r, bool shared) {
        if (shared)
            m_cache.insert_new(e.raw(), 0, r);
        return r;
    }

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
        if constexpr (kernel)
            return lean::instantiate(l, TO_REF(names, m_ps), TO_REF(levels, m_us));
        else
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
        if (!is_nil(ls) && is_nil(tail(ls))) {
            level l = instantiate(head(ls));
            if (l.raw() == head(ls).raw()) return ls;
            return levels(mk_cnstr(1, l.steal(), box(0)).steal());
        }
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

    LEAN_ALWAYS_INLINE expr apply(expr const & e) {
        // cheaper than consulting the cache
        if (!has_param_univ(e))
            return retain_expr(e.raw());

        bool shared = false;
        if (is_shared(e)) {
            if (lean_object * r = m_cache.find(e.raw()))
                return retain_expr(r);
            shared = true;
        }
        return visit(e, shared);
    }

    expr visit(expr const & e, bool shared) {
        switch (e.kind()) {
        case expr_kind::Const:
            return save_result(e, instantiate_const(e), shared);
        case expr_kind::Sort:
            return save_result(e, update_sort(e, instantiate(sort_level(e))), shared);
        case expr_kind::BVar: case expr_kind::Lit:
        case expr_kind::MVar: case expr_kind::FVar:
            return save_result(e, retain_expr(e.raw()), shared);
        case expr_kind::MData:
            return save_result(e, update_mdata(e, apply(mdata_expr(e))), shared);
        case expr_kind::Proj:
            return save_result(e, update_proj(e, apply(proj_expr(e))), shared);
        case expr_kind::App: {
            expr new_f = apply(app_fn(e));
            expr new_a = apply(app_arg(e));
            return save_result(e, update_app(e, std::move(new_f), std::move(new_a)), shared);
        }
        case expr_kind::Pi: case expr_kind::Lambda: {
            expr new_d = apply(binding_domain(e));
            expr new_b = apply(binding_body(e));
            return save_result(e, update_binding(e, std::move(new_d), std::move(new_b)), shared);
        }
        case expr_kind::Let: {
            expr new_t = apply(let_type(e));
            expr new_v = apply(let_value(e));
            expr new_b = apply(let_body(e));
            return save_result(e, update_let(e, std::move(new_t), std::move(new_v), std::move(new_b)), shared);
        }}
        lean_unreachable();
    }
public:
    instantiate_level_params_fn(b_obj_arg ps, b_obj_arg us):m_ps(ps), m_us(us) {}
    /* As in `replace_fn`, `&&` guards against reusing the borrowed cache across roots. */
    expr operator()(expr const & e) && { return visit(e, false); }
};

expr instantiate_lparams(expr const & e, names const & ps, levels const & us) {
    if (!has_param_univ(e))
        return e;
    return instantiate_level_params_fn<true>(ps.raw(), us.raw())(e);
}

/* instantiateLevelParamsImpl (e : @& Expr) (paramNames : @& List Name) (lvls : @& List Level) : Expr */
extern "C" LEAN_EXPORT obj_res lean_expr_instantiate_level_params(b_obj_arg e, b_obj_arg ps, b_obj_arg us) {
    expr const & a = TO_REF(expr, e);
    if (!has_param_univ(a))
        return a.to_obj_arg();
    expr r = instantiate_level_params_fn<false>(ps, us)(a);
    return r.steal();
}
}
