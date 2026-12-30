/*
Copyright (c) 2013 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#include <algorithm>
#include <limits>
#include <type_traits>
#include "kernel/replace_fn.h"
#include "kernel/declaration.h"
#include "kernel/kernel_exception.h"
#include "kernel/instantiate.h"

namespace lean {
/** \brief Instantiate `n` loose bound variables starting at index `start`.

    The C++ and Lean entry points each support forward and reverse substitution.
    `F` is the type of the accessor `get(i)`. The C++ callers return a reference to an
    element of an `expr` array. The Lean callers use `TO_REF` to borrow an element of
    an `Array Expr`. The range variants pass a slice of that array to the same code.

    Under `offset` binders, variable `#(start + offset + j)` is replaced by `subst(j)`
    lifted by `offset`, for `0 <= j < n`. The template parameter `reverse` selects
    `get(n - j - 1)` instead of `get(j)`. Only the forward C++ entry point takes a
    starting index. For the other callers, the default `Start` encodes zero in the
    type so it remains a compile-time constant inside the recursive callbacks.

    `replace_atoms` runs the second lambda (`skip`) before consulting the cache. It can
    return the input unchanged or borrow the answer directly from the substitution
    array. We can borrow `subst(j)` when `offset` is zero or the argument has no
    loose bound variables, since lifting has no effect in either case.

    For example, take `fun x => f #1 #1` with `start = 0`. If the argument is `17`,
    both occurrences of `#1` can reuse the same `17` directly. If the argument is
    `#0`, we must lift it to `#1` to avoid capture by `x`. In this case `skip` returns
    `nullptr`. The first lambda performs the lift, and the traversal can cache the
    result if the two occurrences share the same node. */
template<bool reverse, typename F, typename Start = std::integral_constant<unsigned, 0>>
static expr instantiate_core(expr const & a, size_t n, F const & get, Start start = {}) {
    auto subst = [=](unsigned j) -> expr const & { return get(reverse ? n - j - 1 : j); };
    return replace_atoms(a, [=](b_obj_arg m, unsigned offset) -> obj_res {
            if (!is_bvar_core(m)) return nullptr;
            // A bound variable's range is its index plus one. The skip test ensures idx >= start + offset.
            unsigned idx = get_loose_bvar_range(TO_REF(expr, m)) - 1;
            lean_assert(idx >= start + offset);
            unsigned j = idx - (start + offset);
            if (j < n)
                return lift_loose_bvars(subst(j), offset).steal();
            return mk_bvar(idx - n).steal();
        }, [=](b_obj_arg m, unsigned offset) -> b_obj_res {
            // Each child adds at most one to a cutoff strictly below its parent's 20-bit range.
            // See the [cutoff proof](../../tests/elab/shiftLooseBVarsBounds.lean).
            unsigned first = start + offset;
            unsigned range = get_loose_bvar_range(TO_REF(expr, m));
            if (first >= range) return m;
            if (is_bvar_core(m)) {
                unsigned j = range - 1 - first;
                if (j < n) {
                    expr const & v = subst(j);
                    if (offset == 0 || !has_loose_bvars(v)) return v.raw();
                }
            }
            return nullptr;
        });
}

expr instantiate(expr const & a, size_t start, size_t n, expr const * subst) {
    if (start >= get_loose_bvar_range(a) || n == 0)
        return a;
    return instantiate_core<false>(a, n, [=](size_t i) -> expr const & { return subst[i]; },
                                   static_cast<unsigned>(start));
}

expr instantiate(expr const & e, size_t n, expr const * s) { return instantiate(e, 0, n, s); }
expr instantiate(expr const & e, size_t i, expr const & s) { return instantiate(e, i, 1, &s); }
expr instantiate(expr const & e, expr const & s) { return instantiate(e, 0, s); }

extern "C" LEAN_EXPORT object * lean_expr_instantiate1(object * a0, object * e0) {
    expr const & a = reinterpret_cast<expr const &>(a0);
    if (!has_loose_bvars(a)) {
        lean_inc(a0);
        return a0;
    }
    expr const & e = reinterpret_cast<expr const &>(e0);
    expr r = instantiate(a, 1, &e);
    return r.steal();
}

static object * lean_expr_instantiate_core(b_obj_arg a0, size_t n, object** subst) {
    expr const & a = reinterpret_cast<expr const &>(a0);
    if (!has_loose_bvars(a) || n == 0) {
        lean_inc(a0);
        return a0;
    }
    expr r = instantiate_core<false>(a, n, [=](size_t i) -> expr const & {
        return TO_REF(expr, subst[i]);
    });
    return r.steal();
}

extern "C" LEAN_EXPORT object * lean_expr_instantiate(b_obj_arg a, b_obj_arg subst) {
    return lean_expr_instantiate_core(a, lean_array_size(subst), lean_array_cptr(subst));
}

extern "C" LEAN_EXPORT object * lean_expr_instantiate_range(b_obj_arg a, b_obj_arg begin, b_obj_arg end, b_obj_arg subst) {
    if (!lean_is_scalar(begin) || !lean_is_scalar(end)) {
        lean_internal_panic("invalid range for Expr.instantiateRange");
    } else {
        usize sz = lean_array_size(subst);
        usize b  = lean_unbox(begin);
        usize e  = lean_unbox(end);
        if (b > e || e > sz) {
            lean_internal_panic("invalid range for Expr.instantiateRange");
        }
        return lean_expr_instantiate_core(a, e - b, lean_array_cptr(subst) + b);
    }
}

expr instantiate_rev(expr const & a, size_t n, expr const * subst) {
    if (!has_loose_bvars(a))
        return a;
    return instantiate_core<true>(a, n, [=](size_t i) -> expr const & { return subst[i]; });
}

static object * lean_expr_instantiate_rev_core(object * a0, size_t n, object ** subst) {
    expr const & a = reinterpret_cast<expr const &>(a0);
    if (!has_loose_bvars(a)) {
        lean_inc(a0);
        return a0;
    }
    expr r = instantiate_core<true>(a, n, [=](size_t i) -> expr const & {
        return TO_REF(expr, subst[i]);
    });
    return r.steal();
}

extern "C" LEAN_EXPORT object * lean_expr_instantiate_rev(b_obj_arg a, b_obj_arg subst) {
    return lean_expr_instantiate_rev_core(a, lean_array_size(subst), lean_array_cptr(subst));
}

extern "C" LEAN_EXPORT object * lean_expr_instantiate_rev_range(b_obj_arg a, b_obj_arg begin, b_obj_arg end, b_obj_arg subst) {
    if (!lean_is_scalar(begin) || !lean_is_scalar(end)) {
        lean_internal_panic("invalid range for Expr.instantiateRevRange");
    } else {
        usize sz = lean_array_size(subst);
        usize b  = lean_unbox(begin);
        usize e  = lean_unbox(end);
        if (b > e || e > sz) {
            lean_internal_panic("invalid range for Expr.instantiateRevRange");
        }
        return lean_expr_instantiate_rev_core(a, e - b, lean_array_cptr(subst) + b);
    }
}

static expr apply_beta_rec(expr const & e, size_t i, size_t num_rev_args, expr const * rev_args, bool preserve_data, bool zeta) {
    if (is_lambda(e)) {
        if (i + 1 < num_rev_args) {
            return apply_beta_rec(binding_body(e), i+1, num_rev_args, rev_args, preserve_data, zeta);
        } else {
            return instantiate(binding_body(e), num_rev_args, rev_args);
        }
    } else if (is_let(e)) {
        if (zeta && i < num_rev_args) {
            return apply_beta_rec(instantiate(let_body(e), let_value(e)), i, num_rev_args, rev_args, preserve_data, zeta);
        } else {
            size_t n = num_rev_args - i;
            return mk_rev_app(instantiate(e, i, rev_args + n), n, rev_args);
        }
    } else if (is_mdata(e)) {
        if (preserve_data) {
            size_t n = num_rev_args - i;
            return mk_rev_app(instantiate(e, i, rev_args + n), n, rev_args);
        } else {
            return apply_beta_rec(mdata_expr(e), i, num_rev_args, rev_args, preserve_data, zeta);
        }
    } else {
        size_t n = num_rev_args - i;
        return mk_rev_app(instantiate(e, i, rev_args + n), n, rev_args);
    }
}

expr apply_beta(expr const & f, size_t num_rev_args, expr const * rev_args, bool preserve_data, bool zeta) {
    if (num_rev_args == 0) return f;
    return apply_beta_rec(f, 0, num_rev_args, rev_args, preserve_data, zeta);
}

expr cheap_beta_reduce(expr const & e) {
    if (!is_app(e)) return e;
    expr const * fn = &e;
    size_t n = 0;
    do {
        ++n;
        fn = &app_fn(*fn);
    } while (is_app(*fn));
    if (!is_lambda(*fn)) return e;
    size_t remaining = n;
    do {
        --remaining;
        fn = &binding_body(*fn);
    } while (remaining && is_lambda(*fn));
    if (has_loose_bvars(*fn) && !is_bvar(*fn)) return e;

    /* We can borrow the head and the lambda bodies from `e` and wait until we know
       reduction succeeds before collecting any arguments. For example, in
       `(fun x y z => y) a b c d e` we have consumed three arguments and `remaining` is 2.
       Walking the application spine from the outside in gives us

           e  d  |  c   b   a
                 |  #0  #1  #2

       Save just the extra arguments `[e, d]` for `mk_rev_app`. The consumed arguments
       are now in de Bruijn order, so for `y` (#1) we follow `app_fn` once and take
       `app_arg` to get `b`. Reapplying the extra arguments gives `b d e`. A body with
       no loose bound variables needs no lookup at all. */
    expr const * app = &e;
    buffer<expr> args;
    for (size_t i = 0; i < remaining; ++i) {
        args.push_back(app_arg(*app));
        app = &app_fn(*app);
    }
    if (is_bvar(*fn)) {
        lean_assert(bvar_idx(*fn) < n - remaining);
        size_t idx = bvar_idx(*fn).get_small_value();
        for (size_t i = 0; i < idx; ++i) app = &app_fn(*app);
        fn = &app_arg(*app);
    }
    return mk_rev_app(*fn, remaining, args.data());
}

/* Replace the universe levels at the atoms of `e`. `inst(l)` returns the replacement for the level `l`.

   Constants in the same expression often share their lists of levels. We remember the results for the
   last two lists. They live as long as the input and output expressions. */
template<typename I>
class instantiate_levels_fn {
    I const &     m_inst;
    b_obj_arg     m_last_levels     = nullptr;
    b_obj_arg     m_last_result     = nullptr;
    b_obj_arg     m_previous_levels = nullptr;
    b_obj_arg     m_previous_result = nullptr;

    // Keep the level buffer out of the recursive traversal's stack frame.
    __attribute__((noinline))
    levels instantiate_levels(levels const & ls) { return map_reuse(ls, m_inst); }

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

    obj_res visit_atom(expr const & e) {
        if (is_const(e))
            return instantiate_const(e).steal();
        else if (is_sort(e))
            return update_sort(e, m_inst(sort_level(e))).steal();
        else
            return nullptr;
    }
public:
    explicit instantiate_levels_fn(I const & inst):m_inst(inst) {}
    expr operator()(expr const & e) && {
        return replace_atoms<false>(e, [&](b_obj_arg e, unsigned) { return visit_atom(TO_REF(expr, e)); },
                                    [](b_obj_arg e, unsigned) -> b_obj_res { return has_param_univ(TO_REF(expr, e)) ? nullptr : e; });
    }
};

extern "C" object * lean_level_instantiate_params(obj_arg u, b_obj_arg ps, b_obj_arg us);

/* `Level.instantiateParams` */
static level level_instantiate_params(level const & l, b_obj_arg ps, b_obj_arg us) {
    // `Level.instantiateParams` returns a level without parameters unchanged and replaces a
    // parameter by its `getParamSubst` value, so only the remaining levels need the call
    if (!has_param(l))
        return l;
    if (is_param(l)) {
        while (!lean_is_scalar(ps) && !lean_is_scalar(us)) {
            if (lean_name_eq(lean_ctor_get(ps, 0), param_id(l).raw()))
                return level(lean_ctor_get(us, 0), true);
            ps = lean_ctor_get(ps, 1);
            us = lean_ctor_get(us, 1);
        }
        return l;
    }
    return level(lean_level_instantiate_params(l.to_obj_arg(), ps, us));
}

/* instantiateLevelParamsImpl (e : @& Expr) (paramNames : @& List Name) (lvls : @& List Level) : Expr */
extern "C" LEAN_EXPORT obj_res lean_expr_instantiate_level_params(b_obj_arg e, b_obj_arg ps, b_obj_arg us) {
    expr const & a = TO_REF(expr, e);
    if (!has_param_univ(a))
        return a.to_obj_arg();
    auto inst = [=](level const & l) { return level_instantiate_params(l, ps, us); };
    return instantiate_levels_fn<decltype(inst)>(inst)(a).steal();
}

/* Return true if `ls` are the parameters `lps`. */
static bool is_identity_subst(names const & lps, levels const & ls) {
    names const * ps = &lps;
    levels const * us = &ls;
    while (!is_nil(*ps) && !is_nil(*us)) {
        level const & u = head(*us);
        if (!is_param(u) || param_id(u) != head(*ps))
            return false;
        ps = &tail(*ps);
        us = &tail(*us);
    }
    return is_nil(*ps) && is_nil(*us);
}

expr instantiate_lparams(expr const & e, names const & lps, levels const & ls) {
    // Declarations with the same parameter names often use each other at their own parameters.
    if (!has_param_univ(e) || is_identity_subst(lps, ls))
        return e;
    auto inst = [&](level const & l) { return instantiate(l, lps, ls); };
    return instantiate_levels_fn<decltype(inst)>(inst)(e);
}

expr instantiate_type_lparams(constant_info const & info, levels const & ls) {
    if (info.get_num_lparams() != length(ls))
        lean_internal_panic("#universes mismatch at instantiateTypeLevelParams");
    if (is_nil(ls) || !has_param_univ(info.get_type()))
        return info.get_type();
    return instantiate_lparams(info.get_type(), info.get_lparams(), ls);
}

expr instantiate_value_lparams(constant_info const & info, levels const & ls) {
    if (info.get_num_lparams() != length(ls))
        lean_internal_panic("#universes mismatch at instantiateValueLevelParams");
    if (!info.has_value())
        lean_internal_panic("definition/theorem expected at instantiateValueLevelParams");
    if (is_nil(ls) || !has_param_univ(info.get_value()))
        return info.get_value();
    return instantiate_lparams(info.get_value(), info.get_lparams(), ls);
}

}
