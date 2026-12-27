/*
Copyright (c) 2013 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#include <algorithm>
#include <utility>
#include <vector>
#include "kernel/abstract.h"
#include "kernel/replace_fn.h"

namespace lean {
expr abstract(expr const & e, size_t n, expr const * subst) {
    lean_assert(std::all_of(subst, subst+n, [](expr const & e) { return !has_loose_bvars(e) && is_fvar(e); }));
    if (n == 0 || !has_fvar(e))
        return e;
    return replace_tpl(e, [=](expr const & m, unsigned offset) -> optional<expr> {
            if (is_fvar(m)) {
                unsigned h = hash(m);
                size_t i = n;
                while (i > 0) {
                    --i;
                    if (hash(subst[i]) == h && (is_eqp(subst[i], m) || fvar_name(subst[i]) == fvar_name(m)))
                        return some_expr(mk_bvar(offset + n - i - 1));
                }
                return none_expr();
            }
            return none_expr();
        }, true, [](expr const & m, unsigned) { return !has_fvar(m); });
}

static object * lean_expr_abstract_core(object * e0, size_t n, object * subst) {
    lean_assert(n <= lean_array_size(subst));
    expr const & e = reinterpret_cast<expr const &>(e0);
    if (n == 0 || (!has_fvar(e) && !has_expr_mvar(e))) {
        lean_inc(e0);
        return e0;
    }
    if (n == 1) {
        object * first = lean_array_get_core(subst, 0);
        if (is_fvar_core(first)) {
            unsigned h = hash(TO_REF(expr, first));
            expr r = replace_tpl(e, [=](expr const & m, unsigned offset) -> optional<expr> {
                    if (is_fvar(m) && (m.raw() == first || fvar_name(m) == fvar_name_core(first)))
                        return some_expr(mk_bvar(offset));
                    return none_expr();
                }, true, [=](expr const & m, unsigned) {
                    // Reject other free variables before looking up their replacements.
                    return !has_fvar(m) || (is_fvar(m) && hash(m) != h);
                });
            return r.steal();
        }
    }
    expr r = replace_tpl(e, [=](expr const & m, unsigned offset) -> optional<expr> {
            if (is_fvar(m) || is_mvar(m)) {
                unsigned h = hash(m);
                size_t i = n;
                while (i > 0) {
                    --i;
                    object * v = lean_array_get_core(subst, i);
                    if (hash(TO_REF(expr, v)) != h || expr::kind(v) != m.kind())
                        continue;
                    if (v == m.raw() ||
                        (is_fvar(m) ? fvar_name_core(v) == fvar_name(m) : mvar_name_core(v) == mvar_name(m)))
                        return some_expr(mk_bvar(offset + n - i - 1));
                }
            }
            return none_expr();
        }, true, [](expr const & m, unsigned) { return !has_fvar(m) && !has_expr_mvar(m); });
    return r.steal();
}

extern "C" LEAN_EXPORT object * lean_expr_abstract_range(object * e, object * n, object * subst) {
    if (!lean_is_scalar(n))
        return lean_expr_abstract_core(e, lean_array_size(subst), subst);
    else
        return lean_expr_abstract_core(e, std::min(lean_unbox(n), lean_array_size(subst)), subst);
}

extern "C" LEAN_EXPORT object * lean_expr_abstract(object * e, object * subst) {
    return lean_expr_abstract_core(e, lean_array_size(subst), subst);
}
}
