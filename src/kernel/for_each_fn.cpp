/*
Copyright (c) 2013 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#include <vector>
#include <unordered_map>
#include <utility>
#include "runtime/memory.h"
#include "runtime/interrupt.h"
#include "runtime/flet.h"
#include "kernel/for_each_fn.h"
#include "kernel/ptr_pair_set.h"

namespace lean {

enum class for_each_step { Visit, Skip, Stop };

/*
If `partial_apps = true`, then given a term `g a b`, we also apply the function `m_f` to `g a`,
and not only to `g`, `a`, and `b`.

`m_f` returns a `for_each_step`. The methods return `false` if the traversal must stop.
*/
template<bool partial_apps, typename F> class for_each_fn {
    ptr_pair_set m_cache;
    F            m_f;

    bool apply_fn(b_obj_arg e) {
        return is_app_core(e) ? apply_fn(lean_ctor_get(e, 0)) && apply(lean_ctor_get(e, 1)) : apply(e);
    }

    bool apply(b_obj_arg e) {
        switch (expr_kind_core(e)) {
        case expr_kind::Const: case expr_kind::BVar: case expr_kind::Sort:
            return m_f(e) != for_each_step::Stop;
        default:
            break;
        }

        if (!is_likely_unshared_core(e) && !m_cache.insert(e, 0))
            return true;

        switch (m_f(e)) {
        case for_each_step::Visit: break;
        case for_each_step::Skip:  return true;
        case for_each_step::Stop:  return false;
        }

        expr const & e_ = TO_REF(expr, e);
        switch (e_.kind()) {
        case expr_kind::Const: case expr_kind::BVar:
        case expr_kind::Sort:  case expr_kind::Lit:
        case expr_kind::MVar:  case expr_kind::FVar:
            return true;
        case expr_kind::MData:
            return apply(mdata_expr(e_).raw());
        case expr_kind::Proj:
            return apply(proj_expr(e_).raw());
        case expr_kind::App:
            return (partial_apps ? apply(app_fn(e_).raw()) : apply_fn(app_fn(e_).raw())) && apply(app_arg(e_).raw());
        case expr_kind::Lambda: case expr_kind::Pi:
            return apply(binding_domain(e_).raw()) && apply(binding_body(e_).raw());
        case expr_kind::Let:
            return apply(let_type(e_).raw()) && apply(let_value(e_).raw()) && apply(let_body(e_).raw());
        }
        lean_unreachable();
    }

public:
    explicit for_each_fn(F const & f):m_f(f) {}
    void operator()(expr const & e) { apply(e.raw()); }
};

class for_each_offset_fn {
    ptr_pair_set m_cache;
    std::function<bool(expr const &, unsigned)> m_f; // NOLINT

    bool visited(expr const & e, unsigned offset) {
        if (is_likely_unshared(e)) return false;
        return !m_cache.insert(e.raw(), offset);
    }

    void apply(expr const & e, unsigned offset) {
        switch (e.kind()) {
        case expr_kind::Const: case expr_kind::BVar: case expr_kind::Sort:
            m_f(e, offset);
            return;
        default:
            break;
        }

        if (visited(e, offset))
            return;

        if (!m_f(e, offset))
            return;

        switch (e.kind()) {
        case expr_kind::Const: case expr_kind::BVar:
        case expr_kind::Sort:  case expr_kind::Lit:
        case expr_kind::MVar:  case expr_kind::FVar:
            return;
        case expr_kind::MData:
            apply(mdata_expr(e), offset);
            return;
        case expr_kind::Proj:
            apply(proj_expr(e), offset);
            return;
        case expr_kind::App:
            apply(app_fn(e), offset);
            apply(app_arg(e), offset);
            return;
        case expr_kind::Lambda: case expr_kind::Pi:
            apply(binding_domain(e), offset);
            apply(binding_body(e), offset+1);
            return;
        case expr_kind::Let:
            apply(let_type(e), offset);
            apply(let_value(e), offset);
            apply(let_body(e), offset+1);
            return;
        }
    }

public:
    for_each_offset_fn(std::function<bool(expr const &, unsigned)> && f):m_f(f) {}        // NOLINT
    for_each_offset_fn(std::function<bool(expr const &, unsigned)> const & f):m_f(f) {}   // NOLINT
    void operator()(expr const & e) { apply(e, 0); }
};

void for_each(expr const & e, std::function<bool(expr const &)> && f) { // NOLINT
    auto g = [&](b_obj_arg e) { return f(TO_REF(expr, e)) ? for_each_step::Visit : for_each_step::Skip; };
    for_each_fn<true, decltype(g)>{g}(e);
}

void for_each(expr const & e, std::function<bool(expr const &, unsigned)> && f) { // NOLINT
    return for_each_offset_fn(f)(e);
}

/* Search `e` using `f`, which returns `for_each_step::Stop` at the result. Return `some` result or `none`. */
template<bool partial_apps, typename F>
static obj_res find_expr(b_obj_arg e, F const & f) {
    object * found = nullptr;
    auto g = [&](b_obj_arg e) {
        for_each_step r = f(e);
        if (r == for_each_step::Stop) found = e;
        return r;
    };
    for_each_fn<partial_apps, decltype(g)>{g}(TO_REF(expr, e));
    if (!found) return lean_box(0);
    lean_inc_ref(found);
    object * r = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(r, 0, found);
    return r;
}

extern "C" LEAN_EXPORT obj_res lean_find_expr(b_obj_arg p, b_obj_arg e) {
    return find_expr<true>(e, [=](b_obj_arg e) {
        lean_inc_ref(p);
        lean_inc_ref(e);
        return lean_unbox(lean_apply_1(p, e)) ? for_each_step::Stop : for_each_step::Visit;
    });
}

/*
Similar to `lean_find_expr`, but `p` returns
```
inductive FindStep where
  /-- Found desired subterm -/ | found
  /-- Search subterms -/ | visit
  /-- Do not search subterms -/ | done
```
*/
extern "C" LEAN_EXPORT obj_res lean_find_ext_expr(b_obj_arg p, b_obj_arg e) {
    // Recall that `findExt?` skips partial applications.
    return find_expr<false>(e, [=](b_obj_arg e) {
        lean_inc_ref(p);
        lean_inc_ref(e);
        switch (lean_unbox(lean_apply_1(p, e))) {
        case 0: return for_each_step::Stop;  // found
        case 1: return for_each_step::Visit; // visit
        case 2: return for_each_step::Skip;  // done
        default: lean_unreachable();
        }
    });
}
}
