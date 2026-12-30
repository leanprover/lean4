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
}
