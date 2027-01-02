/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Joachim Breitner
*/
#include <memory>
#include <utility>
#include <vector>
#include <unordered_map>
#include "util/name_set.h"
#include "util/name_hash_map.h"
#include "runtime/option_ref.h"
#include "runtime/array_ref.h"
#include "kernel/instantiate.h"
#include "kernel/expr.h"
#include "kernel/replace_fn.h"
#include "library/scope_cache.h"

/*
This module provides an implementation of `instantiateMVars` with linear
complexity in the presence of nested delayed-assigned metavariables and
improved sharing. It proceeds in two passes.

Terminology (for this file):

* Direct MVar: an MVar that is not delayed-assigned.
* Pending MVar: the direct MVar stored in a `DelayedMetavarAssignment`.
* Assigned MVar: a direct MVar with an assignment, or a delayed-assigned MVar
  with an assigned pending MVar.
* MVar DAG: the directed acyclic graph of MVars reachable from the expression.
* Resolvable MVar: an MVar where all MVars reachable from it (including itself)
  are assigned.
* Updateable MVar: an assigned direct MVar, or a delayed-assigned MVar that is
  resolvable but not reachable from any other resolvable delayed-assigned MVar.

In the MVar DAG, the updateable delayed-assigned MVars form a cut with only
assigned MVars behind it and no resolvable delayed-assigned MVars before it.

Pass 1 (`instantiate_direct_fn`):
  Traverses all MVars and expressions reachable from the initial expression and
  * instantiates all updateable direct MVars, updating their assignment with
    its instantiation,
  * instantiates all level MVars,
  * determines if there are any updateable delayed-assigned MVars.

Pass 2 (`instantiate_delayed_fn`):
  Only run if there are updateable delayed-assigned MVars. Has an "outer" and
  an "inner" mode, depending on whether it has crossed the updateable-MVar cut.

  In outer mode (empty substitution), all MVars are either unassigned direct
  MVars (left alone), non-updateable delayed-assigned MVars (pending MVar
  traversed in outer mode and updated with the result), or updateable
  delayed-assigned MVars.

  When a delayed-assigned MVar is encountered, its MVar DAG is explored (via
  `is_resolvable_pending`) to determine if it is resolvable (and thus
  updateable). Results are cached across invocations.

  If it is updateable, the substitution is initialized from its arguments and
  traversal continues with the value of its pending MVar in inner mode.

  In inner mode (non-empty substitution), all encountered delayed-assigned
  MVars are, by construction, resolvable but not updateable. The substitution
  is carried along and extended as we cross such MVars. Pending MVars of these
  delayed-assigned MVars are NOT updated with the result (as the result is
  valid only for this substitution, not in general).

  Applying the substitution in one go, rather than instantiating each
  delayed-assigned MVar on its own from inside out, avoids the quadratic
  overhead of that approach when there are long chains of delayed-assigned
  MVars.

  A special-crafted caching data structure, the `scope_cache`, ensures that
  sharing is preserved even across different delayed-assigned MVars (and hence
  with different substitutions), when possible.
*/

namespace lean {
extern "C" object * lean_get_lmvar_assignment(b_obj_arg mctx, b_obj_arg mid);
extern "C" object * lean_assign_lmvar(obj_arg mctx, obj_arg mid, obj_arg val);
extern "C" object * lean_get_mvar_assignment(b_obj_arg mctx, b_obj_arg mid);
extern "C" object * lean_get_delayed_mvar_assignment(b_obj_arg mctx, b_obj_arg mid);
extern "C" object * lean_delayed_mvar_assignment_fvars(b_obj_arg d);
extern "C" object * lean_delayed_mvar_assignment_mvar_id_pending(b_obj_arg d);
extern "C" object * lean_assign_mvar(obj_arg mctx, obj_arg mid, obj_arg val);
typedef object_ref metavar_ctx;
typedef object_ref delayed_assignment;

static void assign_lmvar(metavar_ctx & mctx, name const & mid, level const & l) {
    object * r = lean_assign_lmvar(mctx.steal(), mid.to_obj_arg(), l.to_obj_arg());
    mctx.set_box(r);
}

static option_ref<level> get_lmvar_assignment(metavar_ctx & mctx, name const & mid) {
    return option_ref<level>(lean_get_lmvar_assignment(mctx.raw(), mid.raw()));
}

static void assign_mvar(metavar_ctx & mctx, name const & mid, expr const & e) {
    object * r = lean_assign_mvar(mctx.steal(), mid.to_obj_arg(), e.to_obj_arg());
    mctx.set_box(r);
}

static option_ref<expr> get_mvar_assignment(metavar_ctx & mctx, name const & mid) {
    return option_ref<expr>(lean_get_mvar_assignment(mctx.raw(), mid.raw()));
}

static option_ref<delayed_assignment> get_delayed_mvar_assignment(metavar_ctx & mctx, name const & mid) {
    return option_ref<delayed_assignment>(lean_get_delayed_mvar_assignment(mctx.raw(), mid.raw()));
}

static array_ref<expr> delayed_assignment_fvars(delayed_assignment const & d) {
    return array_ref<expr>(lean_delayed_mvar_assignment_fvars(d.raw()));
}

static name delayed_assignment_mvar_id_pending(delayed_assignment const & d) {
    return name(lean_delayed_mvar_assignment_mvar_id_pending(d.raw()));
}

/* The `visit` functions of this class and of `instantiate_direct_fn` return an owned result, or
   `nullptr` if nothing changed. See `replace_rec_fn`. */

/* Stored in `m_cache` while visiting a shared node to detect metavariable assignment cycles.
   Neither an `Expr` nor a `Level` can be `lean_box(1)` (`Level.zero` is `lean_box(0)`), and
   `lean_inc`/`lean_dec` on a scalar are no-ops. */
static inline object * in_progress() { return lean_box(1); }

/* Level metavariable instantiation. */
class instantiate_lmvars_all_fn {
    struct dec_level {
        __attribute__((noinline))
        void operator()(object * l) const noexcept { lean_dec(l); }
    };
    using pending_level = std::unique_ptr<object, dec_level>;

    metavar_ctx & m_mctx;
    replace_cache m_cache;
    std::vector<level> m_saved;
    bool m_cyclic = false;
    bool m_any_cyclic = false;

    /* Like `result_or`. `Level.zero` is a scalar. */
    static obj_res level_or(object * r, b_obj_arg l) {
        if (r) return r;
        lean_inc(l);
        return l;
    }

    obj_res visit_mvar(b_obj_arg l) {
        name const & mid = mvar_id(TO_REF(level, l));
        option_ref<level> r = get_lmvar_assignment(m_mctx, mid);
        if (!r) return nullptr;
        level a(r.get_val());
        if (!has_mvar(a)) return a.steal();
        if (m_cache.find(a.raw()) == in_progress()) {
            m_cyclic = m_any_cyclic = true;
            return nullptr;
        }
        bool saved_cyclic = m_cyclic;
        m_cyclic = false;
        pending_level a_new(visit_core(a.raw()));
        bool a_cyclic = m_cyclic;
        m_cyclic |= saved_cyclic;
        if (!a_new) return a.steal();
        if (LEAN_UNLIKELY(a_cyclic)) return a_new.release();
        object * raw = a_new.get();
        if (has_mvar(TO_REF(level, raw)))
            m_cache.insert(raw, 0, raw);
        assign_lmvar(m_mctx, mid, TO_REF(level, raw));
        m_saved.push_back(std::move(a));
        return a_new.release();
    }

    __attribute__((noinline))
    obj_res visit_core(b_obj_arg l) {
        bool shared = !is_likely_unshared_core(l);
        if (shared) {
            if (object * r = m_cache.find(l)) {
                if (r == in_progress()) {
                    m_cyclic = m_any_cyclic = true;
                    return nullptr;
                }
                if (LEAN_UNLIKELY(m_any_cyclic) && m_cache.find(l, 1))
                    m_cyclic = true;
                if (r == l) return nullptr;
                lean_inc(r);
                return r;
            }
            m_cache.insert_new(l, 0, in_progress());
        }
        bool saved_cyclic = m_cyclic;
        if (shared) m_cyclic = false;
        level const & l_ = TO_REF(level, l);
        pending_level r;
        switch (l_.kind()) {
        case level_kind::Succ:
            if (object * a = visit(succ_of(l_).raw()))
                r.reset(mk_succ(level(a)).steal());
            break;
        case level_kind::Max: case level_kind::IMax: {
            object * lhs = level_lhs(l_).raw();
            object * rhs = level_rhs(l_).raw();
            pending_level new_lhs(visit(lhs));
            pending_level new_rhs(visit(rhs));
            if (new_lhs || new_rhs) {
                level a(level_or(new_lhs.release(), lhs));
                level b(level_or(new_rhs.release(), rhs));
                r.reset((is_max(l_) ? mk_max(a, b) : mk_imax(a, b)).steal());
            }
            break;
        }
        case level_kind::Zero: case level_kind::Param:
            lean_unreachable();
        case level_kind::MVar:
            r.reset(visit_mvar(l));
            break;
        }
        if (shared) {
            m_cache.insert(l, 0, r ? r.get() : l);
            if (LEAN_UNLIKELY(m_cyclic))
                m_cache.insert(l, 1, in_progress());
            m_cyclic |= saved_cyclic;
        }
        return r.release();
    }
public:
    instantiate_lmvars_all_fn(metavar_ctx & mctx):m_mctx(mctx) {}
    bool take_cyclic() {
        bool c = m_cyclic;
        m_cyclic = false;
        return c;
    }
    obj_res visit(b_obj_arg l) { return has_mvar(TO_REF(level, l)) ? visit_core(l) : nullptr; }
    // Keeps the stack `buffer` out of `instantiate_direct_fn::visit_core`'s recursive frame.
    __attribute__((noinline))
    obj_res visit_levels(b_obj_arg ls) {
        buffer<pair<b_obj_arg, object *>> cells; // the cells of `ls` and the results for their heads
        size_t num_changed = 0; // number of cells up to the last one that changed
        struct cleanup {
            buffer<pair<b_obj_arg, object *>> & cells;
            size_t & num_changed;
            ~cleanup() {
                for (size_t i = 0; i < num_changed; i++)
                    if (cells[i].second) lean_dec(cells[i].second);
            }
        } guard{cells, num_changed};
        for (; !lean_is_scalar(ls); ls = lean_ctor_get(ls, 1)) {
            pending_level r(visit(lean_ctor_get(ls, 0)));
            cells.push_back(mk_pair(ls, r.get()));
            if (r.release()) num_changed = cells.size();
        }
        if (num_changed == 0) return nullptr;
        // Share the unchanged suffix.
        object * r = lean_ctor_get(cells[num_changed - 1].first, 1);
        lean_inc(r);
        for (size_t i = num_changed; i > 0; i--) {
            object * new_r = lean_alloc_ctor(1, 2, 0);
            lean_ctor_set(new_r, 0, level_or(cells[i-1].second, lean_ctor_get(cells[i-1].first, 0)));
            lean_ctor_set(new_r, 1, r);
            r = new_r;
        }
        num_changed = 0;
        return r;
    }
    level operator()(level const & l) { return level(level_or(visit(l.raw()), l.raw())); }
};

/* ============================================================================
   Pass 1: Instantiate updateable direct MVars with write-back.
   For delayed-assigned MVars, pre-normalize the pending MVar's value
   (resolving its direct MVar chains) but leave the delayed-assigned MVar
   application in the expression. Also instantiates level MVars.
   Unassigned MVars are left in place.
   ============================================================================ */

class instantiate_direct_fn {
    struct dec_expr {
        __attribute__((noinline))
        void operator()(object * e) const noexcept { lean_dec_ref(e); }
    };
    using pending_expr = std::unique_ptr<object, dec_expr>;

    metavar_ctx & m_mctx;
    instantiate_lmvars_all_fn m_level_fn;
    /* Set to true when a delayed-assigned MVar with an assigned pending MVar
       is encountered. Pass 2 is needed to resolve or write back such MVars. */
    bool m_has_updateable_delayed;
    bool m_cyclic = false;
    bool m_any_cyclic = false;

    replace_cache m_cache;
    std::vector<expr> m_saved;

    /* Get and normalize an updateable direct MVar's assignment. Write back the
       normalized value unless normalization encountered a cycle. Return
       `nullptr` if the MVar is not assigned, or `in_progress()` if its
       assignment is currently being normalized. */
    obj_res get_assignment(name const & mid) {
        option_ref<expr> r = get_mvar_assignment(m_mctx, mid);
        if (!r) return nullptr;
        expr a(r.get_val());
        if (!has_mvar(a)) return a.steal();
        if (m_cache.find(a.raw()) == in_progress()) {
            m_cyclic = m_any_cyclic = true;
            return in_progress();
        }
        bool saved_cyclic = m_cyclic;
        m_cyclic = false;
        pending_expr a_new(visit_core(a.raw()));
        bool a_cyclic = m_cyclic;
        m_cyclic |= saved_cyclic;
        /* If the value did not change, then it is in the cache since `m_mctx` and `a` share it. */
        if (!a_new) return a.steal();
        if (LEAN_UNLIKELY(a_cyclic)) return a_new.release();
        object * raw = a_new.get();
        /* The next visit to this MVar finds `a_new`. It is already normalized. */
        if (has_mvar(TO_REF(expr, raw)))
            m_cache.insert(raw, 0, raw);
        assign_mvar(m_mctx, mid, TO_REF(expr, raw));
        m_saved.push_back(std::move(a));
        return a_new.release();
    }

    /* Visit an application structurally (head is not an assigned MVar; an unresolved MVar head
       was already visited by `visit_app`), preserving sharing of application prefixes (e.g. for
       `f a b c`, if only `c` changes, the nodes `f a` and `f a b` are pointer-shared with
       the original). */
    obj_res visit_app_structural(b_obj_arg e) {
        object * fn = lean_ctor_get(e, 0);
        object * a = lean_ctor_get(e, 1);
        pending_expr new_a(visit(a));
        object * new_fn = !has_mvar(TO_REF(expr, fn)) ? nullptr
            : is_app_core(fn) ? visit_app_structural(fn)
            : is_mvar_core(fn) ? nullptr
            : visit_core(fn);
        if (!new_fn && !new_a) return nullptr;
        return mk_app_core(result_or(new_fn, fn), result_or(new_a.release(), a));
    }

    /* Collect the application spine into a buffer and apply beta reduction. */
    __attribute__((noinline))
    obj_res visit_app_beta(expr const & f_new, b_obj_arg e) {
        buffer<expr> args;
        while (is_app_core(e)) {
            object * a = lean_ctor_get(e, 1);
            args.push_back(expr(result_or(visit(a), a)));
            e = lean_ctor_get(e, 0);
        }
        bool preserve_data = false;
        bool zeta = true;
        return apply_beta(f_new, args.size(), args.data(), preserve_data, zeta).steal();
    }

    /* Check whether an MVar without direct assignment is delayed-assigned.
       Pre-normalize the pending MVar's value so pass 2 finds it ready.
       Only trigger pass 2 if the pending MVar is actually assigned;
       unassigned pending MVars will clearly fail the resolvability check. */
    __attribute__((noinline))
    void visit_unassigned(name const & mid) {
        option_ref<delayed_assignment> d = get_delayed_mvar_assignment(m_mctx, mid);
        if (d) {
            name mid_pending = delayed_assignment_mvar_id_pending(d.get_val());
            if (object * v = get_assignment(mid_pending)) {
                lean_dec(v);
                m_has_updateable_delayed = true;
            }
        }
    }

    obj_res visit_app(b_obj_arg e) {
        object * f = lean_ctor_get(e, 0);
        while (is_app_core(f) && has_expr_mvar(TO_REF(expr, f)))
            f = lean_ctor_get(f, 0);
        if (is_mvar_core(f)) {
            if (object * f_new = visit_core(f))
                return visit_app_beta(expr(f_new), e);
            /* Unresolved MVar head: visit structurally, preserving app prefix sharing. */
        }
        return visit_app_structural(e);
    }

    obj_res visit_mvar(b_obj_arg e) {
        name const & mid = mvar_name_core(e);
        object * r = get_assignment(mid);
        if (!r) visit_unassigned(mid);
        return r == in_progress() ? nullptr : r;
    }

    obj_res visit_children(b_obj_arg e) {
        expr const & e_ = TO_REF(expr, e);
        switch (e_.kind()) {
        case expr_kind::BVar:
        case expr_kind::Lit:  case expr_kind::FVar:
            lean_unreachable();
        case expr_kind::Sort: {
            object * l = m_level_fn.visit(sort_level(e_).raw());
            if (LEAN_UNLIKELY(m_level_fn.take_cyclic())) m_cyclic = m_any_cyclic = true;
            return l ? lean_expr_mk_sort(l) : nullptr;
        }
        case expr_kind::Const: {
            object * ls = m_level_fn.visit_levels(const_levels(e_).raw());
            if (LEAN_UNLIKELY(m_level_fn.take_cyclic())) m_cyclic = m_any_cyclic = true;
            return ls ? lean_expr_mk_const(const_name(e_).to_obj_arg(), ls) : nullptr;
        }
        case expr_kind::MVar:
            return visit_mvar(e);
        case expr_kind::MData: {
            object * r = visit(mdata_expr(e_).raw());
            return r ? lean_expr_mk_mdata(mdata_data(e_).to_obj_arg(), r) : nullptr;
        }
        case expr_kind::Proj: {
            object * r = visit(proj_expr(e_).raw());
            return r ? lean_expr_mk_proj(proj_sname(e_).to_obj_arg(), proj_idx(e_).to_obj_arg(), r) : nullptr;
        }
        case expr_kind::App:
            return visit_app(e);
        case expr_kind::Pi: {
            object * d = binding_domain(e_).raw();
            object * b = binding_body(e_).raw();
            pending_expr new_d(visit(d));
            object * new_b = visit(b);
            if (!new_d && !new_b) return nullptr;
            return lean_expr_mk_forall(binding_name(e_).to_obj_arg(), result_or(new_d.release(), d), result_or(new_b, b), static_cast<uint8>(binding_info(e_)));
        }
        case expr_kind::Lambda: {
            object * d = binding_domain(e_).raw();
            object * b = binding_body(e_).raw();
            pending_expr new_d(visit(d));
            object * new_b = visit(b);
            if (!new_d && !new_b) return nullptr;
            return lean_expr_mk_lambda(binding_name(e_).to_obj_arg(), result_or(new_d.release(), d), result_or(new_b, b), static_cast<uint8>(binding_info(e_)));
        }
        case expr_kind::Let: {
            object * t = let_type(e_).raw();
            object * v = let_value(e_).raw();
            object * b = let_body(e_).raw();
            pending_expr new_t(visit(t));
            pending_expr new_v(visit(v));
            object * new_b = visit(b);
            if (!new_t && !new_v && !new_b) return nullptr;
            return lean_expr_mk_let(let_name(e_).to_obj_arg(), result_or(new_t.release(), t), result_or(new_v.release(), v), result_or(new_b, b), let_nondep(e_));
        }
        }
        lean_unreachable();
    }

    __attribute__((noinline))
    obj_res visit_core(b_obj_arg e) {
        if (is_likely_unshared_core(e)) return visit_children(e);
        if (object * r = m_cache.find(e)) {
            if (r == in_progress()) {
                m_cyclic = m_any_cyclic = true;
                return nullptr;
            }
            if (LEAN_UNLIKELY(m_any_cyclic) && m_cache.find(e, 1))
                m_cyclic = true;
            if (r == e) return nullptr;
            lean_inc_ref(r);
            return r;
        }
        bool saved_cyclic = m_cyclic;
        m_cyclic = false;
        m_cache.insert_new(e, 0, in_progress());
        pending_expr r(visit_children(e));
        m_cache.insert(e, 0, r ? r.get() : e);
        if (LEAN_UNLIKELY(m_cyclic))
            m_cache.insert(e, 1, in_progress());
        m_cyclic |= saved_cyclic;
        return r.release();
    }

    LEAN_ALWAYS_INLINE obj_res visit(b_obj_arg e) {
        return has_mvar(TO_REF(expr, e)) ? visit_core(e) : nullptr;
    }

public:
    instantiate_direct_fn(metavar_ctx & mctx)
        : m_mctx(mctx), m_level_fn(mctx), m_has_updateable_delayed(false) {}
    bool has_updateable_delayed() const { return m_has_updateable_delayed; }

    expr operator()(expr const & e) { return expr(result_or(visit(e.raw()), e.raw())); }
};

/* ============================================================================
   Pass 2: Resolve delayed-assigned MVars with fused fvar substitution.
   Direct MVar chains have been pre-resolved by pass 1.

   Write-back behavior:

   Delayed-assigned MVars form a dependency tree: each delayed-assigned MVar's
   pending MVar value may reference other delayed-assigned MVars. Some subtrees
   of this tree are fully resolvable (all delayed-assigned MVars within are
   resolvable), while others are not.

   Pass 2 fully resolves every maximal resolvable subtree. The roots of these
   subtrees — updateable delayed-assigned MVars that are resolvable but whose
   parent in the tree is not — form the updateable-MVar cut through the
   dependency tree. Above the cut sit non-resolvable delayed-assigned MVars;
   below the cut, everything is resolved.

   Pass 2 writes back the normalized pending MVar values of delayed-assigned
   MVars above the cut (the non-resolvable ones whose children may have been
   resolved). This is exactly the right set: these MVars are visited in outer
   mode (empty fvar substitution), so their normalized values are suitable for
   storing in the mctx. MVars below the cut are visited in inner mode
   (non-empty substitution, fvars replaced by arguments), so their intermediate
   values cannot be written back.
   ============================================================================ */

/* ============================================================================
   Lifting of fvar-substitution values, with pass-lifetime caching and origin
   tracking (issue #14329).

   Pass 2 substitutes fvars by values that may contain loose bvars of
   enclosing binders; every occurrence of such an fvar at a deeper binder
   depth needs the value lifted by the depth difference. This class
   encapsulates `lift_loose_bvars` for these values such that each lift is
   materialized only once:

   * Results are cached for the lifetime of the pass, keyed by
     (node, cutoff, amount), so all occurrences at the same depth — also of
     values shared between substitution entries — share one copy.

   * Whole-value results are indexed back to their origin (`m_origin`):
     `r ↦ (v, s)` records `r = lift_loose_bvars(v, s)`. Lifting `r` again by
     `d` then redirects to the canonical lift of `v` by `s + d` instead of
     copying the copy. Without this, substitution values that embed lifted
     copies of earlier values (as chains of `MVarId.assert`-introduced
     hypotheses produce) would re-copy those embedded copies at every level,
     and the copies compound multiplicatively.

   Correctness of the origin redirect is local: `r = lift_loose_bvars(v, s)`
   has all its loose bvars ≥ s, so if the cutoff at the redirect is ≤ s — the
   guard checks this — the shift applies to all of them and the composition
   is exact. The redirect must also fire at cutoff > 0: an occurrence under a
   binder within a substituted value places its lifted copy at the
   corresponding depth inside the value, and skipping the redirect there
   would re-copy the copy at every level again. When the guard fails
   (substitution values always stem from enclosing scopes, so it should not),
   the code falls back to the structural copy, which is correct but
   unshared.
   ============================================================================ */

class lift_fn {
    struct key {
        lean_object * m_ptr;
        unsigned      m_cutoff;
        unsigned      m_amount;
        bool operator==(key const & other) const {
            return m_ptr == other.m_ptr && m_cutoff == other.m_cutoff && m_amount == other.m_amount;
        }
    };
    struct key_hasher {
        std::size_t operator()(key const & k) const {
            return hash(hash((size_t)k.m_ptr >> 3, k.m_cutoff), k.m_amount);
        }
    };
    lean::unordered_map<key, expr, key_hasher> m_cache;

    /* result node ↦ (origin, amount): records `result = lift(origin, amount)`.
       We could also record interior (cutoff > 0) results, including their
       cutoff and using them only on a matching cutoff, but we only need this
       for cutoff 0, and it is simpler this way. Keys are retained by the
       corresponding `m_cache` entries, origins by the map values. */
    lean::unordered_map<lean_object *, std::pair<expr, unsigned>> m_origin;

    /* Retain inputs of raw-pointer keys: a substitution value can be dropped
       while its cache entry lives on, and address reuse would make a later
       lookup return an unrelated expression. */
    std::vector<expr> m_saved;

    expr apply(expr const & e, unsigned cutoff, unsigned amount) {
        if (cutoff >= get_loose_bvar_range(e))
            return e;
        if (is_bvar(e)) /* range check guarantees bvar_idx(e) ≥ cutoff */
            return mk_bvar(bvar_idx(e) + nat(amount));

        /* Origin redirect; see the class comment. Registered nodes are also
           cached, so their reference count is at least 2 once they are
           embedded anywhere; this makes the lookup free for unshared nodes. */
        if (!is_likely_unshared(e)) {
            auto it = m_origin.find(e.raw());
            if (it != m_origin.end() && cutoff <= it->second.second)
                return apply(it->second.first, 0, it->second.second + amount);
        }

        key k{e.raw(), cutoff, amount};
        /* Whole-value results are looked up once per occurrence of the
           corresponding fvar regardless of the node's reference count, so
           always cache them; gate interior nodes on sharing as usual. */
        bool cache_it = cutoff == 0 || !is_likely_unshared(e);
        if (cache_it) {
            auto it = m_cache.find(k);
            if (it != m_cache.end())
                return it->second;
        }

        expr r;
        switch (e.kind()) {
        case expr_kind::Const: case expr_kind::Sort:
        case expr_kind::BVar:  case expr_kind::Lit:
        case expr_kind::MVar:  case expr_kind::FVar:
            lean_unreachable(); /* no loose bvars, or handled above */
        case expr_kind::MData:
            r = update_mdata(e, apply(mdata_expr(e), cutoff, amount));
            break;
        case expr_kind::Proj:
            r = update_proj(e, apply(proj_expr(e), cutoff, amount));
            break;
        case expr_kind::App:
            r = update_app(e, apply(app_fn(e), cutoff, amount),
                              apply(app_arg(e), cutoff, amount));
            break;
        case expr_kind::Pi: case expr_kind::Lambda:
            r = update_binding(e, apply(binding_domain(e), cutoff, amount),
                                  apply(binding_body(e), cutoff + 1, amount));
            break;
        case expr_kind::Let:
            r = update_let(e, apply(let_type(e), cutoff, amount),
                              apply(let_value(e), cutoff, amount),
                              apply(let_body(e), cutoff + 1, amount));
            break;
        }
        if (cache_it) {
            m_saved.push_back(e);
            m_cache.insert(mk_pair(k, r));
        }
        if (cutoff == 0)
            m_origin.insert(mk_pair(r.raw(), mk_pair(e, amount)));
        return r;
    }

public:
    expr operator()(expr const & e, unsigned amount) {
        if (amount == 0)
            return e;
        return apply(e, 0, amount);
    }
};

struct fvar_subst_entry {
    unsigned depth;
    unsigned scope;
    expr     value;
};

class instantiate_delayed_fn {
    metavar_ctx & m_mctx;
    name_hash_map<fvar_subst_entry> m_fvar_subst;
    unsigned m_depth;

    /* Scope-aware cache for (ptr, depth) → expr with lazy staleness detection. */
    struct key_hasher {
        std::size_t operator()(std::pair<lean_object *, unsigned> const & p) const {
            return hash((size_t)p.first >> 3, p.second);
        }
    };
    typedef std::pair<lean_object *, unsigned> cache_key;
    scope_cache<cache_key, expr, key_hasher> m_cache;

    /* Lift cache for fvar-substitution values; see `lift_fn`. */
    lift_fn m_lift;

    /* After visit() returns, this holds the maximum fvar-substitution
       scope that contributed to the result — i.e., the outermost scope at which the
       result is valid and can be cached. Updated monotonically (via max) through
       the save/reset/restore pattern in visit(). */
    unsigned m_result_scope;

    /* Write-back support: in outer mode, normalize and write back direct MVar
       assignments. Downstream code (e.g. MutualDef.mkInitialUsedFVarsMap) reads
       stored assignments and expects inner delayed-assigned MVars to be resolved. */
    name_set m_already_normalized;
    std::vector<expr> m_saved;

    /* Resolvability caches — persistent across all delayed-assigned MVar
       resolutions. A pending MVar is resolvable if its assigned value
       (normalized by pass 1) would become MVar-free after resolution: all
       remaining MVars must be delayed-assigned MVars in app position with
       enough arguments, whose own pending MVars are also resolvable. */
    lean::unordered_map<lean_object *, bool> m_resolvable_expr_cache;
    name_hash_map<unsigned> m_resolvable_pending_cache; /* 0 = in-progress, 1 = yes, 2 = no */

    bool is_resolvable_pending(name const & pending) {
        auto it = m_resolvable_pending_cache.find(pending);
        if (it != m_resolvable_pending_cache.end())
            return it->second == 1;
        /* Mark in-progress (cycle guard — shouldn't happen). */
        m_resolvable_pending_cache[pending] = 0;
        option_ref<expr> r = get_mvar_assignment(m_mctx, pending);
        if (!r) {
            m_resolvable_pending_cache[pending] = 2;
            return false;
        }
        bool ok = is_resolvable_expr(expr(r.get_val()));
        m_resolvable_pending_cache[pending] = ok ? 1 : 2;
        return ok;
    }

    bool is_resolvable_expr(expr const & e) {
        if (!has_expr_mvar(e)) return true;
        if (is_shared(e)) {
            auto it = m_resolvable_expr_cache.find(e.raw());
            if (it != m_resolvable_expr_cache.end())
                return it->second;
        }
        bool r = is_resolvable_expr_core(e);
        if (is_shared(e))
            m_resolvable_expr_cache[e.raw()] = r;
        return r;
    }

    bool is_resolvable_expr_core(expr const & e) {
        switch (e.kind()) {
        case expr_kind::MVar:
            /* Bare MVar — direct MVar assignments were resolved by pass 1. Stuck. */
            return false;
        case expr_kind::App: {
            expr const & f = get_app_fn(e);
            if (is_mvar(f)) {
                name const & mid = mvar_name(f);
                option_ref<delayed_assignment> d =
                    get_delayed_mvar_assignment(m_mctx, mid);
                if (!d || get_mvar_assignment(m_mctx, mid)) return false;
                array_ref<expr> fvars = delayed_assignment_fvars(d.get_val());
                if (fvars.size() > get_app_num_args(e))
                    return false; /* not enough args */
                name mid_pending = delayed_assignment_mvar_id_pending(d.get_val());
                if (!is_resolvable_pending(mid_pending))
                    return false;
                /* Check args too. */
                expr const * curr = &e;
                while (is_app(*curr)) {
                    if (!is_resolvable_expr(app_arg(*curr)))
                        return false;
                    curr = &app_fn(*curr);
                }
                return true;
            }
            return is_resolvable_expr(app_fn(e)) && is_resolvable_expr(app_arg(e));
        }
        case expr_kind::Lambda: case expr_kind::Pi:
            return is_resolvable_expr(binding_domain(e)) &&
                   is_resolvable_expr(binding_body(e));
        case expr_kind::Let:
            return is_resolvable_expr(let_type(e)) &&
                   is_resolvable_expr(let_value(e)) &&
                   is_resolvable_expr(let_body(e));
        case expr_kind::MData:
            return is_resolvable_expr(mdata_expr(e));
        case expr_kind::Proj:
            return is_resolvable_expr(proj_expr(e));
        default:
            return true;
        }
    }

    /* Outer mode: no fvar substitution active; inner mode: inside a
       resolvable delayed-assigned MVar with fvars mapped to arguments. */
    bool in_outer_mode() const {
        return m_fvar_subst.empty();
    }

    optional<expr> lookup_fvar(name const & fid) {
        auto it = m_fvar_subst.find(fid);
        if (it == m_fvar_subst.end())
            return optional<expr>();
        m_result_scope = std::max(m_result_scope, it->second.scope);
        unsigned d = m_depth - it->second.depth;
        if (d == 0)
            return optional<expr>(it->second.value);
        return optional<expr>(m_lift(it->second.value, d));
    }

    /* Get a direct MVar assignment. Visit it to resolve delayed-assigned
       MVars and apply the fvar substitution.
       In outer mode, normalize and write back the result to the mctx.
       Downstream code (e.g. MutualDef.mkInitialUsedFVarsMap) reads stored
       assignments and expects inner delayed-assigned MVars to be resolved.
       In inner mode, no write-back: the result contains fvar-substituted
       terms not suitable for the mctx. */
    optional<expr> get_assignment(name const & mid) {
        option_ref<expr> r = get_mvar_assignment(m_mctx, mid);
        if (!r)
            return optional<expr>();
        expr a(r.get_val());
        if (in_outer_mode()) {
            if (m_already_normalized.contains(mid))
                return optional<expr>(a);
            m_already_normalized.insert(mid);
            expr a_new = visit(a);
            if (!is_eqp(a, a_new)) {
                m_saved.push_back(a);
                assign_mvar(m_mctx, mid, a_new);
            }
            return optional<expr>(a_new);
        } else {
            return optional<expr>(visit(a));
        }
    }

    expr visit_delayed(array_ref<expr> const & fvars, name const & mid_pending,
                       expr const & e) {
        buffer<expr> args;
        expr const * curr = &e;
        while (is_app(*curr)) {
            args.push_back(visit(app_arg(*curr)));
            curr = &app_fn(*curr);
        }

        size_t fvar_count = fvars.size();
        size_t extra_count = args.size() - fvar_count;

        /* Push a new scope and extend the fvar substitution. */
        m_cache.push();
        struct saved_entry { name key; bool had_old; fvar_subst_entry old; };
        std::vector<saved_entry> saved_entries;
        saved_entries.reserve(fvar_count);
        for (size_t i = 0; i < fvar_count; i++) {
            name const & fid = fvar_name(fvars[i]);
            auto old_it = m_fvar_subst.find(fid);
            if (old_it != m_fvar_subst.end()) {
                saved_entries.push_back({fid, true, old_it->second});
            } else {
                saved_entries.push_back({fid, false, {0, 0, expr()}});
            }
            m_fvar_subst[fid] = {m_depth, m_cache.scope(), args[args.size() - 1 - i]};
        }

        /* Get the pending MVar's value directly — it must be assigned (pass 1
           pre-normalized it). No write-back: we are in inner mode. */
        option_ref<expr> pending_val = get_mvar_assignment(m_mctx, mid_pending);
        lean_assert(!!pending_val);
        expr val_new = visit(expr(pending_val.get_val()));

        /* Pop scope; stale entries are detected by generation mismatch on lookup. */
        m_cache.pop();

        /* The result no longer depends on the popped scope — all fvars from
           that scope have been substituted. Clamp result_scope to the current
           scope so that cache entries for this result (and ancestors) are not
           spuriously invalidated. Dependencies on outer scopes (from fvars of
           enclosing delayed MVars) are preserved since they are ≤ m_scope. */
        m_result_scope = std::min(m_result_scope, m_cache.scope());

        /* Restore the fvar substitution. */
        for (auto & se : saved_entries) {
            if (!se.had_old) {
                m_fvar_subst.erase(se.key);
            } else {
                m_fvar_subst[se.key] = se.old;
            }
        }

        /* Use apply_beta instead of mk_rev_app: pass 1's beta-reduction may have
           changed delayed-assigned MVar arguments (e.g., substituting a bvar with a
           concrete value), so the resolved pending MVar value may be a lambda that
           needs beta-reduction with the extra args. */
        bool preserve_data = false;
        bool zeta = true;
        return apply_beta(val_new, extra_count, args.data(), preserve_data, zeta);
    }

    /* Visit an application whose head is not an MVar, preserving sharing of
       application prefixes. */
    expr visit_nonmvar_app(expr const & e) {
        expr new_a = visit(app_arg(e));
        expr const & fn = app_fn(e);
        expr new_f = is_app(fn) ? visit_nonmvar_app(fn) : visit(fn);
        return update_app(e, std::move(new_f), std::move(new_a));
    }

    expr visit_app(expr const & e) {
        expr const & f = get_app_fn(e);
        if (!is_mvar(f)) {
            return visit_nonmvar_app(e);
        }
        name const & mid = mvar_name(f);
        /* Direct MVar assignments take precedence; any remaining direct
           assignment here was part of a cycle in pass 1. */
        option_ref<delayed_assignment> d = get_delayed_mvar_assignment(m_mctx, mid);
        if (!d || get_mvar_assignment(m_mctx, mid)) {
            return visit_nonmvar_app(e);
        }
        array_ref<expr> fvars = delayed_assignment_fvars(d.get_val());
        name mid_pending = delayed_assignment_mvar_id_pending(d.get_val());
        if (fvars.size() > get_app_num_args(e)) {
            return visit_nonmvar_app(e);
        }
        if (is_resolvable_pending(mid_pending)) {
            /* Updateable delayed-assigned MVar: cross the cut into inner mode. */
            return visit_delayed(fvars, mid_pending, e);
        } else {
            /* Non-resolvable delayed-assigned MVars only appear in outer mode:
               inside a resolvable subtree all nested delayed-assigned MVars are
               resolvable too. */
            lean_assert(in_outer_mode());
            /* Normalize the pending MVar's value for mctx write-back
               (see write-back comment above). */
            (void)get_assignment(mid_pending);
            return visit_nonmvar_app(e);
        }
    }

    expr visit_fvar(expr const & e) {
        name const & fid = fvar_name(e);
        if (auto r = lookup_fvar(fid)) {
            return *r;
        }
        return e;
    }

public:
    instantiate_delayed_fn(metavar_ctx & mctx)
        : m_mctx(mctx), m_depth(0), m_result_scope(0) {}

    expr visit(expr const & e) {
        if ((!has_fvar(e) || in_outer_mode()) && !has_expr_mvar(e))
            return e;

        bool shared = false;
        if (is_shared(e)) {
            if (auto r = m_cache.lookup(cache_key(e.raw(), m_depth), m_result_scope))
                return *r;
            shared = true;
        }

        /* Save and reset the result scope for this subtree.
           After computing, cache_insert uses m_result_scope to place the entry
           at the outermost valid scope level. Then we restore the parent's
           watermark, taking the max with our contribution. */
        unsigned saved_result_scope = m_result_scope;
        m_result_scope = 0;

        expr r;
        switch (e.kind()) {
        case expr_kind::BVar:
        case expr_kind::Lit:
            lean_unreachable();
        case expr_kind::FVar:
            r = visit_fvar(e);
            goto done; /* skip caching for fvars */
        case expr_kind::Sort:
        case expr_kind::Const:
            /* Sorts and Consts have no fvars and no expr MVars (level MVars
               were resolved by pass 1), so the early exit above catches them. */
            lean_unreachable();
        case expr_kind::MVar:
            /* Bare MVars in pass 2 are unassigned (or cyclic) direct MVars:
               non-cyclic direct MVar assignments were resolved by pass 1, and
               resolvable pending MVar values contain no bare MVars. They only
               appear in outer mode (at the top level or during write-back
               normalization). */
            lean_assert(in_outer_mode());
            r = e;
            goto done;
        case expr_kind::MData:
            r = update_mdata(e, visit(mdata_expr(e)));
            break;
        case expr_kind::Proj:
            r = update_proj(e, visit(proj_expr(e)));
            break;
        case expr_kind::App:
            r = visit_app(e);
            break;
        case expr_kind::Pi: case expr_kind::Lambda: {
            expr d = visit(binding_domain(e));
            m_depth++;
            expr b = visit(binding_body(e));
            m_depth--;
            r = update_binding(e, std::move(d), std::move(b));
            break;
        }
        case expr_kind::Let: {
            expr t = visit(let_type(e));
            expr v = visit(let_value(e));
            m_depth++;
            expr b = visit(let_body(e));
            m_depth--;
            r = update_let(e, std::move(t), std::move(v), std::move(b));
            break;
        }
        }
        if (shared) {
            r = m_cache.insert(cache_key(e.raw(), m_depth), r, m_result_scope);
        }

    done:
        m_result_scope = std::max(saved_result_scope, m_result_scope);
        return r;
    }

    expr operator()(expr const & e) { return visit(e); }
};

/* ============================================================================
   Entry points: run pass 1 then pass 2.
   ============================================================================ */

static object * run_instantiate_all(object * m, object * e) {
    metavar_ctx mctx(m);

    /* Pass 1: instantiate updateable direct MVars, pre-normalize pending MVar values. */
    instantiate_direct_fn pass1(mctx);
    expr e1 = pass1(expr(e));

    /* Pass 2: resolve delayed-assigned MVars with fused fvar substitution.
       Skip if pass 1 found no delayed-assigned MVars with assigned pending
       MVars — none need resolution or write-back. */
    expr e2;
    if (!pass1.has_updateable_delayed()) {
        e2 = e1;
    } else {
        instantiate_delayed_fn pass2(mctx);
        e2 = pass2(e1);
    }

    /* (mctx, expr) */
    object * r = alloc_cnstr(0, 2, 0);
    cnstr_set(r, 0, mctx.steal());
    cnstr_set(r, 1, e2.steal());
    return r;
}

extern "C" LEAN_EXPORT object * lean_instantiate_level_mvars(object * m, object * l) {
    metavar_ctx mctx(m);
    level l_new = instantiate_lmvars_all_fn(mctx)(level(l));
    object * r = alloc_cnstr(0, 2, 0);
    cnstr_set(r, 0, mctx.steal());
    cnstr_set(r, 1, l_new.steal());
    return r;
}

extern "C" LEAN_EXPORT object * lean_instantiate_expr_mvars(object * m, object * e) {
    return run_instantiate_all(m, e);
}
}
