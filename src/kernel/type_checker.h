/*
Copyright (c) 2013-14 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#pragma once
#include <unordered_set>
#include <memory>
#include <utility>
#include <vector>
#include <algorithm>
#include "runtime/flet.h"
#include "util/lbool.h"
#include "util/name_set.h"
#include "util/name_generator.h"
#include "kernel/budgeted_cache.h"
#include "kernel/environment.h"
#include "kernel/local_ctx.h"
#include "kernel/expr_maps.h"

namespace lean {
/** \brief Lean Type Checker. It can also be used to infer types, check whether a
    type \c A is convertible to a type \c B, etc. */
class type_checker {
    /** \brief Reusable free variables for binders with structurally equal instantiated domains.

        The first `m_active` entries of `m_vars` are in scope. Opening a binder takes the
        next entry, allocating it if necessary. Leaving the scope releases the entry for
        reuse. Thus `fun x : Nat => f x` and `fun (b : Bool) (y : Nat) => g (f y)` open
        with the same ID for `x` and `y`, so the two applications of `f` share a cache key.

        This is sound because simultaneously live binders have distinct IDs and each ID
        always denotes a variable of the same type, including its dependencies on outer
        locals. Renaming a binder or adding unrelated locals preserves typing and
        definitional equality. `let` and `have` declarations get fresh IDs since their
        values and the visibility of those values can affect reduction. */
    struct binder_family {
        std::vector<expr> m_vars;
        size_t m_active = 0;
    };
    class binder_scope;
public:
    class state {
        class expr_pair_set {
            lean::unordered_set<expr_pair, expr_pair_hash, expr_pair_eq> m_set;
        public:
            bool contains(expr const & t, expr const & s) const;
            void insert(expr const & t, expr const & s);
        };
        environment               m_env;
        name_generator            m_ngen;
        expr_map<binder_family>   m_binders;
        budgeted_cache            m_infer_type[2];
        expr_map<expr>            m_whnf_core;
        expr_map<expr>            m_whnf;
        /* Positive and negative caches for `is_def_eq`. Since kernel expressions contain no
           metavariables and each free variable ID has a fixed type and optional value, the result of
           `is_def_eq` is a function of its two arguments, so both results can be cached and shared
           across calls. We intentionally use plain pair sets (not an equivalence-closure/union-find
           structure): `is_def_eq` is a sound but incomplete semi-decision procedure and is therefore
           not transitive, so taking a transitive closure of successful pairs would make its result
           depend on evaluation order. */
        expr_pair_set             m_success;
        expr_pair_set             m_failure;
        /* Maps `(c, m)` to the body of `c`'s value under `m` leading lambdas, instantiated at `c`'s
           universe levels. */
        using unfold_key = pair<expr, size_t>;
        using unfold_key_ref = pair<expr const &, size_t>;
        struct unfold_key_hash {
            using is_transparent = void;
            size_t operator()(unfold_key_ref k) const {
                return static_cast<size_t>(hash(hash(k.first), k.second));
            }
        };
        struct unfold_key_eq {
            using is_transparent = void;
            bool operator()(unfold_key_ref a, unfold_key_ref b) const {
                return a.second == b.second && a.first == b.first;
            }
        };
        lean::unordered_map<unfold_key, expr, unfold_key_hash, unfold_key_eq> m_unfold;
        /* Cache for `unfold_whnf_core`. */
        expr_map<expr>            m_unfold_app;
        /* Cache for `is_unit_like`. It runs after every failing `is_def_eq` and recurses into
           structure fields, so without it the same type is analyzed over and over. */
        expr_map<bool>            m_unit_like;
        /* Cache for `const_proof_level`. */
        lean::unordered_map<name, level, name_hash_fn> m_const_proof_level;
        friend type_checker;
    public:
        state(environment const & env);
        environment & env() { return m_env; }
        environment const & env() const { return m_env; }
        name_generator & ngen() { return m_ngen; }
    };
private:
    bool                      m_st_owner;
    state *                   m_st;
    diagnostics *             m_diag;
    local_ctx                 m_lctx;
    definition_safety         m_definition_safety;
    /*
    `m_eager_reduce` is set to true whenever we are type checking an application argument that has been
    wrapped with `eagerReduce`.
    */
    bool                      m_eager_reduce = false;
    /* When `m_lparams != nullptr, the `check` method makes sure all level parameters
       are in `m_lparams`. */
    names const *             m_lparams;

    expr ensure_sort_core(expr e, expr const & s);
    expr whnf_core_cached(expr const & e, bool cheap_rec, bool cheap_proj, bool update_cache);
    expr ensure_pi_core(expr e, expr const & s);
    void check_level(level const & l);
    expr infer_fvar(expr const & e);
    expr infer_lit(expr const & e);
    constant_info get_constant_info(expr const & e);
    expr infer_constant(expr const & e, bool infer_only);
    expr infer_lambda(expr const & e, bool infer_only);
    expr infer_pi(expr const & e, bool infer_only);
    expr infer_app(expr const & e, bool infer_only);
    constant_info get_proj_ctor(expr const & e);
    buffer<expr const *> get_proj_binder_types(constant_info const & ctor, expr const & e);
    expr infer_proj_struct(constant_info const & ctor, expr const & e, bool infer_only);
    expr infer_proj(expr const & e, bool infer_only);
    expr infer_let(expr const & e, bool infer_only);
    expr infer_type_core(expr const & e, bool infer_only);
    expr infer_type(expr const & e);

    optional<level> instantiate_proj_level(level const & l, constant_info const & ctor, expr const & e);
    optional<level> quick_type_level(expr const & type, buffer<expr const *> ctx = buffer<expr const *>());
    level const_proof_level(constant_info const & info);
    optional<level> quick_proof_level(expr const & e);

    enum class reduction_status { Continue, DefUnknown, DefEqual, DefDiff };
    optional<expr> inductive_reduce_recursor(expr const & e, bool cheap_rec, bool cheap_proj);
    optional<expr> reduce_recursor(expr const & e, bool cheap_rec, bool cheap_proj);
    optional<expr> reduce_proj_core(expr c, name const & sname, size_t idx);
    optional<expr> reduce_proj(expr const & e, bool cheap_rec, bool cheap_proj);
    expr whnf_fvar(expr const & e, bool cheap_rec, bool cheap_proj);
    bool is_stuck_head(expr const & f) const;
    optional<constant_info> is_delta(expr const & e) const;
    expr instantiate_value(constant_info const & d, expr const & c, size_t m, expr const & body);
    expr unfold_app(constant_info const & d, expr const & e);
    expr unfold_whnf_core(constant_info const & d, expr const & e, bool cheap_proj);
    optional<expr> unfold_whnf_core(expr const & e, bool cheap_proj);

    bool is_def_eq_binding(expr t, expr s);
    bool is_def_eq(level const & l1, level const & l2);
    bool is_def_eq(levels const & ls1, levels const & ls2);
    lbool quick_is_def_eq(expr const & t, expr const & s);
    lbool quick_is_def_eq_core(expr const & t, expr const & s);
    lbool is_def_eq_offset(expr const & t, expr const & s);
    bool is_def_eq_args(expr t, expr s);
    optional<expr> eta_expand_iota_reduce_recursor(expr const & s);
    bool try_eta_expansion_core(expr const & t, expr const & s);
    bool try_eta_expansion(expr const & t, expr const & s) {
        return try_eta_expansion_core(t, s) || try_eta_expansion_core(s, t);
    }
    bool try_eta_struct_core(expr const & t, expr const & s);
    bool try_eta_struct(expr const & t, expr const & s) {
        return try_eta_struct_core(t, s) || try_eta_struct_core(s, t);
    }
    bool is_def_eq_app(expr const & t, expr const & s);
    lbool is_def_eq_proof_irrel(expr const & t, expr const & s);
    bool is_unit_like(expr const & t);
    bool is_unit_like_core(expr const & t);
    bool is_def_eq_unit_like(expr const & t, expr const & s);
    reduction_status lazy_delta_reduction_step(expr & t_n, expr & s_n);
    lbool lazy_delta_reduction(expr & t_n, expr & s_n);
    bool lazy_delta_proj_reduction(expr & t_n, expr & s_n, name const & sname, nat const & idx);
    bool is_def_eq_core(expr const & t, expr const & s, bool update_cache = false);
    bool is_def_eq_step(expr const & t, expr const & s);
    /** \brief Like \c check, but ignores undefined universes */
    expr check_ignore_undefined_universes(expr const & e);
    optional<expr> try_unfold_proj_app(expr const & e);

    template<typename F> optional<expr> reduce_bin_nat_op(F const & f, expr const & e, bool check_size = false);
    template<typename F> optional<expr> reduce_bin_nat_pred(F const & f, expr const & e);
    optional<expr> reduce_pow(expr const & e);
    optional<expr> reduce_shiftLeft(expr const & e);
    optional<expr> reduce_nat(expr const & e);
    optional<expr> reduce_byte_array_size(expr const & e);
    optional<expr> reduce_byte_array_get_as_nat(expr const & e);
public:
    /** \warning Reusing a local context from a kernel exception is unsafe. It may contain
        `_kernel_fresh` IDs that this checker will generate again, causing variable capture.
        This cannot affect the soundness of declaration checking, which starts with an
        empty local context. */
    type_checker(environment const & env, local_ctx const & lctx, diagnostics * diag = nullptr, definition_safety ds = definition_safety::safe);
    type_checker(environment const & env, diagnostics * diag = nullptr, definition_safety ds = definition_safety::safe):type_checker(env, local_ctx(), diag, ds) {}
    type_checker(type_checker const &) = delete;
    ~type_checker();

    environment const & env() const { return m_st->m_env; }

    /** \brief Return the type of \c t.
        It does not check whether the input expression is type correct or not.
        The contract is: IF the input expression is type correct, then the inferred
        type is correct.
        Throw an exception if a type error is found. */
    expr infer(expr const & t) { return infer_type(t); }

    /** \brief Type check the given expression, and return the type of \c t.
        Throw an exception if a type error is found.  */
    expr check(expr const & t, names const & ps);
    /** \brief Like \c check, but ignores undefined universes */
    expr check(expr const & t) { return check_ignore_undefined_universes(t); }

    /** \brief Return true iff t is definitionally equal to s. */
    bool is_def_eq(expr const & t, expr const & s);
    /** \brief Return true iff t is a proposition. */
    bool is_prop(expr const & t);
    /** \brief Return true iff t is a proof. */
    bool is_proof(expr const & t);
    /** \brief Return the weak head normal form of \c t. */
    expr whnf(expr const & t);
    /** \brief Return a Sort if \c t is convertible to Sort. Throw an exception otherwise.
        The argument \c s is used when reporting errors. */
    expr ensure_sort(expr const & t, expr const & s);
    /** \brief Return a Sort if \c t is convertible to Sort. Throw an exception otherwise. */
    expr ensure_sort(expr const & t) { return ensure_sort(t, t); }
    /** \brief Mare sure type of \c e is a sort, and return it. Throw an exception otherwise. */
    expr ensure_type(expr const & e) { return ensure_sort(infer(e), e); }

    /**
       \brief Helper function for computing the weak head normal form.
       It applies all reductions but delta-reduction (unfolding definitions).
       If `cheap_rec = true`, then it uses `whnf_core` at the major premise of recursors instead of `whnf`.
       If `cheap_proj = true`, then it uses `whnf_core` at `s` when trying to reduce projections `s.i` instead of `whnf`.
    */
    expr whnf_core(expr const & e, bool cheap_rec = false, bool cheap_proj = false);
    expr whnf_core_cheap(expr const & e) {
        return whnf_core(e, true, true);
    }
};

void initialize_type_checker();
void finalize_type_checker();
}
