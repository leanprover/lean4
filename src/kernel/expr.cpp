/*
Copyright (c) 2013-2014 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
        Soonho Kong
*/
#include <vector>
#include <sstream>
#include <string>
#include <algorithm>
#include <limits>
#include "runtime/hash.h"
#include "runtime/buffer.h"
#include "kernel/expr.h"
#include "kernel/expr_eq_fn.h"
#include "kernel/expr_sets.h"
#include "kernel/for_each_fn.h"
#include "kernel/replace_fn.h"
#include "kernel/abstract.h"
#include "kernel/instantiate.h"

namespace lean {
/* Expression literal values */
literal::literal(unsigned v):
    object_ref(mk_cnstr(static_cast<unsigned>(literal_kind::Nat), mk_nat_obj(v))) {
}

literal::literal(nat const & v):
    object_ref(mk_cnstr(static_cast<unsigned>(literal_kind::Nat), v)) {
}

literal::literal(byte_array_ref const & v):
    object_ref(mk_cnstr(static_cast<unsigned>(literal_kind::ByteArray), v)) {
}

bool operator==(literal const & a, literal const & b) {
    if (a.kind() != b.kind()) return false;
    switch (a.kind()) {
    case literal_kind::String: return a.get_string() == b.get_string();
    case literal_kind::Nat:    return a.get_nat() == b.get_nat();
    case literal_kind::ByteArray: return a.get_byte_array() == b.get_byte_array();
    }
    lean_unreachable();
}

bool operator<(literal const & a, literal const & b) {
    if (a.kind() != b.kind()) return static_cast<unsigned>(a.kind()) < static_cast<unsigned>(b.kind());
    switch (a.kind()) {
    case literal_kind::String: return a.get_string() < b.get_string();
    case literal_kind::Nat:    return a.get_nat() < b.get_nat();
    case literal_kind::ByteArray: return a.get_byte_array() < b.get_byte_array();
    }
    lean_unreachable();
}

static constexpr bool is_atomic_kind_spec(expr_kind k) {
    switch (k) {
    case expr_kind::Const: case expr_kind::Sort:
    case expr_kind::BVar:  case expr_kind::Lit:
    case expr_kind::MVar:  case expr_kind::FVar:
        return true;
    case expr_kind::App:
    case expr_kind::Lambda:
    case expr_kind::Pi:    case expr_kind::Let:
    case expr_kind::MData: case expr_kind::Proj:
        return false;
    }
    return false;
}

static_assert(
    is_atomic_kind(expr_kind::BVar)   == is_atomic_kind_spec(expr_kind::BVar)   &&
    is_atomic_kind(expr_kind::FVar)   == is_atomic_kind_spec(expr_kind::FVar)   &&
    is_atomic_kind(expr_kind::MVar)   == is_atomic_kind_spec(expr_kind::MVar)   &&
    is_atomic_kind(expr_kind::Sort)   == is_atomic_kind_spec(expr_kind::Sort)   &&
    is_atomic_kind(expr_kind::Const)  == is_atomic_kind_spec(expr_kind::Const)  &&
    is_atomic_kind(expr_kind::App)    == is_atomic_kind_spec(expr_kind::App)    &&
    is_atomic_kind(expr_kind::Lambda) == is_atomic_kind_spec(expr_kind::Lambda) &&
    is_atomic_kind(expr_kind::Pi)     == is_atomic_kind_spec(expr_kind::Pi)     &&
    is_atomic_kind(expr_kind::Let)    == is_atomic_kind_spec(expr_kind::Let)    &&
    is_atomic_kind(expr_kind::Lit)    == is_atomic_kind_spec(expr_kind::Lit)    &&
    is_atomic_kind(expr_kind::MData)  == is_atomic_kind_spec(expr_kind::MData)  &&
    is_atomic_kind(expr_kind::Proj)   == is_atomic_kind_spec(expr_kind::Proj));

bool is_atomic(expr const & e) {
    switch (e.kind()) {
    case expr_kind::Const: case expr_kind::Sort:
    case expr_kind::BVar:  case expr_kind::Lit:
    case expr_kind::MVar:  case expr_kind::FVar:
        return true;
    case expr_kind::App:
    case expr_kind::Lambda:
    case expr_kind::Pi:    case expr_kind::Let:
    case expr_kind::MData: case expr_kind::Proj:
        return false;
    }
    lean_unreachable(); // LCOV_EXCL_LINE
}

extern "C" uint8 lean_expr_binder_info(object * e);
binder_info binding_info_core(expr const & e) { return static_cast<binder_info>(lean_expr_binder_info(e.to_obj_arg())); }

extern "C" object * lean_lit_type(b_obj_arg e);
expr lit_type(literal const & lit) { return expr(lean_lit_type(lit.raw())); }

extern "C" uint64_t lean_expr_hash(obj_arg e);
unsigned hash_core(expr const & e) {
    return static_cast<unsigned>(lean_expr_hash(e.to_obj_arg()));
}

extern "C" uint8 lean_expr_has_fvar(obj_arg e);
bool has_fvar_core(expr const & e) {
    return lean_expr_has_fvar(e.to_obj_arg());
}

extern "C" uint8 lean_expr_has_expr_mvar(obj_arg e);
bool has_expr_mvar_core(expr const & e) {
    return lean_expr_has_expr_mvar(e.to_obj_arg());
}

extern "C" uint8 lean_expr_has_level_mvar(obj_arg e);
bool has_univ_mvar_core(expr const & e) { return lean_expr_has_level_mvar(e.to_obj_arg()); }

extern "C" uint8 lean_expr_has_level_param(obj_arg e);
bool has_univ_param_core(expr const & e) { return lean_expr_has_level_param(e.to_obj_arg()); }

extern "C" unsigned lean_expr_loose_bvar_range(object * e);
unsigned get_loose_bvar_range_core(expr const & e) { return lean_expr_loose_bvar_range(e.to_obj_arg()); }

static constexpr unsigned max_loose_bvar_range = (1u << 20) - 1;

extern "C" LEAN_EXPORT uint64_t lean_expr_mk_data(uint32_t hash, object * bvarRange, uint32_t approxDepth, uint8_t hasFVar, uint8_t hasExprMVar, uint8_t hasLevelMVar, uint8_t hasLevelParam) {
    if (approxDepth > 255) approxDepth = 255;
    if (!is_scalar(bvarRange)) lean_internal_panic("too many bound variables");
    size_t range = unbox(bvarRange);
    if (range > max_loose_bvar_range) lean_internal_panic("too many bound variables");
    uint32_t r = static_cast<uint32_t>(range);
    return ((uint64_t) hash) + (((uint64_t) approxDepth) << 32) + (((uint64_t) hasFVar) << 40)
    + (((uint64_t) hasExprMVar) << 41) + (((uint64_t) hasLevelMVar) << 42) + (((uint64_t) hasLevelParam) << 43)
    + (((uint64_t) r) << 44);
}

extern "C" LEAN_EXPORT uint64_t lean_expr_mk_app_data(uint64_t fData, uint64_t aData) {
    return mk_app_data(fData, aData);
}

// =======================================
// Constructors

static expr * g_dummy = nullptr;

static expr const & get_dummy() {
    if (!g_dummy) {
        g_dummy = new expr(mk_constant("__expr_for_default_constructor__"));
    mark_persistent(g_dummy->raw());
    }
    return *g_dummy;
}

expr::expr():expr(get_dummy()) {}

extern "C" object * lean_expr_mk_lit(obj_arg l);
expr mk_lit(literal const & l) { return expr(lean_expr_mk_lit(l.to_obj_arg())); }

expr mk_mdata(kvmap const & m, expr const & e) { return expr(lean_expr_mk_mdata(m.to_obj_arg(), e.to_obj_arg())); }

expr mk_proj(name const & s, nat const & idx, expr const & e) { return expr(lean_expr_mk_proj(s.to_obj_arg(), idx.to_obj_arg(), e.to_obj_arg())); }

extern "C" object * lean_expr_mk_bvar(obj_arg idx);
expr mk_bvar(nat const & idx) { return expr(lean_expr_mk_bvar(idx.to_obj_arg())); }

extern "C" object * lean_expr_mk_fvar(obj_arg n);
expr mk_fvar(name const & n) { return expr(lean_expr_mk_fvar(n.to_obj_arg())); }

expr mk_const(name const & n, levels const & ls) { return expr(lean_expr_mk_const(n.to_obj_arg(), ls.to_obj_arg())); }

expr mk_app(expr const & f, expr const & a) { return expr(mk_app_core(f.to_obj_arg(), a.to_obj_arg())); }

expr mk_sort(level const & l) { return expr(lean_expr_mk_sort(l.to_obj_arg())); }

expr mk_lambda(name const & n, expr const & t, expr const & e, binder_info bi) {
    return expr(lean_expr_mk_lambda(n.to_obj_arg(), t.to_obj_arg(), e.to_obj_arg(), static_cast<uint8>(bi)));
}

expr mk_pi(name const & n, expr const & t, expr const & e, binder_info bi) {
    return expr(lean_expr_mk_forall(n.to_obj_arg(), t.to_obj_arg(), e.to_obj_arg(), static_cast<uint8>(bi)));
}

static name * g_default_name = nullptr;
expr mk_arrow(expr const & t, expr const & e) {
    return mk_pi(*g_default_name, t, e, mk_binder_info());
}

expr mk_let(name const & n, expr const & t, expr const & v, expr const & b, bool nondep) {
    return expr(lean_expr_mk_let(n.to_obj_arg(), t.to_obj_arg(), v.to_obj_arg(), b.to_obj_arg(), nondep));
}

static expr * g_Prop  = nullptr;
expr mk_Prop() { return *g_Prop; }

// =======================================
// Auxiliary constructors and accessors

expr mk_app(expr const & f, size_t num_args, expr const * args) {
    obj_arg r = f.to_obj_arg();
    for (size_t i = 0; i < num_args; i++)
        r = mk_app_core(r, args[i].to_obj_arg());
    return expr(r);
}

expr mk_app(size_t num_args, expr const * args) {
    lean_assert(num_args >= 2);
    return mk_app(mk_app(args[0], args[1]), num_args - 2, args+2);
}

expr mk_rev_app(expr const & f, size_t num_args, expr const * args) {
    obj_arg r = f.to_obj_arg();
    while (num_args > 0)
        r = mk_app_core(r, args[--num_args].to_obj_arg());
    return expr(r);
}

expr const & get_app_args(expr const & e, buffer<expr> & args) {
    size_t sz = args.size();
    expr const * it = &e;
    while (is_app(*it)) {
        args.push_back(app_arg(*it));
        it = &(app_fn(*it));
    }
    std::reverse(args.begin() + sz, args.end());
    return *it;
}

expr const & get_app_rev_args(expr const & e, buffer<expr> & args) {
    expr const * it = &e;
    while (is_app(*it)) {
        args.push_back(app_arg(*it));
        it = &(app_fn(*it));
    }
    return *it;
}

expr const & get_app_fn(expr const & e) {
    expr const * it = &e;
    while (is_app(*it)) {
        it = &(app_fn(*it));
    }
    return *it;
}

size_t get_app_num_args(expr const & e) {
    expr const * it = &e;
    size_t n = 0;
    while (is_app(*it)) {
        it = &(app_fn(*it));
        n++;
    }
    return n;
}

bool is_arrow(expr const & t) {
    if (!is_pi(t)) return false;
    if (has_loose_bvars(t)) {
        return !has_loose_bvar(binding_body(t), 0);
    } else {
        lean_assert(has_loose_bvars(binding_body(t)) == has_loose_bvar(binding_body(t), 0));
        return !has_loose_bvars(binding_body(t));
    }
}

extern "C" uint8 lean_expr_is_have(object * e);
bool let_nondep_core(expr const & e) {
    lean_assert(is_let(e));
    return lean_expr_is_have(e.to_obj_arg());
}

extern "C" object * lean_expr_consume_type_annotations(obj_arg e);

expr consume_type_annotations(expr const & e) { return expr(lean_expr_consume_type_annotations(e.to_obj_arg())); }

// =======================================
// Loose bound variable management

static bool has_loose_bvars_in_domain(expr const & b, unsigned vidx, bool strict) {
    if (is_pi(b)) {
        if (has_loose_bvar(binding_domain(b), vidx)) {
            if (is_explicit(binding_info(b))) {
                return true;
            } else if (has_loose_bvars_in_domain(binding_body(b), 0, strict)) {
                // "Transitivity": vidx occurs in current implicit argument, so we search for current argument in the body.
                return true;
            }
        }
        // finally we search for vidx in the body
        return has_loose_bvars_in_domain(binding_body(b), vidx+1, strict);
    } else if (!strict) {
        return has_loose_bvar(b, vidx);
    } else {
        return false;
    }
}

bool has_loose_bvar(expr const & e, size_t idx) {
    if (idx >= get_loose_bvar_range(e))
        return false;
    // The loose bvar range has 20 bits. Narrowing keeps the arithmetic of this hot traversal at 32 bits.
    unsigned i = static_cast<unsigned>(idx);
    bool found = false;
    for_each(e, [&](expr const & e, unsigned offset) {
            if (found)
                return false; // already found
            unsigned n_i = i + offset;
            if (n_i < i)
                return false; // overflow, vidx cannot be this large
            if (n_i >= get_loose_bvar_range(e))
                return false; // expression e does not contain bound variables with idx >= n_i
            if (is_var(e)) {
                nat const & vidx = bvar_idx(e);
                if (vidx == n_i)
                    found = true;
            }
            return true; // continue search
        });
    return found;
}

extern "C" LEAN_EXPORT uint8 lean_expr_has_loose_bvar(b_obj_arg e, b_obj_arg i) {
    if (!lean_is_scalar(i))
        return false;
    return has_loose_bvar(TO_REF(expr, e), lean_unbox(i));
}

/* For both lowering and lifting, `s + offset` fits in 20 bits at every skip test.
   At the root we check `start < get_loose_bvar_range(e)` before narrowing (#16279).
   We descend only when the cutoff is strictly below the parent's 20-bit range (#8560).
   A child adds at most one binder, so its cutoff is at most the parent's range.
   Thus `s + offset < s` is impossible, even for arbitrarily deep expressions.
   See the [arithmetic proof](../../tests/elab/shiftLooseBVarsBounds.lean).

   Keep both traversals and their caches off the path that returns the input unchanged. */
__attribute__((noinline))
static expr lower_loose_bvars_core(expr const & e, size_t start, size_t d) {
    // Every variable we lower satisfies idx >= s + offset >= start >= d.
    lean_assert(start >= d);
    unsigned s = static_cast<unsigned>(start);
    unsigned delta = static_cast<unsigned>(d);
    auto lower = [=](b_obj_arg m, unsigned) -> obj_res {
        if (!is_bvar_core(m)) return nullptr;
        unsigned idx = get_loose_bvar_range(TO_REF(expr, m)) - 1;
        return mk_bvar(idx - delta).steal();
    };
    if (is_bvar(e)) return expr(lower(e.raw(), 0));
    return replace_atoms(e, lower, [=](b_obj_arg e, unsigned offset) -> b_obj_res {
            return s + offset >= get_loose_bvar_range(TO_REF(expr, e)) ? e : nullptr;
        });
}

expr lower_loose_bvars(expr const & e, size_t start, size_t d) {
    if (d == 0 || start >= get_loose_bvar_range(e))
        return e;
    return lower_loose_bvars_core(e, start, d);
}

expr lower_loose_bvars(expr const & e, size_t d) {
    return lower_loose_bvars(e, d, d);
}

extern "C" LEAN_EXPORT object * lean_expr_lower_loose_bvars(b_obj_arg e, b_obj_arg s, b_obj_arg d) {
    if (!lean_is_scalar(s) || !lean_is_scalar(d) || lean_unbox(s) < lean_unbox(d)) {
        lean_inc(e);
        return e;
    }
    return lower_loose_bvars(TO_REF(expr, e), lean_unbox(s), lean_unbox(d)).steal();
}

__attribute__((noinline))
static expr lift_loose_bvars_core(expr const & e, size_t start, size_t d) {
    // Check d before narrowing it. The sum of two 20-bit values fits in unsigned,
    // and mk_bvar checks that the resulting range still fits in 20 bits.
    if (d > max_loose_bvar_range) lean_internal_panic("too many bound variables");
    unsigned s = static_cast<unsigned>(start);
    unsigned delta = static_cast<unsigned>(d);
    auto lift = [=](b_obj_arg m, unsigned) -> obj_res {
        if (!is_bvar_core(m)) return nullptr;
        unsigned idx = get_loose_bvar_range(TO_REF(expr, m)) - 1;
        return mk_bvar(idx + delta).steal();
    };
    if (is_bvar(e)) return expr(lift(e.raw(), 0));
    return replace_atoms(e, lift, [=](b_obj_arg e, unsigned offset) -> b_obj_res {
            // See the cutoff bound above lower_loose_bvars_core.
            return s + offset >= get_loose_bvar_range(TO_REF(expr, e)) ? e : nullptr;
        });
}

expr lift_loose_bvars(expr const & e, size_t start, size_t d) {
    if (d == 0 || start >= get_loose_bvar_range(e))
        return e;
    return lift_loose_bvars_core(e, start, d);
}

expr lift_loose_bvars(expr const & e, size_t d) {
    return lift_loose_bvars(e, 0, d);
}

extern "C" LEAN_EXPORT object * lean_expr_lift_loose_bvars(b_obj_arg e, b_obj_arg s, b_obj_arg d) {
    if (!lean_is_scalar(s) || !lean_is_scalar(d)) {
        lean_inc(e);
        return e;
    }
    return lift_loose_bvars(TO_REF(expr, e), lean_unbox(s), lean_unbox(d)).steal();
}

// =======================================
// Implicit argument inference

expr infer_implicit(expr const & t, unsigned num_params, bool strict) {
    if (num_params == 0) {
        return t;
    } else if (is_pi(t)) {
        expr new_body = infer_implicit(binding_body(t), num_params-1, strict);
        binder_info bi = binding_info(t);
        if (is_explicit(bi) && has_loose_bvars_in_domain(new_body, 0, strict))
            bi = mk_implicit_binder_info();
        else if (is_eqp(binding_body(t), new_body))
            return t;
        return mk_binding(expr_kind::Pi, binding_name(t), expr(binding_domain(t)), std::move(new_body), bi);
    } else {
        return t;
    }
}

expr infer_implicit(expr const & t, bool strict) {
    return infer_implicit(t, std::numeric_limits<unsigned>::max(), strict);
}

// =======================================
// Initialization & Finalization

void initialize_expr() {
    get_dummy();
    g_default_name = new name("a");
    mark_persistent(g_default_name->raw());
    g_Prop         = new expr(mk_sort(mk_level_zero()));
    mark_persistent(g_Prop->raw());
    /* TODO(Leo): add support for builtin constants in the kernel.
       Something similar to what we have in the library directory. */
}

void finalize_expr() {
    delete g_Prop;
    delete g_dummy;
    delete g_default_name;
}
}
