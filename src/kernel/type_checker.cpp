/*
Copyright (c) 2013-14 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#include <utility>
#include <vector>
#include <limits>
#include <climits>
#include <cstdlib>
#include "runtime/interrupt.h"
#include "runtime/sstream.h"
#include "runtime/flet.h"
#include "util/lbool.h"
#include "kernel/type_checker.h"
#include "kernel/expr_maps.h"
#include "kernel/instantiate.h"
#include "kernel/kernel_exception.h"
#include "kernel/abstract.h"
#include "kernel/replace_fn.h"
#include "kernel/for_each_fn.h"
#include "kernel/quot.h"
#include "kernel/inductive.h"

namespace lean {
static name * g_kernel_fresh = nullptr;
static expr * g_dont_care    = nullptr;
static name * g_bool_true    = nullptr;
static name * g_eager_reduce = nullptr;
static name * g_string       = nullptr;
static name * g_byte_array   = nullptr;
/* Upper bound (in bytes) on the numerals the kernel computes while reducing `Nat`
   literals (see `reduce_nat`). Protects the kernel from spending unbounded memory
   and time evaluating giant numerals. Configurable via the `LEAN_NAT_MAX_SIZE`
   environment variable. */
static size_t g_nat_max_size = 0;
static const size_t LEAN_NAT_MAX_SIZE_DEFAULT = 128*1024*1024;    // 128 MB
static expr * g_nat_zero     = nullptr;
static expr * g_nat_succ     = nullptr;
static expr * g_nat_add      = nullptr;
static expr * g_nat_sub      = nullptr;
static expr * g_nat_mul      = nullptr;
static expr * g_nat_pow      = nullptr;
static expr * g_nat_gcd      = nullptr;
static expr * g_nat_mod      = nullptr;
static expr * g_nat_div      = nullptr;
static expr * g_nat_beq      = nullptr;
static expr * g_nat_ble      = nullptr;
static expr * g_nat_land     = nullptr;
static expr * g_nat_lor      = nullptr;
static expr * g_nat_xor      = nullptr;
static expr * g_nat_shiftLeft  = nullptr;
static expr * g_nat_shiftRight = nullptr;
static expr * g_byte_array_size = nullptr;
static expr * g_byte_array_get_as_nat = nullptr;

type_checker::state::state(environment const & env):
    m_env(env), m_ngen(*g_kernel_fresh) {}

/** \brief Make sure \c e "is" a sort, and return the corresponding sort.
    If \c e is not a sort, then the whnf procedure is invoked.

    \remark \c s is used to extract position (line number information) when an
    error message is produced */
expr type_checker::ensure_sort_core(expr e, expr const & s) {
    if (is_sort(e))
        return e;
    auto new_e = whnf(e);
    if (is_sort(new_e)) {
        return new_e;
    } else {
        throw type_expected_exception(env(), m_lctx, s);
    }
}

/** \brief Similar to \c ensure_sort, but makes sure \c e "is" a Pi. */
expr type_checker::ensure_pi_core(expr e, expr const & s) {
    if (is_pi(e))
        return e;
    auto new_e = whnf(e);
    if (is_pi(new_e)) {
        return new_e;
    } else {
        throw function_expected_exception(env(), m_lctx, s);
    }
}

void type_checker::check_level(level const & l) {
    if (m_lparams) {
        if (auto n2 = get_undef_param(l, *m_lparams))
            throw kernel_exception(env(), sstream() << "invalid reference to undefined universe level parameter '"
                                   << *n2 << "'");
    }
}

expr type_checker::infer_fvar(expr const & e) {
    if (optional<local_decl> decl = m_lctx.find_local_decl(e)) {
        return decl->get_type();
    } else {
        throw kernel_exception(env(), "unknown free variable");
    }
}

/** \brief Return the declaration of the constant \c e, after checking its number of universe levels. */
constant_info type_checker::get_constant_info(expr const & e) {
    constant_info info = env().get(const_name(e));
    auto const & ps = info.get_lparams();
    auto const & ls = const_levels(e);
    if (length(ps) != length(ls))
        throw kernel_exception(env(), sstream() << "incorrect number of universe levels parameters for '"
                               << const_name(e) << "', #"
                               << length(ps)  << " expected, #" << length(ls) << " provided");
    return info;
}

expr type_checker::infer_constant(expr const & e, bool infer_only) {
    constant_info info = get_constant_info(e);
    if (!infer_only) {
        if (info.is_unsafe() && m_definition_safety != definition_safety::unsafe) {
            throw kernel_exception(env(), sstream() << "invalid declaration, it uses unsafe declaration '"
                                   << const_name(e) << "'");
        }
        if (info.is_definition() && info.to_definition_val().get_safety() == definition_safety::partial && m_definition_safety == definition_safety::safe) {
            throw kernel_exception(env(), sstream() << "invalid declaration, safe declaration must not contain partial declaration '"
                                   << const_name(e) << "'");
        }
        for (level const & l : const_levels(e)) {
            check_level(l);
        }
    }
    return instantiate_type_lparams(info, const_levels(e));
}

class type_checker::binder_scope {
    type_checker & m_tc;
    flet<local_ctx> m_save;
    buffer<binder_family *> m_bound;
public:
    explicit binder_scope(type_checker & tc):m_tc(tc), m_save(tc.m_lctx, tc.m_lctx) {}

    ~binder_scope() {
        for (auto * family : m_bound)
            --family->m_active;
    }

    expr bind(expr const & e, expr const & type) {
        auto & family = m_tc.m_st->m_binders[type];
        if (family.m_active == family.m_vars.size())
            family.m_vars.push_back(mk_fvar(m_tc.m_st->m_ngen.next()));
        m_bound.push_back(&family);
        expr const & var = family.m_vars[family.m_active++];
        lean_assert(!m_tc.m_lctx.find_local_decl(var));
        m_tc.m_lctx.mk_local_decl(fvar_name(var), binding_name(e), type, binding_info(e));
        return var;
    }
};

expr type_checker::infer_lambda(expr const & _e, bool infer_only) {
    binder_scope scope(*this);
    buffer<expr> fvars;
    expr e = _e;
    while (is_lambda(e)) {
        expr d    = instantiate_rev(binding_domain(e), fvars.size(), fvars.data());
        if (!infer_only) {
            ensure_sort_core(infer_type_core(d, infer_only), d);
        }
        /* Extend the local context only after `d` has been checked, as `infer_pi` does. */
        fvars.push_back(scope.bind(e, d));
        e = binding_body(e);
    }
    expr r = infer_type_core(instantiate_rev(e, fvars.size(), fvars.data()), infer_only);
    r = cheap_beta_reduce(r);
    return m_lctx.mk_pi(fvars, r);
}

expr type_checker::infer_pi(expr const & _e, bool infer_only) {
    binder_scope scope(*this);
    buffer<expr> fvars;
    buffer<level> us;
    expr e = _e;
    while (is_pi(e)) {
        expr d  = instantiate_rev(binding_domain(e), fvars.size(), fvars.data());
        expr t1 = ensure_sort_core(infer_type_core(d, infer_only), d);
        us.push_back(sort_level(t1));
        fvars.push_back(scope.bind(e, d));
        e = binding_body(e);
    }
    e = instantiate_rev(e, fvars.size(), fvars.data());
    expr s  = ensure_sort_core(infer_type_core(e, infer_only), e);
    level r = sort_level(s);
    size_t i = fvars.size();
    while (i > 0) {
        --i;
        r = mk_imax(us[i], r);
    }
    return mk_sort(r);
}

/* Returns `true` if `e` is of the form `eagerReduce _ _` */
static bool is_eager_reduce(expr const & e) {
    return is_app(e) && is_app(app_fn(e)) && is_const(app_fn(app_fn(e)), *g_eager_reduce);
}

expr type_checker::infer_app(expr const & e, bool infer_only) {
    // Check a shared prefix separately so other uses can reuse its checked type.
    buffer<expr const *, 8> apps;
    expr const * f = &e;
    do {
        apps.push_back(f);
        f = &app_fn(*f);
    } while (is_app(*f) && (infer_only || is_likely_unshared(*f)));

    expr f_type = infer_type_core(*f, infer_only);
    // Keep the substitution pending while the codomain exposes another Pi.
    buffer<expr> args;
    while (!apps.empty()) {
        expr const & app = *apps.back();
        apps.pop_back();
        if (!is_pi(f_type)) {
            f_type = ensure_pi_core(instantiate_rev(f_type, args), infer_only ? e : app);
            args.clear();
        }
        expr const & arg = app_arg(app);
        if (!infer_only) {
            expr a_type = infer_type_core(arg, false);
            expr d_type = instantiate_rev(binding_domain(f_type), args);
            flet<bool> scope(m_eager_reduce, m_eager_reduce || is_eager_reduce(arg));
            if (!is_def_eq(a_type, d_type))
                throw app_type_mismatch_exception(env(), m_lctx, app, instantiate_rev(f_type, args), a_type);
        }
        args.push_back(arg);
        f_type = binding_body(f_type);
    }
    return instantiate_rev(f_type, args);
}

expr type_checker::infer_let(expr const & _e, bool infer_only) {
    flet<local_ctx> save_lctx(m_lctx, m_lctx);
    buffer<expr> fvars;
    expr e = _e;
    while (is_let(e)) {
        expr type = instantiate_rev(let_type(e), fvars.size(), fvars.data());
        expr val  = instantiate_rev(let_value(e), fvars.size(), fvars.data());
        if (!infer_only) {
            ensure_sort_core(infer_type_core(type, infer_only), type);
            expr val_type = infer_type_core(val, infer_only);
            if (!is_def_eq(val_type, type)) {
                throw def_type_mismatch_exception(env(), m_lctx, let_name(e), val_type, type);
            }
        }
        /* Extend the local context only after `type` and `val` have been checked, as `infer_pi` does.
           The value of a `have` is hidden from its body: it is checked like `(fun x : type => body) val`. */
        expr fvar = m_lctx.mk_local_decl(m_st->m_ngen, let_name(e), type, val, let_nondep(e));
        fvars.push_back(fvar);
        e = let_body(e);
    }
    expr r = infer_type_core(instantiate_rev(e, fvars.size(), fvars.data()), infer_only);
    r = cheap_beta_reduce(r); // use `cheap_beta_reduce` (to try) to reduce number of dependencies
    return m_lctx.mk_pi(fvars, r, true);
}

/* Store the projection index in `result`, and return `false` if it does not fit. */
static bool to_proj_idx(nat const & idx, size_t & result) {
    if (!idx.is_small())
        return false;
    result = idx.get_small_value();
    return true;
}

/** \brief Return the constructor of the structure named in the projection \c e. */
constant_info type_checker::get_proj_ctor(expr const & e) {
    optional<constant_info> I_info = env().find(proj_sname(e));
    if (!I_info || !I_info->is_inductive())
        throw invalid_proj_exception(env(), m_lctx, e);
    inductive_val I_val = I_info->to_inductive_val();
    if (!I_val.has_projections())
        throw invalid_proj_exception(env(), m_lctx, e);
    lean_assert(length(I_val.get_cnstrs()) == 1 && I_val.get_nindices() == 0);
    return env().get(head(I_val.get_cnstrs()));
}

/** \brief Return the types of the binders of \c ctor, the result of `get_proj_ctor(e)`, up to the field
    that \c e projects. So, the last one is the type of the field. The binders are not instantiated. */
buffer<expr const *> type_checker::get_proj_binder_types(constant_info const & ctor, expr const & e) {
    constructor_val ctor_val = ctor.to_constructor_val();
    size_t idx;
    if (!to_proj_idx(proj_idx(e), idx) || idx >= ctor_val.get_nfields())
        throw invalid_proj_exception(env(), m_lctx, e);
    buffer<expr const *> types;
    /* `declare_constructors` counts one syntactic Pi for each parameter and field. */
    expr const * r = &ctor.get_type();
    for (size_t i = 0; i <= ctor_val.get_nparams() + idx; i++) {
        if (!is_pi(*r))
            throw invalid_proj_exception(env(), m_lctx, e);
        types.push_back(&binding_domain(*r));
        r = &binding_body(*r);
    }
    return types;
}

/** \brief Infer the type of the structure that \c e projects from, in the form `I args`. \c ctor is the
    result of `get_proj_ctor(e)`. */
expr type_checker::infer_proj_struct(constant_info const & ctor, expr const & e, bool infer_only) {
    expr type = whnf(infer_type_core(proj_expr(e), infer_only));
    expr const & I = get_app_fn(type);
    if (!is_constant(I) || const_name(I) != proj_sname(e) ||
        get_app_num_args(type) != ctor.to_constructor_val().get_nparams() ||
        length(ctor.get_lparams()) != length(const_levels(I)))
        throw invalid_proj_exception(env(), m_lctx, e);
    return type;
}

expr type_checker::infer_proj(expr const & e, bool infer_only) {
    constant_info ctor = get_proj_ctor(e);
    expr type = infer_proj_struct(ctor, e, infer_only);
    expr const & field_type = *get_proj_binder_types(ctor, e).back();
    buffer<expr> args;
    expr const & I = get_app_args(type, args);
    /* Universe substitution must not affect the arguments we insert. */
    expr d = instantiate_lparams(field_type, ctor.get_lparams(), const_levels(I));
    if (!has_loose_bvars(d)) return d;
    size_t idx = proj_idx(e).get_small_value();
    args.ensure_capacity(args.size() + idx);
    for (size_t i = 0; i < idx; i++)
        args.push_back(mk_proj(proj_sname(e), i, proj_expr(e)));
    return instantiate_rev(d, args);
}

static size_t nat_size_in_bytes(nat const & n) { return lean_nat_size_in_bytes(n.raw()); }

/* Throw a kernel exception when a `Nat` numeral is larger than `g_nat_max_size`.
   `num_bytes` is an upper bound on its size. */
static void check_nat_size(environment const & env, size_t num_bytes) {
    if (num_bytes > g_nat_max_size)
        throw kernel_exception(env, "the kernel refused a `Nat` numeral because its "
            "size exceeds the maximum; increase the LEAN_NAT_MAX_SIZE environment "
            "variable to allow it");
}

/* The runtime `Nat.pow` / `Nat.shiftLeft` require their second argument (the
   exponent / shift amount) to fit in `unsigned int`. Return it as a `size_t`, or
   throw a clean error instead of the runtime's `lean_internal_panic`. */
static size_t get_count_arg(environment const & env, nat const & count, char const * op) {
    if (count > static_cast<unsigned long>(UINT_MAX))
        throw kernel_exception(env, sstream() << "the kernel refused to evaluate `" << op
            << "` because its second argument does not fit in a 32-bit unsigned integer");
    return count.get_small_value();
}

expr type_checker::infer_lit(expr const & e) {
    // Bound the size of numerals entering the kernel (e.g. source literals), the
    // same limit `reduce_nat` enforces on the numerals it computes.
    if (is_nat_lit(e))
        check_nat_size(env(), nat_size_in_bytes(lit_value(e).get_nat()));
    return lit_type(lit_value(e));
}

/** \brief Return type of expression \c e, if \c infer_only is false, then it also check whether \c e is type correct or not.
    \pre closed(e) */
expr type_checker::infer_type_core(expr const & e, bool infer_only) {
    check_no_loose_bvars(env(),e);

    scope_rec_depth guard;
    check_system("type checker", /* do_check_interrupted */ true);

    auto & cache = m_st->m_infer_type[infer_only];
    if (auto type = cache.find(e))
        return *type;
    if (infer_only) {
        // Checking also infers the type. Inference alone does not validate the term.
        if (auto type = m_st->m_infer_type[false].find(e))
            return *type;
    }

    expr r;
    switch (e.kind()) {
    case expr_kind::Lit:      r = infer_lit(e); break;
    case expr_kind::MData:    r = infer_type_core(mdata_expr(e), infer_only); break;
    case expr_kind::Proj:     r = infer_proj(e, infer_only); break;
    case expr_kind::FVar:     r = infer_fvar(e);  break;
    case expr_kind::MVar:     throw kernel_exception(env(), "kernel type checker does not support meta variables");
    case expr_kind::BVar:
        lean_unreachable();  // LCOV_EXCL_LINE
    case expr_kind::Sort:
        if (!infer_only) check_level(sort_level(e));
        r = mk_sort(mk_succ(sort_level(e)));
        break;
    case expr_kind::Const:    r = infer_constant(e, infer_only);       break;
    case expr_kind::Lambda:   r = infer_lambda(e, infer_only);         break;
    case expr_kind::Pi:       r = infer_pi(e, infer_only);             break;
    case expr_kind::App:      r = infer_app(e, infer_only);            break;
    case expr_kind::Let:      r = infer_let(e, infer_only);            break;
    }

    cache.insert(e, r);
    return r;
}

expr type_checker::infer_type(expr const & e) {
    return infer_type_core(e, true);
}

expr type_checker::check(expr const & e, names const & lps) {
    flet<names const *> updt(m_lparams, &lps);
    return infer_type_core(e, false);
}

expr type_checker::check_ignore_undefined_universes(expr const & e) {
    flet<names const *> updt(m_lparams, nullptr);
    return infer_type_core(e, false);
}

expr type_checker::ensure_sort(expr const & e, expr const & s) {
    return ensure_sort_core(e, s);
}

/** \brief If \c type is, as written, \c n binders followed by `Sort l`, return `l`. Metadata is ignored. */
static optional<level> get_arrow_sort(expr const & type, size_t n) {
    expr const * it = &type;
    while (true) {
        if (is_mdata(*it)) {
            it = &mdata_expr(*it);
        } else if (is_pi(*it) && n > 0) {
            it = &binding_body(*it);
            n--;
        } else {
            break;
        }
    }
    if (is_sort(*it) && n == 0)
        return some_level(sort_level(*it));
    return none_level();
}

/** \brief Instantiate the universe parameters \c ps of \c l with \c ls. If that cannot make \c l zero,
    return \c l, which is then also a correct answer for the functions below. */
static level instantiate_sort_level(level const & l, names const & ps, levels const & ls) {
    return is_not_zero(l) ? l : instantiate(l, ps, ls);
}

/** \brief Return the position in \c ctx, the types of the enclosing binders, of the type of \c bvar. */
static size_t get_bvar_pos(environment const & env, buffer<expr const *> const & ctx, expr const & bvar) {
    nat const & idx = bvar_idx(bvar);
    if (!idx.is_small() || idx.get_small_value() >= ctx.size())
        check_no_loose_bvars(env, bvar); // throws
    return ctx.size() - 1 - idx.get_small_value();
}

/** \brief Instantiate the universe parameters of the structure that \c e projects from in \c l, a level
    in the type of \c ctor. The levels are in the type of `proj_expr(e)`, which is inferred only if they
    can make \c l zero. Return none if it cannot be inferred because of loose bound variables. */
optional<level> type_checker::instantiate_proj_level(level const & l, constant_info const & ctor, expr const & e) {
    if (!has_param(l) || is_not_zero(l)) return some_level(l);
    if (has_loose_bvars(proj_expr(e))) return none_level();
    expr type = infer_proj_struct(ctor, e, true);
    return some_level(instantiate(l, ctor.get_lparams(), const_levels(get_app_fn(type))));
}

/** \brief Return a level that is zero iff the type \c type is a proposition, or none if that cannot be
    told without reducing or instantiating a type.

    The sort of `∀ x, B`, `let x := v; B` and `(fun x => B) a` is zero iff the sort of `B` is. So we
    walk \c type without instantiating it. \c ctx contains the types of its loose bound variables. */
optional<level> type_checker::quick_type_level(expr const & type, buffer<expr const *> ctx) {
    expr const * it = &type;
    size_t n = 0; // number of arguments `it` is applied to
    while (true) {
        switch (it->kind()) {
        case expr_kind::Sort: return some_level(mk_level_one());
        case expr_kind::MVar: throw kernel_exception(env(), "kernel type checker does not support meta variables");
        case expr_kind::MData: it = &mdata_expr(*it); break;
        case expr_kind::App: n++; it = &app_fn(*it); break;
        case expr_kind::Lambda:
            if (n == 0) return none_level(); // not a type
            n--;
            ctx.push_back(&binding_domain(*it));
            it = &binding_body(*it);
            break;
        case expr_kind::Pi:
            ctx.push_back(&binding_domain(*it));
            it = &binding_body(*it);
            break;
        case expr_kind::Let:
            ctx.push_back(&let_type(*it));
            it = &let_body(*it);
            break;
        case expr_kind::Lit: return none_level(); // not a type
        case expr_kind::BVar: return get_arrow_sort(*ctx[get_bvar_pos(env(), ctx, *it)], n);
        case expr_kind::FVar: return get_arrow_sort(infer_fvar(*it), n);
        case expr_kind::Const: {
            constant_info info = get_constant_info(*it);
            optional<level> l = get_arrow_sort(info.get_type(), n);
            if (!l) return none_level();
            return some_level(instantiate_sort_level(*l, info.get_lparams(), const_levels(*it)));
        }
        case expr_kind::Proj: {
            constant_info ctor = get_proj_ctor(*it);
            expr const & field_type = *get_proj_binder_types(ctor, *it).back();
            optional<level> l = get_arrow_sort(field_type, n);
            if (!l) return none_level();
            return instantiate_proj_level(*l, ctor, *it);
        }
        }
    }
}

/** \brief Return a level over the universe parameters of the constant \c info that is zero iff its
    applications are proofs. */
level type_checker::const_proof_level(constant_info const & info) {
    auto it = m_st->m_const_proof_level.find(info.get_name());
    if (it != m_st->m_const_proof_level.end()) return it->second;
    optional<level> l = quick_type_level(info.get_type());
    level r = l ? *l : sort_level(ensure_sort(infer_type(info.get_type())));
    m_st->m_const_proof_level.insert(mk_pair(info.get_name(), r));
    return r;
}

/** \brief Return a level that is zero iff \c e is a proof, or none as in `quick_type_level`.

    An application is a proof iff its head is, and `fun x => b` and `let x := v; b` are iff `b` is.
    So, \c e is not instantiated. */
optional<level> type_checker::quick_proof_level(expr const & e) {
    buffer<expr const *> ctx;
    expr const * it = &e;
    while (true) {
        switch (it->kind()) {
        case expr_kind::Sort: case expr_kind::Lit: case expr_kind::Pi: return some_level(mk_level_one());
        case expr_kind::MVar: throw kernel_exception(env(), "kernel type checker does not support meta variables");
        case expr_kind::MData: it = &mdata_expr(*it); break;
        case expr_kind::App: it = &app_fn(*it); break;
        case expr_kind::Lambda:
            ctx.push_back(&binding_domain(*it));
            it = &binding_body(*it);
            break;
        case expr_kind::Let:
            ctx.push_back(&let_type(*it));
            it = &let_body(*it);
            break;
        case expr_kind::BVar: {
            size_t i = get_bvar_pos(env(), ctx, *it);
            expr const & type = *ctx[i];
            ctx.shrink(i);
            return quick_type_level(type, ctx);
        }
        case expr_kind::FVar: return quick_type_level(infer_fvar(*it));
        case expr_kind::Const: {
            constant_info info = get_constant_info(*it);
            return some_level(instantiate_sort_level(const_proof_level(info), info.get_lparams(), const_levels(*it)));
        }
        case expr_kind::Proj: {
            constant_info ctor = get_proj_ctor(*it);
            buffer<expr const *> types = get_proj_binder_types(ctor, *it);
            expr const & field_type = *types.back();
            types.pop_back();
            optional<level> l = quick_type_level(field_type, types);
            if (!l) return none_level();
            return instantiate_proj_level(*l, ctor, *it);
        }
        }
    }
}

/** \brief Return true iff \c e is a proposition */
bool type_checker::is_prop(expr const & e) {
    optional<level> ol = quick_type_level(e);
    level l = ol ? *ol : sort_level(ensure_sort(infer_type(e)));
    // The level must be tested for zero up to normalization: `imax 1 0` denotes `Prop` without
    // being syntactically `zero`. Comparing the sort against `Prop` syntactically instead would let
    // `infer_proj` extract non-proof data out of a proof, contradicting proof irrelevance.
    return normalizes_to_zero(l);
}

/** \brief Return true iff \c e is a proof */
bool type_checker::is_proof(expr const & e) {
    if (auto l = quick_proof_level(e))
        return normalizes_to_zero(*l);
    return is_prop(infer_type(e));
}

optional<expr> type_checker::inductive_reduce_recursor(expr const & e, bool cheap_rec, bool cheap_proj) {
    return inductive_reduce_rec(env(), e,
                                [&](expr const & e) { return cheap_rec ? whnf_core(e, cheap_rec, cheap_proj) : whnf(e); },
                                [&](expr const & e) { return infer(e); },
                                [&](expr const & e1, expr const & e2) { return is_def_eq(e1, e2); },
                                [&](expr const & e) { return is_proof(e); });
}

/** \brief Apply normalizer extensions to \c e.
    If `cheap == true`, then we don't perform delta-reduction when reducing major premise. */
optional<expr> type_checker::reduce_recursor(expr const & e, bool cheap_rec, bool cheap_proj) {
    if (env().is_quot_initialized()) {
        if (optional<expr> r = quot_reduce_rec(e, [&](expr const & e) { return whnf(e); })) {
            return r;
        }
    }
    if (optional<expr> r = inductive_reduce_recursor(e, cheap_rec, cheap_proj)) {
        return r;
    }
    return none_expr();
}

expr type_checker::whnf_fvar(expr const & e, bool cheap_rec, bool cheap_proj) {
    if (optional<local_decl> decl = m_lctx.find_local_decl(e)) {
        if (optional<expr> const & v = decl->get_value()) {
            /* zeta-reduction */
            return whnf_core(*v, cheap_rec, cheap_proj);
        }
    }
    return e;
}

/* Auxiliary method for `reduce_proj` */
optional<expr> type_checker::reduce_proj_core(expr c, name const & sname, size_t idx) {
    /* `String` and `ByteArray` have eta, so recursors on their literals only need these projections.
       The second field of a string, a proof, does not reduce. */
    if (is_string_lit(c)) {
        if (sname == *g_string && idx == 0) return some_expr(string_lit_bytes(c));
        return none_expr();
    }
    if (is_byte_array_lit(c)) {
        if (sname == *g_byte_array && idx == 0) return some_expr(byte_array_lit_data(c));
        return none_expr();
    }
    buffer<expr> args;
    expr const & mk = get_app_args(c, args);
    if (!is_constant(mk))
        return none_expr();
    constant_info mk_info = env().get(const_name(mk));
    if (!mk_info.is_constructor())
        return none_expr();
    constructor_val mk_val = mk_info.to_constructor_val();
    /* `sname` selects which structure's field layout `idx` refers to, so a constructor of any other
       inductive must not be projected. Only an ill-typed projection can reach this, since
       `infer_proj` rejects a `sname` that disagrees with the projected expression's type. */
    if (mk_val.get_induct() != sname)
        return none_expr();
    size_t nparams = mk_val.get_nparams();
    if (nparams + idx < args.size())
        return some_expr(args[nparams + idx]);
    else
        return none_expr();
}

/* If `cheap == true`, then we don't perform delta-reduction when reducing major premise. */
optional<expr> type_checker::reduce_proj(expr const & e, bool cheap_rec, bool cheap_proj) {
    size_t idx;
    if (!to_proj_idx(proj_idx(e), idx))
        return none_expr();
    expr c;
    if (cheap_proj)
        c = whnf_core(proj_expr(e), cheap_rec, cheap_proj);
    else
        c = whnf(proj_expr(e));
    return reduce_proj_core(c, proj_sname(e), idx);
}

static bool is_let_fvar(local_ctx const & lctx, expr const & e) {
    lean_assert(is_fvar(e));
    if (optional<local_decl> decl = lctx.find_local_decl(e)) {
        return static_cast<bool>(decl->get_value());
    } else {
        return false;
    }
}

/** \brief Return true if `whnf_core` cannot reduce any application of \c f. */
bool type_checker::is_stuck_head(expr const & f) const {
    if (is_fvar(f))
        return !is_let_fvar(m_lctx, f);
    if (!is_constant(f))
        return false;
    optional<constant_info> info = env().find(const_name(f));
    return !info || !(info->is_recursor() || info->is_quot());
}

/** \brief Weak head normal form core procedure. It does not perform delta reduction nor normalization extensions.
    If `cheap == true`, then we don't perform delta-reduction when reducing major premise of recursors and projections.
    We also do not cache results. */
expr type_checker::whnf_core(expr const & e, bool cheap_rec, bool cheap_proj) {
    return whnf_core_cached(e, cheap_rec, cheap_proj, true);
}

/* Each reduction step below ends in a tail call whose result is also the result of `e`. Every term
   that may be reducible is looked up, but the term after a β, ι or `let` step gets no cache entry
   (`update_cache = false`): it is fresh and large, and an entry would retain it until the end of
   the declaration. The lookup is still needed. Such a term can be the first term of another chain,
   for example a projection `s.i` that `cheap_proj` leaves stuck, and without the hit a failing
   `s.i =?= t.i` is exponential in the depth of `s`. The term after a projection step is a field of
   a constructor application, so it is shared with other terms and is reached again. It gets a
   cache entry like the first term of a chain. */
expr type_checker::whnf_core_cached(expr const & e, bool cheap_rec, bool cheap_proj, bool update_cache) {
    scope_rec_depth guard;
    check_system("type checker: whnf", /* do_check_interrupted */ true);

    // handle easy cases
    switch (e.kind()) {
    case expr_kind::BVar: case expr_kind::Sort:  case expr_kind::MVar:
    case expr_kind::Pi:   case expr_kind::Const: case expr_kind::Lambda:
    case expr_kind::Lit:
        return e;
    case expr_kind::MData:
        return whnf_core_cached(mdata_expr(e), cheap_rec, cheap_proj, update_cache);
    case expr_kind::FVar:
        if (is_let_fvar(m_lctx, e))
            break;
        else
            return e;
    case expr_kind::App:
        /* These applications are never stored in the cache, so do not look them up. */
        if (is_stuck_head(get_app_fn(e)))
            return e;
        break;
    case expr_kind::Let: case expr_kind::Proj:
        break;
    }

    auto it = m_st->m_whnf_core.find(e);
    if (it != m_st->m_whnf_core.end())
        return it->second;

    // do the actual work
    expr r;
    switch (e.kind()) {
    case expr_kind::BVar:  case expr_kind::Sort:  case expr_kind::MVar:
    case expr_kind::Pi:    case expr_kind::Const: case expr_kind::Lambda:
    case expr_kind::Lit:   case expr_kind::MData:
        lean_unreachable(); // LCOV_EXCL_LINE
    case expr_kind::FVar:
        return whnf_fvar(e, cheap_rec, cheap_proj);
    case expr_kind::Proj: {
        if (auto m = reduce_proj(e, cheap_rec, cheap_proj))
            r = whnf_core_cached(*m, cheap_rec, cheap_proj, true);
        else
            r = e;
        break;
    }
    case expr_kind::App: {
        expr const & f0 = get_app_fn(e);
        expr f = whnf_core(f0, cheap_rec, cheap_proj);
        if (is_lambda(f)) {
            buffer<expr> args;
            get_app_rev_args(e, args);
            size_t m = 1;
            size_t num_args = args.size();
            while (is_lambda(binding_body(f)) && m < num_args) {
                f = binding_body(f);
                m++;
            }
            lean_assert(m <= num_args);
            r = whnf_core_cached(mk_rev_app(instantiate(binding_body(f), m, args.data() + (num_args - m)), num_args - m, args.data()),
                                 cheap_rec, cheap_proj, false);
        } else if (f == f0) {
            if (auto r = reduce_recursor(e, cheap_rec, cheap_proj)) {
                if (m_diag) {
                    auto f = get_app_fn(e);
                    if (is_constant(f))
                        m_diag->record_unfold(const_name(f));
                }
                /* iota-reduction and quotient reduction rules */
                return whnf_core_cached(*r, cheap_rec, cheap_proj, false);
            } else {
                return e;
            }
        } else {
            buffer<expr> args;
            get_app_rev_args(e, args);
            r = whnf_core_cached(mk_rev_app(f, args.size(), args.data()), cheap_rec, cheap_proj, false);
        }
        break;
    }
    case expr_kind::Let:
        r = whnf_core_cached(instantiate(let_body(e), let_value(e)), cheap_rec, cheap_proj, false);
        break;
    }

    if (update_cache && !cheap_rec && !cheap_proj) {
        m_st->m_whnf_core.insert(mk_pair(e, r));
    }
    return r;
}

/** \brief Return some definition \c d iff \c e is a target for delta-reduction, and the given definition is the one
    to be expanded. If \c is_delta succeeds, then \c unfold_whnf_core will also succeed. */
optional<constant_info> type_checker::is_delta(expr const & e) const {
    expr const & f = get_app_fn(e);
    if (is_constant(f)) {
        if (optional<constant_info> info = env().find(const_name(f)))
            if (info->has_value() && length(const_levels(f)) == info->get_num_lparams())
                return info;
    }
    return none_constant_info();
}

/* Return `body`, the body of `d`'s value under `m` leading lambdas, instantiated at the universe
   levels of the constant `c`. */
expr type_checker::instantiate_value(constant_info const & d, expr const & c, size_t m, expr const & body) {
    levels const & us = const_levels(c);
    if (is_nil(us) || !has_univ_param(body))
        return body;
    auto it = m_st->m_unfold.find(state::unfold_key_ref(c, m));
    if (it != m_st->m_unfold.end())
        return it->second;
    lean_assert(d.get_num_lparams() == length(us));
    expr result = instantiate_lparams(body, d.get_lparams(), us);
    m_st->m_unfold.emplace(state::unfold_key(c, m), result);
    return result;
}

/* Unfold the application \c e of the definition \c d whose value is a lambda, and perform the
   beta reduction steps that consume its leading lambdas. */
expr type_checker::unfold_app(constant_info const & d, expr const & e) {
    buffer<expr> args;
    expr const & fn = get_app_rev_args(e, args);
    size_t num_args = args.size();
    lean_assert(num_args > 0);
    /* Beta reduction discards the binder domains of the lambdas it consumes, so we skip these
       lambdas before instantiating universe level parameters in the remaining body. */
    expr const * body = &d.to_definition_val().get_value();
    lean_assert(is_lambda(*body));
    size_t m = 0;
    do {
        body = &binding_body(*body);
        m++;
    } while (m < num_args && is_lambda(*body));
    expr inst_body = instantiate_value(d, fn, m, *body);
    return mk_rev_app(instantiate(inst_body, m, args.data() + (num_args - m)), num_args - m, args.data());
}

/** \brief Unfold the head of \c e, an application or occurrence of the definition \c d, and apply
    `whnf_core` to the result.
    If \c e is an application of a definition whose value is a lambda, the unfolded application is
    fresh and often large. So, its `whnf_core` is cached using the application \c e as the key, and
    the unfolded application is built only when the lookup fails. As in `whnf_core`, a result
    obtained using \c cheap_proj is not cached. */
expr type_checker::unfold_whnf_core(constant_info const & d, expr const & e, bool cheap_proj) {
    if (m_diag)
        m_diag->record_unfold(d.get_name());
    expr const & val = d.to_definition_val().get_value();
    if (!is_app(e)) {
        lean_assert(is_constant(e));
        return whnf_core(instantiate_value(d, e, 0, val), false, cheap_proj);
    }
    if (!is_lambda(val)) {
        buffer<expr> args;
        expr const & fn = get_app_rev_args(e, args);
        return whnf_core(mk_rev_app(instantiate_value(d, fn, 0, val), args), false, cheap_proj);
    }
    auto it = m_st->m_unfold_app.find(e);
    if (it != m_st->m_unfold_app.end()) {
        /* A cache hit does not reach `whnf_core`. The callers are loops that must be interruptible. */
        check_system("type checker: unfold", /* do_check_interrupted */ true);
        return it->second;
    }
    expr r = whnf_core_cached(unfold_app(d, e), false, cheap_proj, false);
    if (!cheap_proj)
        m_st->m_unfold_app.insert(mk_pair(e, r));
    return r;
}

optional<expr> type_checker::unfold_whnf_core(expr const & e, bool cheap_proj) {
    if (optional<constant_info> d = is_delta(e))
        return some_expr(unfold_whnf_core(*d, e, cheap_proj));
    return none_expr();
}

expr mk_bool_true();
expr mk_bool_false();

static inline bool is_nat_lit_ext(expr const & e) { return e == *g_nat_zero || is_nat_lit(e); }
static inline nat get_nat_val(expr const & e) {
    lean_assert(is_nat_lit_ext(e));
    if (e == *g_nat_zero) return nat((unsigned)0);
    return lit_value(e).get_nat();
}

template<typename F> optional<expr> type_checker::reduce_bin_nat_op(F const & f, expr const & e, bool check_size) {
    expr arg1 = whnf(app_arg(app_fn(e)));
    if (!is_nat_lit_ext(arg1)) return none_expr();
    expr arg2 = whnf(app_arg(e));
    if (!is_nat_lit_ext(arg2)) return none_expr();
    nat v1 = get_nat_val(arg1);
    nat v2 = get_nat_val(arg2);
    nat r(f(v1.raw(), v2.raw()));
    // `add`/`sub`/`mul` can accumulate large numerals in a recursor loop. Their
    // operands are already bounded, so computing `r` is cheap; reject once the
    // result itself exceeds the size limit.
    if (check_size)
        check_nat_size(env(), nat_size_in_bytes(r));
    return some_expr(mk_lit(literal(r)));
}

optional<expr> type_checker::reduce_pow(expr const & e) {
    expr arg1 = whnf(app_arg(app_fn(e)));
    if (!is_nat_lit_ext(arg1)) return none_expr();
    expr arg2 = whnf(app_arg(e));
    if (!is_nat_lit_ext(arg2)) return none_expr();
    nat base = get_nat_val(arg1);
    nat exp  = get_nat_val(arg2);
    size_t k = get_count_arg(env(), exp, "Nat.pow");
    // `base^exp` has at most `size(base) * k` bytes (`base <= 1` yields `0`/`1`).
    // Compare via division to avoid overflowing the product.
    if (base > nat(1) && k != 0 && nat_size_in_bytes(base) > g_nat_max_size / k)
        throw kernel_exception(env(), "the kernel refused to evaluate `Nat.pow` because "
            "the result would exceed the maximum numeral size; increase the "
            "LEAN_NAT_MAX_SIZE environment variable to allow it");
    return some_expr(mk_lit(literal(nat(nat_pow(base.raw(), exp.raw())))));
}

optional<expr> type_checker::reduce_shiftLeft(expr const & e) {
    expr arg1 = whnf(app_arg(app_fn(e)));
    if (!is_nat_lit_ext(arg1)) return none_expr();
    expr arg2 = whnf(app_arg(e));
    if (!is_nat_lit_ext(arg2)) return none_expr();
    nat v = get_nat_val(arg1); // value being shifted
    nat shift = get_nat_val(arg2); // shift amount, in bits
    // `v <<< shift = v * 2^shift` has about `size(v) + shift/8` bytes; `0 <<< _ = 0`.
    if (!v.is_zero()) {
        size_t k = get_count_arg(env(), shift, "Nat.shiftLeft");
        check_nat_size(env(), nat_size_in_bytes(v) + k / 8 + 1);
    }
    return some_expr(mk_lit(literal(nat(lean_nat_shiftl(v.raw(), shift.raw())))));
}

template<typename F> optional<expr> type_checker::reduce_bin_nat_pred(F const & f, expr const & e) {
    expr arg1 = whnf(app_arg(app_fn(e)));
    if (!is_nat_lit_ext(arg1)) return none_expr();
    expr arg2 = whnf(app_arg(e));
    if (!is_nat_lit_ext(arg2)) return none_expr();
    nat v1 = get_nat_val(arg1);
    nat v2 = get_nat_val(arg2);
    return f(v1.raw(), v2.raw()) ? some_expr(mk_bool_true()) : some_expr(mk_bool_false());
}

optional<expr> type_checker::reduce_byte_array_size(expr const & e) {
    expr arg = whnf(app_arg(e));
    if (!is_byte_array_lit(arg)) return none_expr();
    return some_expr(mk_lit(literal(nat(lit_value(arg).get_byte_array().size()))));
}

optional<expr> type_checker::reduce_byte_array_get_as_nat(expr const & e) {
    expr arg1 = whnf(app_arg(app_fn(e)));
    if (!is_byte_array_lit(arg1)) return none_expr();
    expr arg2 = whnf(app_arg(e));
    if (!is_nat_lit_ext(arg2)) return none_expr();
    byte_array_ref const & ba = lit_value(arg1).get_byte_array();
    nat i = get_nat_val(arg2);
    if (i.is_small() && i.get_small_value() < ba.size())
        return some_expr(mk_lit(literal(ba.data()[i.get_small_value()])));
    return some_expr(mk_lit(literal(0u)));
}

optional<expr> type_checker::reduce_nat(expr const & e) {
    size_t nargs = get_app_num_args(e);
    if (nargs == 1) {
        expr const & f = app_fn(e);
        if (f == *g_byte_array_size) return reduce_byte_array_size(e);
        if (f == *g_nat_succ) {
            expr arg = whnf(app_arg(e));
            if (!is_nat_lit_ext(arg)) return none_expr();
            nat v = get_nat_val(arg);
            v = v + nat(1);
            check_nat_size(env(), nat_size_in_bytes(v));
            return some_expr(mk_lit(literal(v)));
        }
    } else if (nargs == 2) {
        expr const & f = app_fn(app_fn(e));
        if (!is_constant(f)) return none_expr();
        if (f == *g_nat_add) return reduce_bin_nat_op(nat_add, e, /* check_size */ true);
        if (f == *g_nat_sub) return reduce_bin_nat_op(nat_sub, e, /* check_size */ true);
        if (f == *g_nat_mul) return reduce_bin_nat_op(nat_mul, e, /* check_size */ true);
        if (f == *g_nat_pow) return reduce_pow(e);
        if (f == *g_nat_gcd) return reduce_bin_nat_op(nat_gcd, e);
        if (f == *g_nat_mod) return reduce_bin_nat_op(nat_mod, e);
        if (f == *g_nat_div) return reduce_bin_nat_op(nat_div, e);
        if (f == *g_nat_beq) return reduce_bin_nat_pred(nat_eq, e);
        if (f == *g_nat_ble) return reduce_bin_nat_pred(nat_le, e);
        if (f == *g_nat_land) return reduce_bin_nat_op(nat_land, e);
        if (f == *g_nat_lor)  return reduce_bin_nat_op(nat_lor, e);
        if (f == *g_nat_xor)  return reduce_bin_nat_op(nat_lxor, e);
        if (f == *g_nat_shiftLeft) return reduce_shiftLeft(e);
        if (f == *g_nat_shiftRight) return reduce_bin_nat_op(lean_nat_shiftr, e);
        if (f == *g_byte_array_get_as_nat) return reduce_byte_array_get_as_nat(e);
    }
    return none_expr();
}

/** \brief Put expression \c t in weak head normal form */
expr type_checker::whnf(expr const & e) {
    // Do not cache easy cases
    switch (e.kind()) {
    case expr_kind::BVar:  case expr_kind::Sort: case expr_kind::MVar: case expr_kind::Pi:
    case expr_kind::Lit:
        return e;
    case expr_kind::MData:
        return whnf(mdata_expr(e));
    case expr_kind::FVar:
        if (is_let_fvar(m_lctx, e))
            break;
        else
            return e;
    case expr_kind::Lambda: case expr_kind::App:
    case expr_kind::Const:  case expr_kind::Let: case expr_kind::Proj:
        break;
    }

    // check cache
    auto it = m_st->m_whnf.find(e);
    if (it != m_st->m_whnf.end())
        return it->second;

    expr t = whnf_core(e);
    while (true) {
        if (auto v = reduce_nat(t)) {
            m_st->m_whnf.insert(mk_pair(e, *v));
            return *v;
        } else if (auto next_t = unfold_whnf_core(t, false)) {
            t = *next_t;
        } else {
            m_st->m_whnf.insert(mk_pair(e, t));
            return t;
        }
    }
}

/** \brief Given lambda/Pi expressions \c t and \c s, return true iff \c t is def eq to \c s.

        t and s are definitionally equal
           iff
        domain(t) is definitionally equal to domain(s)
        and
        body(t) is definitionally equal to body(s) */
bool type_checker::is_def_eq_binding(expr t, expr s) {
    lean_assert(t.kind() == s.kind());
    lean_assert(is_binding(t));
    binder_scope scope(*this);
    expr_kind k = t.kind();
    buffer<expr> subst;
    do {
        optional<expr> var_s_type;
        if (binding_domain(t) != binding_domain(s)) {
            var_s_type = instantiate_rev(binding_domain(s), subst.size(), subst.data());
            expr var_t_type = instantiate_rev(binding_domain(t), subst.size(), subst.data());
            if (!is_def_eq(var_t_type, *var_s_type))
                return false;
        }
        if (has_loose_bvars(binding_body(t)) || has_loose_bvars(binding_body(s))) {
            // free variable is used inside t or s
            if (!var_s_type)
                var_s_type = instantiate_rev(binding_domain(s), subst.size(), subst.data());
            subst.push_back(scope.bind(s, *var_s_type));
        } else {
            subst.push_back(*g_dont_care); // don't care
        }
        t = binding_body(t);
        s = binding_body(s);
    } while (t.kind() == k && s.kind() == k);
    return is_def_eq(instantiate_rev(t, subst.size(), subst.data()),
                     instantiate_rev(s, subst.size(), subst.data()));
}

bool type_checker::is_def_eq(level const & l1, level const & l2) {
    if (is_equivalent(l1, l2)) {
        return true;
    } else {
        return false;
    }
}

bool type_checker::is_def_eq(levels const & ls1, levels const & ls2) {
    if (is_nil(ls1) && is_nil(ls2)) {
        return true;
    } else if (!is_nil(ls1) && !is_nil(ls2)) {
        return
            is_def_eq(head(ls1), head(ls2)) &&
            is_def_eq(tail(ls1), tail(ls2));
    } else {
        return false;
    }
}

/** \brief This is an auxiliary method for is_def_eq. It handles the "easy cases". */
lbool type_checker::quick_is_def_eq(expr const & t, expr const & s) {
    if (t == s || m_st->m_success.contains(t, s))
        return l_true;
    return quick_is_def_eq_core(t, s);
}

lbool type_checker::quick_is_def_eq_core(expr const & t, expr const & s) {
    if (t.kind() == s.kind()) {
        switch (t.kind()) {
        case expr_kind::Lambda: case expr_kind::Pi:
            return to_lbool(is_def_eq_binding(t, s));
        case expr_kind::Sort:
            return to_lbool(is_def_eq(sort_level(t), sort_level(s)));
        case expr_kind::MData:
            return to_lbool(is_def_eq(mdata_expr(t), mdata_expr(s)));
        case expr_kind::MVar:
            lean_unreachable(); // LCOV_EXCL_LINE
        case expr_kind::BVar:   case expr_kind::FVar: case expr_kind::App:
        case expr_kind::Const:  case expr_kind::Let:
        case expr_kind::Proj:
            // We do not handle these cases in this method.
            break;
        case expr_kind::Lit:
            return to_lbool(lit_value(t) == lit_value(s));
        }
    }
    return l_undef; // This is not an "easy case"
}

/** \brief Return true if arguments of \c t are definitionally equal to arguments of \c s.
    This method is used to implement an optimization in the method \c is_def_eq. */
bool type_checker::is_def_eq_args(expr t, expr s) {
    while (is_app(t) && is_app(s)) {
        if (!is_def_eq(app_arg(t), app_arg(s)))
            return false;
        t = app_fn(t);
        s = app_fn(s);
    }
    return !is_app(t) && !is_app(s);
}

/** \brief Partial applications of recursors of k-like and structure types may progress
    from getting eta-expanded. See https://github.com/leanprover/lean4/issues/12520.
    If \c s is a partial recursor call who can reduce on a neutral major, returns the eta-expanded, iota-reduced form of \c s */
optional<expr> type_checker::eta_expand_iota_reduce_recursor(expr const & s) {
    buffer<expr> s_args;
    expr const & s_fn = get_app_args(s, s_args);
    if (!is_constant(s_fn)) return none_expr();
    name s_fn_name = const_name(s_fn);
    constant_info s_info = env().get(s_fn_name);
    if (!s_info.is_recursor()) return none_expr();
    recursor_val rec_val = s_info.to_recursor_val();
    if (s_args.size() > rec_val.get_major_idx()) return none_expr();
    if (!rec_val.is_k() && !has_eta(env(), rec_val.get_major_induct()))
        return none_expr();
    size_t n_exps = rec_val.get_major_idx() + 1 - s_args.size();
    expr s_type = whnf(infer_type(s));
    flet<local_ctx> save_lctx(m_lctx, m_lctx);
    buffer<expr> fvars;
    for(size_t i = 0; i < n_exps; i++) {
        if (!is_pi(s_type))
            return none_expr();
        expr fvar = m_lctx.mk_local_decl(m_st->m_ngen, binding_name(s_type), binding_domain(s_type), binding_info(s_type));
        fvars.push_back(fvar);
        s_type = whnf(instantiate(binding_body(s_type), fvar));
    };
    if (optional<expr> r = inductive_reduce_recursor(mk_app(s, fvars), false, false)) {
        return some_expr(m_lctx.mk_lambda(fvars, *r));
    }
    return none_expr();
}

/** \brief Try to solve (fun (x : A), B) =?= s by trying eta-expansion on s */
bool type_checker::try_eta_expansion_core(expr const & t, expr const & s) {
    if (is_lambda(t) && !is_lambda(s)) {
        expr s_type = whnf(infer_type(s));
        if (!is_pi(s_type))
            return false;
        expr new_s  = mk_lambda(binding_name(s_type), binding_domain(s_type), mk_app(s, mk_bvar(0)), binding_info(s_type));
        return is_def_eq(t, new_s);
    } else if (auto new_s = eta_expand_iota_reduce_recursor(s) ) {
        return is_def_eq(t, *new_s);
    } else return false;
}

/** \brief check whether \c s is of the form <tt>mk t.1 ... t.n</tt> */
bool type_checker::try_eta_struct_core(expr const & t_, expr const & s_) {
    expr t = t_;
    expr s = s_;
    expr sf = get_app_fn(s);
    if (!is_constant(sf)) return false;
    constant_info sf_info = env().get(const_name(sf));
    if (!sf_info.is_constructor()) return false;
    constructor_val sf_val = sf_info.to_constructor_val();
    if (!has_eta(env(), sf_val.get_induct())) return false;
    expr t_type = infer_type(t);
    expr s_type = infer_type(s);
    if (!is_def_eq(t_type,s_type)) return false;
    flet<local_ctx> save_lctx(m_lctx, m_lctx);
    size_t num_ctor_args = sf_val.get_nparams() + sf_val.get_nfields();
    lean_assert(get_app_num_args(s) <= num_ctor_args);
    if (get_app_num_args(s) < num_ctor_args) {
        buffer<expr> fvars;
        /* note: `s` is a ctor application, its head's type must be of the form `As -> fields -> I As` where `As` are the structure's params, ad `fields` the constructor's fields. As such, no need to whnf its type here. If we were running the loop on `t_type` instead, whnfs would be necessary. */
        while (is_pi(s_type)) {
            expr hd = binding_domain(s_type);
            expr x  = m_lctx.mk_local_decl(m_st->m_ngen, binding_name(s_type), hd, binding_info(s_type));
            fvars.push_back(x);
            s_type = instantiate(binding_body(s_type), x);
        };
        t = mk_app(t, fvars);
        s = mk_app(s, fvars);
    };
    lean_assert(get_app_num_args(s) == num_ctor_args);
    buffer<expr> s_args;
    get_app_args(s, s_args);
    for (size_t i = sf_val.get_nparams(); i < s_args.size(); i++) {
        expr proj = mk_proj(sf_val.get_induct(), i - sf_val.get_nparams(), t);
        if (!is_def_eq(proj, s_args[i])) return false;
    }
    return true;
}

/** \brief Return true if \c t and \c s are definitionally equal because they are applications of the form
    <tt>(f a_1 ... a_n)</tt> <tt>(g b_1 ... b_n)</tt>, and \c f and \c g are definitionally equal, and
    \c a_i and \c b_i are also definitionally equal for every 1 <= i <= n.
    Return false otherwise. */
bool type_checker::is_def_eq_app(expr const & t, expr const & s) {
    if (is_app(t) && is_app(s)) {
        buffer<expr> t_args;
        buffer<expr> s_args;
        expr t_fn = get_app_args(t, t_args);
        expr s_fn = get_app_args(s, s_args);
        if (is_def_eq(t_fn, s_fn) && t_args.size() == s_args.size()) {
            size_t i = 0;
            for (; i < t_args.size(); i++) {
                if (!is_def_eq(t_args[i], s_args[i]))
                    break;
            }
            if (i == t_args.size())
                return true;
        }
    }
    return false;
}

/** \brief Return true if \c t and \c s are definitionally equal due to proof irrelevant.
    Return false otherwise. */
lbool type_checker::is_def_eq_proof_irrel(expr const & t, expr const & s) {
    // Proof irrelevance support for Prop (aka Type.{0})
    return is_proof(t) ? l_true : l_undef;
}

// Without C++20 heterogeneous lookup, `contains` implicitly converts `expr_pair_ref`
// to an owning `expr_pair`, incrementing and decrementing both reference counts.
bool type_checker::state::expr_pair_set::contains(expr const & t, expr const & s) const {
    unsigned h1 = hash(t), h2 = hash(s);
    // Equal hashes leave the insertion order ambiguous. Probe both orders in that case.
    return (h1 <= h2 && m_set.contains(expr_pair_ref(t, s))) ||
           (h2 <= h1 && m_set.contains(expr_pair_ref(s, t)));
}

void type_checker::state::expr_pair_set::insert(expr const & t, expr const & s) {
    if (hash(t) <= hash(s))
        m_set.insert(mk_pair(t, s));
    else
        m_set.insert(mk_pair(s, t));
}

/**
\brief Return `some e'` if `e` is of the form `s.<idx> ...` where `s.<idx>` represents a projection,
and `e` can be reduced using `whnf_core`.
*/
optional<expr> type_checker::try_unfold_proj_app(expr const & e) {
    expr const & f = get_app_fn(e);
    if (is_proj(f)) {
        expr e_new = whnf_core(e);
        return e_new != e ? optional<expr>(e_new) : none_expr();
    }
    return none_expr();
}

/** \brief Perform one lazy delta-reduction step.
     Return
     - l_true if t_n and s_n are definitionally equal.
     - l_false if they are not definitionally equal.
     - l_undef it the step did not manage to establish whether they are definitionally equal or not.

     \remark t_n, s_n and cs are updated. */
auto type_checker::lazy_delta_reduction_step(expr & t_n, expr & s_n) -> reduction_status {
    auto d_t = is_delta(t_n);
    auto d_s = is_delta(s_n);
    if (!d_t && !d_s) {
        return reduction_status::DefUnknown;
    } else if (d_t && !d_s) {
        /* If `s_n` is a projection application, we try to unfold it instead.
           We added this extra test to address a performance issue at defeq tests such as
           ```lean
           expensive_term =?= instFoo.1 a
           ```
           Without this check, we would keep lazy unfolding `expensive_term` (e.g., it contains function
           defined using well-founded recursion).
        */
        if (auto s_n_new = try_unfold_proj_app(s_n)) {
            s_n = *s_n_new;
        } else {
            t_n = unfold_whnf_core(*d_t, t_n, true);
        }
    } else if (!d_t && d_s) {
        /* If `t_n` is a projection application, we try to unfold it instead. See comment above. */
        if (auto t_n_new = try_unfold_proj_app(t_n)) {
            t_n = *t_n_new;
        } else {
            s_n = unfold_whnf_core(*d_s, s_n, true);
        }
    } else {
        int c = compare(d_t->get_hints(), d_s->get_hints());
        if (c < 0) {
            t_n = unfold_whnf_core(*d_t, t_n, true);
        } else if (c > 0) {
            s_n = unfold_whnf_core(*d_s, s_n, true);
        } else {
            if (is_app(t_n) && is_app(s_n) && is_eqp(*d_t, *d_s) && d_t->get_hints().is_regular()) {
                // Optimization:
                // We try to check if their arguments are definitionally equal.
                // If they are, then t_n and s_n must be definitionally equal, and we can
                // skip the delta-reduction step.
                if (!m_st->m_failure.contains(t_n, s_n)) {
                    if (is_def_eq(const_levels(get_app_fn(t_n)), const_levels(get_app_fn(s_n))) &&
                        is_def_eq_args(t_n, s_n)) {
                        return reduction_status::DefEqual;
                    } else {
                        m_st->m_failure.insert(t_n, s_n);
                    }
                }
            }
            t_n = unfold_whnf_core(*d_t, t_n, true);
            s_n = unfold_whnf_core(*d_s, s_n, true);
        }
    }
    switch (quick_is_def_eq(t_n, s_n)) {
    case l_true:  return reduction_status::DefEqual;
    case l_false: return reduction_status::DefDiff;
    case l_undef: return reduction_status::Continue;
    }
    lean_unreachable();
}

inline bool is_nat_zero(expr const & t) {
    return t == *g_nat_zero || (is_nat_lit(t) && lit_value(t).is_zero());
}

inline optional<expr> is_nat_succ(expr const & t) {
    if (is_nat_lit(t)) {
        nat val = lit_value(t).get_nat();
        if (!val.is_zero()) {
            return some_expr(mk_lit(literal(val - nat(1))));
        }
    }

    if (get_app_fn(t) == *g_nat_succ && get_app_num_args(t) == 1) {
        return some_expr(app_arg(t));
    }
    return none_expr();
}

lbool type_checker::is_def_eq_offset(expr const & t, expr const & s) {
    if (is_nat_zero(t) && is_nat_zero(s))
        return l_true;
    optional<expr> pred_t = is_nat_succ(t);
    optional<expr> pred_s = is_nat_succ(s);
    if (pred_t && pred_s) {
        return to_lbool(is_def_eq_core(*pred_t, *pred_s));
    }
    return l_undef;
}

/** \remark t_n, s_n are updated. */
lbool type_checker::lazy_delta_reduction(expr & t_n, expr & s_n) {
    while (true) {
        lbool r = is_def_eq_offset(t_n, s_n);
        if (r != l_undef) return r;

        if ((!has_fvar(t_n) && !has_fvar(s_n)) || m_eager_reduce) {
            if (auto t_v = reduce_nat(t_n)) {
                return to_lbool(is_def_eq_core(*t_v, s_n));
            } else if (auto s_v = reduce_nat(s_n)) {
                return to_lbool(is_def_eq_core(t_n, *s_v));
            }
        }

        switch (lazy_delta_reduction_step(t_n, s_n)) {
        case reduction_status::Continue:   break;
        case reduction_status::DefUnknown: return l_undef;
        case reduction_status::DefEqual:   return l_true;
        case reduction_status::DefDiff:    return l_false;
        }
    }
}

/*
Auxiliary method for checking `t_n.idx =?= s_n.idx`.
It lazily unfolds `t_n` and `s_n`.
Recall that the simpler approach used at `Meta.ExprDefEq` cannot be used in the
kernel since it does not have access to reducibility annotations.
The approach used here is more complicated, but it is also more powerful.
*/
bool type_checker::lazy_delta_proj_reduction(expr & t_n, expr & s_n, name const & sname, nat const & idx) {
    while (true) {
        switch (lazy_delta_reduction_step(t_n, s_n)) {
        case reduction_status::Continue:   break;
        case reduction_status::DefEqual:   return true;
        case reduction_status::DefUnknown:
        case reduction_status::DefDiff:
            size_t i;
            if (to_proj_idx(idx, i)) {
                if (auto t = reduce_proj_core(t_n, sname, i)) {
                if (auto s = reduce_proj_core(s_n, sname, i)) {
                    return is_def_eq_core(*t, *s);
                }}
            }
            return is_def_eq_core(t_n, s_n);
        }
    }
}


bool type_checker::is_unit_like(expr const & t) {
    auto it = m_st->m_unit_like.find(t);
    if (it != m_st->m_unit_like.end())
        return it->second;
    bool r = is_unit_like_core(t);
    m_st->m_unit_like.insert(mk_pair(t, r));
    return r;
}

/** Takes a type of the form `A1 -> ... -> An-> I As`, checks that `I` is a (non-recursive) structure, and that each (instantiated) fields is itself either a proposition or a unit-like type*/
bool type_checker::is_unit_like_core(expr const & t) {
    buffer<expr> args;
    buffer<expr> fvars;
    flet<local_ctx> save_lctx(m_lctx, m_lctx);

    expr I = whnf(t);
    // If type is an arrow-type, we check if the final codomain is unit-like
    while (is_pi(I)) {
        expr hd = binding_domain(I);
        expr x  = m_lctx.mk_local_decl(m_st->m_ngen, binding_name(I), hd, binding_info(I));
        fvars.push_back(x);
        I       = whnf(instantiate(binding_body(I), x));
    }
    I = get_app_args(I, args);
    if (!is_constant(I))
        return false;
    name I_name = const_name(I);
    // same check as in try_eta_struct_core
    if (!has_eta(env(), I_name))
        return false;
    name ctor_name = head(env().get(I_name).to_inductive_val().get_cnstrs());
    constant_val ctor_val = env().get(ctor_name).to_constructor_val().to_constant_val();
    expr ctor_ty = ctor_val.get_type();
    ctor_ty = instantiate_lparams(ctor_ty, ctor_val.get_lparams(), const_levels(I));
    // `I` is a structure, and in particular has no indices. Furthermore, it is a type, so `args.size() = I_val.nparams()`
    for (unsigned i = 0; i < args.size(); i++)
        ctor_ty = binding_body(ctor_ty);
    ctor_ty = instantiate_rev(ctor_ty, args.size(), args.data());
    // Check that every field (read, every domain) of the constructor are themselves unit-like
    while (is_pi(ctor_ty)) {
        expr hd = binding_domain(ctor_ty);
        if (!is_prop(hd) && !is_unit_like(hd))
            return false;
        expr x  = m_lctx.mk_local_decl(m_st->m_ngen, binding_name(ctor_ty), hd, binding_info(ctor_ty));
        fvars.push_back(x);
        ctor_ty = whnf(instantiate(binding_body(ctor_ty), x));
    }
    return true;
}

/*
  Return `true` if the types of the given expressions is a structure-like inductive datatype
  with a single constructor for which all fields are unit-like or Prop types,
  or a dependent arrow for which the final codomain is unit-like. */
bool type_checker::is_def_eq_unit_like(expr const & t, expr const & s) {
    expr t_type = whnf(infer_type(t));
    if (!is_unit_like(t_type))
        return false;
    return is_def_eq_core(t_type, infer_type(s));
}

bool type_checker::is_def_eq_core(expr const & t, expr const & s, bool update_cache) {
    scope_rec_depth guard;
    check_system("is_definitionally_equal", /* do_check_interrupted */ true);
    // Structural equality and cache hits never need a new entry.
    if (t == s || m_st->m_success.contains(t, s))
        return true;
    bool r = is_def_eq_step(t, s);
    if (r && update_cache)
        m_st->m_success.insert(t, s);
    return r;
}

bool type_checker::is_def_eq_step(expr const & t, expr const & s) {
    lbool r = quick_is_def_eq_core(t, s);
    if (r != l_undef) return r == l_true;

    // Very basic support for proofs by reflection. If `t` has no free variables and `s` is `Bool.true`,
    // we fully reduce `t` and check whether result is `s`.
    // This code path is taken in particular when using the `decide` tactic, which produces
    // proof terms of the form `Eq.refl true : decide p = true`.
    if ((!has_fvar(t) || m_eager_reduce) && is_constant(s, *g_bool_true)) {
        if (is_constant(whnf(t), *g_bool_true)) {
            return true;
        }
    }

    r = is_def_eq_proof_irrel(t, s);
    if (r != l_undef) return r == l_true;

    /*
      Apply whnf (without using delta-reduction or normalizer extensions), *and*
      without using `whnf` when reducing projections.
      Reason: we want to try to avoid unfolding definitions when processing `a.i =?= b.i`,
      and first try `a =?= b` before reducing `a.i` and `b.i`. Recall that `whnf_core` with `cheap_proj = true` still
      reduces terms such as `{ fst := 10, snd := 20 }.1` to `10`.
    */
    expr t_n = whnf_core(t, false, true);
    expr s_n = whnf_core(s, false, true);

    if (!is_eqp(t_n, t) || !is_eqp(s_n, s)) {
        r = quick_is_def_eq(t_n, s_n);
        if (r != l_undef) return r == l_true;
    }

    /* NB: `lazy_delta_reduction` updates `t_n` and `s_n` even when returning `l_undef`. */
    r = lazy_delta_reduction(t_n, s_n);
    if (r != l_undef) return r == l_true;

    if (is_constant(t_n) && is_constant(s_n) && const_name(t_n) == const_name(s_n) &&
        is_def_eq(const_levels(t_n), const_levels(s_n)))
        return true;

    if (is_fvar(t_n) && is_fvar(s_n) && fvar_name(t_n) == fvar_name(s_n))
        return true;

    if (is_proj(t_n) && is_proj(s_n) && proj_sname(t_n) == proj_sname(s_n) && proj_idx(t_n) == proj_idx(s_n)) {
        expr t_c = proj_expr(t_n);
        expr s_c = proj_expr(s_n);
        if (lazy_delta_proj_reduction(t_c, s_c, proj_sname(t_n), proj_idx(t_n)))
            return true;
    }

    // Invoke `whnf_core` again, but now using `whnf` to reduce projections.
    expr t_n_n = whnf_core(t_n);
    expr s_n_n = whnf_core(s_n);
    if (!is_eqp(t_n_n, t_n) || !is_eqp(s_n_n, s_n))
        return is_def_eq_core(t_n_n, s_n_n);

    // At this point, t_n and s_n are in weak head normal form (modulo metavariables and proof irrelevance)
    if (is_def_eq_app(t_n, s_n))
        return true;

    if (try_eta_expansion(t_n, s_n))
        return true;

    if (try_eta_struct(t_n, s_n))
        return true;

    if (is_def_eq_unit_like(t_n, s_n))
        return true;

    return false;
}

bool type_checker::is_def_eq(expr const & t, expr const & s) {
    return is_def_eq_core(t, s, /* update_cache */ true);
}

type_checker::type_checker(environment const & env, local_ctx const & lctx, diagnostics * diag, definition_safety ds):
    m_st_owner(true), m_st(new state(env)), m_diag(diag),
    m_lctx(lctx), m_definition_safety(ds), m_lparams(nullptr) {
}

type_checker::~type_checker() {
    if (m_st_owner)
        delete m_st;
}

inline static expr * new_persistent_expr_const(name const & n) {
    expr * e = new expr(mk_const(n));
    mark_persistent(e->raw());
    return e;
}

/* Read `var` as a byte count, falling back to `default_value` when it is unset
   or malformed. */
static size_t read_nat_size_env(char const * var, size_t default_value) {
    char const * s = getenv(var);
    if (s == nullptr)
        return default_value;
    char * end = nullptr;
    unsigned long long v = strtoull(s, &end, 10);
    if (end == s || *end != '\0')
        return default_value;
    return static_cast<size_t>(v);
}

void initialize_type_checker() {
    g_nat_max_size = read_nat_size_env("LEAN_NAT_MAX_SIZE", LEAN_NAT_MAX_SIZE_DEFAULT);
    g_kernel_fresh = new name("_kernel_fresh");
    mark_persistent(g_kernel_fresh->raw());
    g_bool_true    = new name{"Bool", "true"};
    mark_persistent(g_bool_true->raw());
    g_eager_reduce = new name{"eagerReduce"};
    g_string       = new name{"String"};
    mark_persistent(g_string->raw());
    g_byte_array   = new name{"ByteArray"};
    mark_persistent(g_byte_array->raw());
    g_dont_care    = new_persistent_expr_const("dontcare");
    g_nat_zero     = new_persistent_expr_const({"Nat", "zero"});
    g_nat_succ     = new_persistent_expr_const({"Nat", "succ"});
    g_nat_add      = new_persistent_expr_const({"Nat", "add"});
    g_nat_sub      = new_persistent_expr_const({"Nat", "sub"});
    g_nat_mul      = new_persistent_expr_const({"Nat", "mul"});
    g_nat_pow      = new_persistent_expr_const({"Nat", "pow"});
    g_nat_gcd      = new_persistent_expr_const({"Nat", "gcd"});
    g_nat_div      = new_persistent_expr_const({"Nat", "div"});
    g_nat_mod      = new_persistent_expr_const({"Nat", "mod"});
    g_nat_beq      = new_persistent_expr_const({"Nat", "beq"});
    g_nat_ble      = new_persistent_expr_const({"Nat", "ble"});
    g_nat_land     = new_persistent_expr_const({"Nat", "land"});
    g_nat_lor      = new_persistent_expr_const({"Nat", "lor"});
    g_nat_xor      = new_persistent_expr_const({"Nat", "xor"});
    g_nat_shiftLeft  = new_persistent_expr_const({"Nat", "shiftLeft"});
    g_nat_shiftRight = new_persistent_expr_const({"Nat", "shiftRight"});
    g_byte_array_size = new_persistent_expr_const({"ByteArray", "size"});
    g_byte_array_get_as_nat = new_persistent_expr_const({"ByteArray", "getAsNat!"});
    register_name_generator_prefix(*g_kernel_fresh);
}

void finalize_type_checker() {
    delete g_kernel_fresh;
    delete g_bool_true;
    delete g_eager_reduce;
    delete g_string;
    delete g_byte_array;
    delete g_dont_care;
    delete g_nat_succ;
    delete g_nat_zero;
    delete g_nat_add;
    delete g_nat_sub;
    delete g_nat_mul;
    delete g_nat_pow;
    delete g_nat_gcd;
    delete g_nat_div;
    delete g_nat_mod;
    delete g_nat_beq;
    delete g_nat_ble;
    delete g_nat_land;
    delete g_nat_lor;
    delete g_nat_xor;
    delete g_nat_shiftLeft;
    delete g_nat_shiftRight;
    delete g_byte_array_size;
    delete g_byte_array_get_as_nat;
}
}
