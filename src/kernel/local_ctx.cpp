/*
Copyright (c) 2018 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#include "runtime/sstream.h"
#include "kernel/local_ctx.h"
#include "kernel/abstract.h"

namespace lean {
extern "C" object * lean_mk_local_decl(object * index, object * fvarid, object * user_name, object * type, uint8 bi);
extern "C" object * lean_mk_let_decl(object * index, object * fvarid, object * user_name, object * type, object * val, uint8 nondep);
extern "C" uint8 lean_local_decl_binder_info(b_obj_arg d);
extern "C" uint8 lean_local_decl_nondep(b_obj_arg d);

local_decl::local_decl(size_t idx, name const & n, name const & un, expr const & t, expr const & v, bool nondep):
    object_ref(lean_mk_let_decl(nat(idx).to_obj_arg(), n.to_obj_arg(), un.to_obj_arg(), t.to_obj_arg(), v.to_obj_arg(), nondep)) {
}

bool local_decl::is_nondep() const {
    return lean_local_decl_nondep(raw());
}

local_decl::local_decl(size_t idx, name const & n, name const & un, expr const & t, binder_info bi):
    object_ref(lean_mk_local_decl(nat(idx).to_obj_arg(), n.to_obj_arg(), un.to_obj_arg(), t.to_obj_arg(), static_cast<uint8>(bi))) {
}

binder_info local_decl::get_info() const {
    return static_cast<binder_info>(lean_local_decl_binder_info(raw()));
}

expr local_decl::mk_ref() const {
    return mk_fvar(get_name());
}

extern "C" object * lean_mk_empty_local_ctx(object*);
extern "C" object * lean_local_ctx_num_indices(b_obj_arg);
extern "C" object * lean_local_ctx_mk_local_decl(object * lctx, object * name, object * user_name, object * expr, uint8 bi);
extern "C" object * lean_local_ctx_mk_let_decl(object * lctx, object * name, object * user_name, object * type, object * value, uint8 non_dep);
extern "C" object * lean_local_ctx_find(b_obj_arg lctx, b_obj_arg name);

local_ctx::local_ctx():object_ref(lean_mk_empty_local_ctx(box(0))) {
}

local_decl local_ctx::mk_local_decl(name const & n, name const & un, expr const & type, expr const & value, bool nondep) {
    size_t idx = unbox(lean_local_ctx_num_indices(raw()));
    m_obj = lean_local_ctx_mk_let_decl(raw(), n.to_obj_arg(), un.to_obj_arg(), type.to_obj_arg(), value.to_obj_arg(), nondep);
    return local_decl(idx, n, un, type, value, nondep);
}

local_decl local_ctx::mk_local_decl(name const & n, name const & un, expr const & type, binder_info bi) {
    size_t idx = unbox(lean_local_ctx_num_indices(raw()));
    m_obj = lean_local_ctx_mk_local_decl(raw(), n.to_obj_arg(), un.to_obj_arg(), type.to_obj_arg(), static_cast<uint8>(bi));
    return local_decl(idx, n, un, type, bi);
}

optional<local_decl> local_ctx::find_local_decl(name const & n) const {
    return to_optional<local_decl>(lean_local_ctx_find(raw(), n.raw()));
}

local_decl local_ctx::get_local_decl(name const & n) const {
    if (optional<local_decl> r = find_local_decl(n)) {
        return *r;
    } else {
        // lean_assert(false);
        throw exception(sstream() << "unknown free variable: " << n);
    }
}

template<bool is_lambda>
expr local_ctx::mk_binding(size_t num, expr const * fvars, expr const & b, bool remove_dead_let) const {
    expr r     = abstract(b, num, fvars);
    size_t i = num;
    while (i > 0) {
        --i;
        local_decl const & decl = get_local_decl(fvar_name(fvars[i]));
        if (optional<expr> const & opt_val = decl.get_value(true)) {
            if (!remove_dead_let || has_loose_bvar(r, 0)) {
                expr type  = abstract(decl.get_type(), i, fvars);
                expr value = abstract(*opt_val, i, fvars);
                r = ::lean::mk_let(decl.get_user_name(), type, value, r, decl.is_nondep());
            } else {
                r = lower_loose_bvars(r, 1, 1);
            }
        } else if (is_lambda) {
            expr type = abstract(decl.get_type(), i, fvars);
            r = ::lean::mk_lambda(decl.get_user_name(), type, r, decl.get_info());
        } else {
            expr type = abstract(decl.get_type(), i, fvars);
            r = ::lean::mk_pi(decl.get_user_name(), type, r, decl.get_info());
        }
    }
    return r;
}

expr local_ctx::mk_lambda(size_t num, expr const * fvars, expr const & e, bool remove_dead_let) const {
    return mk_binding<true>(num, fvars, e, remove_dead_let);
}

expr local_ctx::mk_pi(size_t num, expr const * fvars, expr const & e, bool remove_dead_let) const {
    return mk_binding<false>(num, fvars, e, remove_dead_let);
}

void initialize_local_ctx() {
}

void finalize_local_ctx() {
}
}
