/*
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Sebastian Ullrich

A simple interpreter for evaluating λRC IR code.

Motivation
==========

Even with a JIT compiler, we still have a need for a simpler interpreter on platforms LLVM JIT does not support (i.e.
WebAssembly). Because this is mostly an edge case, we strive for simplicity instead of performance and thus reuse the
existing compiler IR. Frequently executed declarations also cache decoded operands and local jump targets.

Implementation
==============

The interpreter mainly consists of a homogeneous stack of `value`s, which are either unboxed values or pointers to boxed
objects. The IR type system tells us which union member is active at any time. IR variables are mapped to stack
slots by adding the current base pointer to the variable index. Frame sizes are taken from the `DeclInfo` the IR
lowering computes for each declaration. Further stacks are used for storing join points and call
stack metadata. The interpreted IR is taken directly from the elab_environment. Whenever possible, we try to switch to native
code by checking for the mangled symbol via dlsym/GetProcAddress, which is also how we can call external functions
(which only works if the file declaring them has already been compiled). For supported signatures we call native functions directly,
and use their boxed wrappers for other signatures. See also
`call/lookup_symbol` below.

*/
#include <algorithm>
#include <string>
#include <vector>
#include <memory>
#include <mutex>
#include <shared_mutex>
#include <utility>
#ifdef LEAN_WINDOWS
#include <windows.h>
#include <psapi.h>
#else
#include <dlfcn.h>
#endif
#include "library/ir_interpreter.h"
#include "runtime/flet.h"
#include "runtime/apply.h"
#include "runtime/interrupt.h"
#include "runtime/io.h"
#include "runtime/option_ref.h"
#include "runtime/array_ref.h"
#include "kernel/trace.h"
#include "library/constants.h"
#include "library/time_task.h"
#include "library/ir_types.h"
#include "library/init_attribute.h"
#include "util/nat.h"
#include "util/option_declarations.h"
#include "util/name_hash_map.h"

#ifndef LEAN_DEFAULT_INTERPRETER_PREFER_NATIVE
#define LEAN_DEFAULT_INTERPRETER_PREFER_NATIVE true
#endif

namespace lean {
namespace ir {
// C++ wrappers of Lean data types

typedef object_ref lit_val;
typedef object_ref ctor_info;

type to_type(object * obj) {
    if (!is_scalar(obj)) throw exception("unsupported IRType");
    else return static_cast<type>(unbox(obj));
}
type cnstr_get_type(object_ref const & o, unsigned i) { return to_type(cnstr_get(o.raw(), i)); }

bool arg_is_irrelevant(arg const & a) { return is_scalar(a.raw()); }
var_id const & arg_var_id(arg const & a) { lean_assert(!arg_is_irrelevant(a)); return cnstr_get_ref_t<var_id>(a, 0); }

enum class lit_val_kind { Num, Str, ByteArray, Float, Float32 };
lit_val_kind lit_val_tag(lit_val const & l) { return static_cast<lit_val_kind>(cnstr_tag(l.raw())); }
nat const & lit_val_num(lit_val const & l) { lean_assert(lit_val_tag(l) == lit_val_kind::Num); return cnstr_get_ref_t<nat>(l, 0); }
string_ref const & lit_val_str(lit_val const & l) { lean_assert(lit_val_tag(l) == lit_val_kind::Str); return cnstr_get_ref_t<string_ref>(l, 0); }
byte_array_ref const & lit_val_byte_array(lit_val const & l) { lean_assert(lit_val_tag(l) == lit_val_kind::ByteArray); return cnstr_get_ref_t<byte_array_ref>(l, 0); }
uint64_t lit_val_float_bits(lit_val const & l) { lean_assert(lit_val_tag(l) == lit_val_kind::Float); return cnstr_get_uint64(l.raw(), 0); }
uint32_t lit_val_float32_bits(lit_val const & l) { lean_assert(lit_val_tag(l) == lit_val_kind::Float32); return cnstr_get_uint32(l.raw(), 0); }

nat const & ctor_info_tag(ctor_info const & c) { return cnstr_get_ref_t<nat>(c, 1); }
nat const & ctor_info_size(ctor_info const & c) { return cnstr_get_ref_t<nat>(c, 2); }
nat const & ctor_info_usize(ctor_info const & c) { return cnstr_get_ref_t<nat>(c, 3); }
nat const & ctor_info_ssize(ctor_info const & c) { return cnstr_get_ref_t<nat>(c, 4); }

/* Return the only Bool scalar field in an object that has `num_obj_fields` object/usize fields */
static inline bool get_bool_field(object * o, unsigned num_obj_fields) {
    return cnstr_get_uint8(o, sizeof(void*)*num_obj_fields);
}

enum class expr_kind { Ctor, Reset, Reuse, Proj, UProj, SProj, FAp, PAp, Ap, Box, Unbox, Lit, IsShared, IsTaggedPtr };
expr_kind expr_tag(expr const & e) { return static_cast<expr_kind>(cnstr_tag(e.raw())); }
ctor_info const & expr_ctor_info(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Ctor); return cnstr_get_ref_t<ctor_info>(e, 0); }
array_ref<arg> const & expr_ctor_args(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Ctor); return cnstr_get_ref_t<array_ref<arg>>(e, 1); }
nat const & expr_reset_num_objs(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Reset); return cnstr_get_ref_t<nat>(e, 0); }
var_id const & expr_reset_obj(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Reset); return cnstr_get_ref_t<var_id>(e, 1); }
var_id const & expr_reuse_obj(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Reuse); return cnstr_get_ref_t<var_id>(e, 0); }
ctor_info const & expr_reuse_ctor(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Reuse); return cnstr_get_ref_t<ctor_info>(e, 1); }
bool expr_reuse_update_header(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Reuse); return get_bool_field(e.raw(), 3); }
array_ref<arg> const & expr_reuse_args(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Reuse); return cnstr_get_ref_t<array_ref<arg>>(e, 2); }
nat const & expr_proj_idx(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Proj); return cnstr_get_ref_t<nat>(e, 0); }
var_id const & expr_proj_obj(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Proj); return cnstr_get_ref_t<var_id>(e, 1); }
nat const & expr_uproj_idx(expr const & e) { lean_assert(expr_tag(e) == expr_kind::UProj); return cnstr_get_ref_t<nat>(e, 0); }
var_id const & expr_uproj_obj(expr const & e) { lean_assert(expr_tag(e) == expr_kind::UProj); return cnstr_get_ref_t<var_id>(e, 1); }
nat const & expr_sproj_idx(expr const & e) { lean_assert(expr_tag(e) == expr_kind::SProj); return cnstr_get_ref_t<nat>(e, 0); }
nat const & expr_sproj_offset(expr const & e) { lean_assert(expr_tag(e) == expr_kind::SProj); return cnstr_get_ref_t<nat>(e, 1); }
var_id const & expr_sproj_obj(expr const & e) { lean_assert(expr_tag(e) == expr_kind::SProj); return cnstr_get_ref_t<var_id>(e, 2); }
fun_id const & expr_fap_fun(expr const & e) { lean_assert(expr_tag(e) == expr_kind::FAp); return cnstr_get_ref_t<fun_id>(e, 0); }
array_ref<arg> const & expr_fap_args(expr const & e) { lean_assert(expr_tag(e) == expr_kind::FAp); return cnstr_get_ref_t<array_ref<arg>>(e, 1); }
fun_id const & expr_pap_fun(expr const & e) { lean_assert(expr_tag(e) == expr_kind::PAp); return cnstr_get_ref_t<name>(e, 0); }
array_ref<arg> const & expr_pap_args(expr const & e) { lean_assert(expr_tag(e) == expr_kind::PAp); return cnstr_get_ref_t<array_ref<arg>>(e, 1); }
/* The module declaring the callee of an `FAp`/`PAp`, as a borrowed `Name`. */
b_obj_res expr_app_mod(expr const & e) {
    lean_assert(expr_tag(e) == expr_kind::FAp || expr_tag(e) == expr_kind::PAp);
    return cnstr_get(e.raw(), 2);
}
var_id const & expr_ap_fun(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Ap); return cnstr_get_ref_t<var_id>(e, 0); }
array_ref<arg> const & expr_ap_args(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Ap); return cnstr_get_ref_t<array_ref<arg>>(e, 1); }
type expr_box_type(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Box); return cnstr_get_type(e, 0); }
var_id const & expr_box_obj(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Box); return cnstr_get_ref_t<var_id>(e, 1); }
var_id const & expr_unbox_obj(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Unbox); return cnstr_get_ref_t<var_id>(e, 0); }
lit_val const & expr_lit_val(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Lit); return cnstr_get_ref_t<lit_val>(e, 0); }
var_id const & expr_is_shared_obj(expr const & e) { lean_assert(expr_tag(e) == expr_kind::IsShared); return cnstr_get_ref_t<var_id>(e, 0); }
var_id const & expr_is_tagged_ptr_obj(expr const & e) { lean_assert(expr_tag(e) == expr_kind::IsTaggedPtr); return cnstr_get_ref_t<var_id>(e, 0); }

typedef object_ref param;
var_id const & param_var(param const & p) { return cnstr_get_ref_t<var_id>(p, 0); }
bool param_borrow(param const & p) { return get_bool_field(p.raw(), 2); }
type param_type(param const & p) { return cnstr_get_type(p, 1); }

typedef object_ref alt_core;
enum class alt_core_kind { Ctor, Default };
alt_core_kind alt_core_tag(alt_core const & a) { return static_cast<alt_core_kind>(cnstr_tag(a.raw())); }
ctor_info const & alt_core_ctor_info(alt_core const & a) { lean_assert(alt_core_tag(a) == alt_core_kind::Ctor); return cnstr_get_ref_t<ctor_info>(a, 0); }
fn_body const & alt_core_ctor_cont(alt_core const & a) { lean_assert(alt_core_tag(a) == alt_core_kind::Ctor); return cnstr_get_ref_t<fn_body>(a, 1); }
fn_body const & alt_core_default_cont(alt_core const & a) { lean_assert(alt_core_tag(a) == alt_core_kind::Default); return cnstr_get_ref_t<fn_body>(a, 0); }

static fn_body const & case_cont(array_ref<alt_core> const & alts, unsigned tag) {
    auto match = [&](alt_core const & a) -> fn_body const * {
        if (alt_core_tag(a) == alt_core_kind::Default)
            return &alt_core_default_cont(a);
        if (tag == ctor_info_tag(alt_core_ctor_info(a)).get_small_value())
            return &alt_core_ctor_cont(a);
        return nullptr;
    };
    if (LEAN_LIKELY(alts.size() == 2)) {
        if (auto * next = match(alts[0])) return *next;
        if (auto * next = match(alts[1])) return *next;
    } else {
        for (auto const & a : alts)
            if (auto * next = match(a)) return *next;
    }
    throw exception("incomplete case");
}

enum class fn_body_kind { VDecl, JDecl, Set, SetTag, USet, SSet, Inc, Dec, Del, Case, Ret, Jmp, Unreachable };
fn_body_kind fn_body_tag(fn_body const & a) { return is_scalar(a.raw()) ? static_cast<fn_body_kind>(unbox(a.raw())) : static_cast<fn_body_kind>(cnstr_tag(a.raw())); }
var_id const & fn_body_vdecl_var(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::VDecl); return cnstr_get_ref_t<var_id>(b, 0); }
type fn_body_vdecl_type(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::VDecl); return cnstr_get_type(b, 1); }
expr const & fn_body_vdecl_expr(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::VDecl); return cnstr_get_ref_t<expr>(b, 2); }
fn_body const & fn_body_vdecl_cont(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::VDecl); return cnstr_get_ref_t<fn_body>(b, 3); }
jp_id const & fn_body_jdecl_id(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::JDecl); return cnstr_get_ref_t<jp_id>(b, 0); }
array_ref<param> const & fn_body_jdecl_params(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::JDecl); return cnstr_get_ref_t<array_ref<param>>(b, 1); }
fn_body const & fn_body_jdecl_body(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::JDecl); return cnstr_get_ref_t<fn_body>(b, 2); }
fn_body const & fn_body_jdecl_cont(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::JDecl); return cnstr_get_ref_t<fn_body>(b, 3); }
var_id const & fn_body_set_var(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Set); return cnstr_get_ref_t<var_id>(b, 0); }
nat const & fn_body_set_idx(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Set); return cnstr_get_ref_t<nat>(b, 1); }
arg const & fn_body_set_arg(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Set); return cnstr_get_ref_t<arg>(b, 2); }
fn_body const & fn_body_set_cont(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Set); return cnstr_get_ref_t<fn_body>(b, 3); }
var_id const & fn_body_set_tag_var(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::SetTag); return cnstr_get_ref_t<var_id>(b, 0); }
nat const & fn_body_set_tag_cidx(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::SetTag); return cnstr_get_ref_t<nat>(b, 1); }
fn_body const & fn_body_set_tag_cont(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::SetTag); return cnstr_get_ref_t<fn_body>(b, 2); }
var_id const & fn_body_uset_target(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::USet); return cnstr_get_ref_t<var_id>(b, 0); }
nat const & fn_body_uset_idx(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::USet); return cnstr_get_ref_t<nat>(b, 1); }
var_id const & fn_body_uset_source(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::USet); return cnstr_get_ref_t<var_id>(b, 2); }
fn_body const & fn_body_uset_cont(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::USet); return cnstr_get_ref_t<fn_body>(b, 3); }
var_id const & fn_body_sset_target(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::SSet); return cnstr_get_ref_t<var_id>(b, 0); }
nat const & fn_body_sset_idx(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::SSet); return cnstr_get_ref_t<nat>(b, 1); }
nat const & fn_body_sset_offset(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::SSet); return cnstr_get_ref_t<nat>(b, 2); }
var_id const & fn_body_sset_source(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::SSet); return cnstr_get_ref_t<var_id>(b, 3); }
type fn_body_sset_type(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::SSet); return cnstr_get_type(b, 4); }
fn_body const & fn_body_sset_cont(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::SSet); return cnstr_get_ref_t<fn_body>(b, 5); }
var_id const & fn_body_inc_var(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Inc); return cnstr_get_ref_t<var_id>(b, 0); }
nat const & fn_body_inc_val(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Inc); return cnstr_get_ref_t<nat>(b, 1); }
fn_body const & fn_body_inc_cont(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Inc); return cnstr_get_ref_t<fn_body>(b, 2); }
var_id const & fn_body_dec_var(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Dec); return cnstr_get_ref_t<var_id>(b, 0); }
nat const & fn_body_dec_val(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Dec); return cnstr_get_ref_t<nat>(b, 1); }
fn_body const & fn_body_dec_cont(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Dec); return cnstr_get_ref_t<fn_body>(b, 2); }
var_id const & fn_body_del_var(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Del); return cnstr_get_ref_t<var_id>(b, 0); }
fn_body const & fn_body_del_cont(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Del); return cnstr_get_ref_t<fn_body>(b, 1); }
var_id const & fn_body_case_var(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Case); return cnstr_get_ref_t<var_id>(b, 1); }
type fn_body_case_var_type(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Case); return cnstr_get_type(b, 2); }
array_ref<alt_core> const & fn_body_case_alts(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Case); return cnstr_get_ref_t<array_ref<alt_core>>(b, 3); }
arg const & fn_body_ret_arg(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Ret); return cnstr_get_ref_t<arg>(b, 0); }
jp_id const & fn_body_jmp_jp(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Jmp); return cnstr_get_ref_t<jp_id>(b, 0); }
array_ref<arg> const & fn_body_jmp_args(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Jmp); return cnstr_get_ref_t<array_ref<arg>>(b, 1); }

typedef object_ref decl;
enum class decl_kind { Fun, Extern };
decl_kind decl_tag(decl const & a) { return is_scalar(a.raw()) ? static_cast<decl_kind>(unbox(a.raw())) : static_cast<decl_kind>(cnstr_tag(a.raw())); }
fun_id const & decl_fun_id(decl const & b) { return cnstr_get_ref_t<fun_id>(b, 0); }
array_ref<param> const & decl_params(decl const & b) { return cnstr_get_ref_t<array_ref<param>>(b, 1); }
type decl_type(decl const & b) { return cnstr_get_type(b, 2); }
fn_body const & decl_fun_body(decl const & b) {
    if (decl_tag(b) != decl_kind::Fun) {
        throw exception(sstream() << "(interpreter) IR of declaration '" << decl_fun_id(b) << "' not available; this may point to a missing `meta` check in a metaprogram");
    }
    return cnstr_get_ref_t<fn_body>(b, 3);
}
object_ref const & decl_info(decl const & b) { lean_assert(decl_tag(b) == decl_kind::Fun); return cnstr_get_ref_t<object_ref>(b, 4); }
nat const & decl_max_jp(decl const & b) { return cnstr_get_ref_t<nat>(decl_info(b), 1); }
nat const & decl_max_var(decl const & b) { return cnstr_get_ref_t<nat>(decl_info(b), 2); }

/* isMetaRestricted : BaseIO Bool */
extern "C" uint8 lean_is_meta_restricted();
extern "C" uint8 lean_environment_imports_permanent(b_obj_arg env);

/* The module of a resolved declaration: its module index plus one, zero for the current module. */
typedef size_t decl_mod;

extern "C" object * lean_ir_find_env_decl(b_obj_arg env, b_obj_arg n);
extern "C" object * lean_ir_find_env_decl_in(b_obj_arg env, b_obj_arg mod, b_obj_arg n);
/* Finds `n`, declared in the module named `mod` if that is not anonymous. */
option_ref<object_ref> find_ir_decl(elab_environment const & env, b_obj_arg mod, name const & n) {
    if (is_scalar(mod))
        return option_ref<object_ref>(lean_ir_find_env_decl(env.raw(), n.raw()));
    return option_ref<object_ref>(lean_ir_find_env_decl_in(env.raw(), mod, n.raw()));
}

extern "C" object * lean_ir_find_env_decl_boxed_at(b_obj_arg env, b_obj_arg mod, b_obj_arg n);
option_ref<decl> find_ir_decl_boxed(elab_environment const & env, decl_mod mod, name const & n) {
    return option_ref<decl>(lean_ir_find_env_decl_boxed_at(env.raw(), box(mod), n.raw()));
}

extern "C" double lean_float_of_nat(b_lean_obj_arg a);
extern "C" float lean_float32_of_nat(b_lean_obj_arg a);

static name * g_interpreter_prefer_native = nullptr;
DEBUG_CODE(static name * g_interpreter_step = nullptr;)
DEBUG_CODE(static name * g_interpreter_call = nullptr;)

// constants (lacking native declarations) initialized by `lean_run_init`
// We can assume this variable is never written to and read from in parallel; see `enableInitializersExecution`.
static name_hash_map<object *> * g_init_globals;

// reuse the compiler's name mangling to compute native symbol names
/* getSymbolStem (env : Environment) (fn : Name) :  String */
extern "C" obj_res lean_ir_get_symbol_stem_at(b_obj_arg env, b_obj_arg mod, b_obj_arg fn);
string_ref get_symbol_stem(elab_environment const & env, decl_mod mod, name const & fn) {
    return string_ref(lean_ir_get_symbol_stem_at(env.raw(), box(mod), fn.raw()));
}

extern "C" obj_res lean_mk_mangled_boxed_name(obj_arg str);

string_ref mk_mangled_boxed_name(string_ref const & str) {
    return string_ref(lean_mk_mangled_boxed_name(str.to_obj_arg()));
}

extern "C" object * lean_ir_format_fn_body_head(object * b);
std::string format_fn_body_head(fn_body const & b) {
    object_ref s(lean_ir_format_fn_body_head(b.to_obj_arg()));
    return string_to_std(s.raw());
}

static bool type_is_scalar(type t) {
    return t != type::Object && t != type::Tagged && t != type::TObject && t != type::Irrelevant
            && t != type::Void;
}

extern "C" object* lean_ir_get_regular_init_fn_name_at(b_obj_arg env, b_obj_arg mod, b_obj_arg fn);
optional<name> get_regular_init_fn_name_for(elab_environment const & env, decl_mod mod, name const & n) {
    return to_optional<name>(lean_ir_get_regular_init_fn_name_at(env.raw(), box(mod), n.raw()));
}

extern "C" object* lean_ir_get_init_fn_name_at(b_obj_arg env, b_obj_arg mod, b_obj_arg fn);
bool has_init_attribute(elab_environment const & env, decl_mod mod, name const & n) {
    return static_cast<bool>(to_optional<name>(lean_ir_get_init_fn_name_at(env.raw(), box(mod), n.raw())));
}

extern "C" object* lean_ir_get_sorry_dep_at(b_obj_arg env, b_obj_arg mod, b_obj_arg fn);
optional<name> get_sorry_dep_at(elab_environment const & env, decl_mod mod, name const & n) {
    return to_optional<name>(lean_ir_get_sorry_dep_at(env.raw(), box(mod), n.raw()));
}

extern "C" object* lean_ir_get_export_name_at(b_obj_arg env, b_obj_arg mod, b_obj_arg fn);
optional<name> get_export_name_for(elab_environment const & env, decl_mod mod, name const & n) {
    return to_optional<name>(lean_ir_get_export_name_at(env.raw(), box(mod), n.raw()));
}

/** \brief Value stored in an interpreter variable slot */
union value {
    // NOTE: the IR type system guarantees that we always access the active union member
    uint64   m_num; // big enough for any unboxed integral type
    static_assert(sizeof(size_t) <= sizeof(uint64), "uint64 should be the largest unboxed type"); // NOLINT
    double   m_float;
    float    m_float32;
    object * m_obj;

    value() {}
    // too convenient to make explicit
    value(uint64 num): m_num(num) {}
    value(object * o): m_obj(o) {}

    // would overlap with `value(uint64)` as a constructor
    static value from_float(double f) {
        value v;
        v.m_float = f;
        return v;
    }

    static value from_float32(float f) {
        value v;
        v.m_float32 = f;
        return v;
    }
};

object * box_t(value v, type t) {
    switch (t) {
    case type::Float:   return box_float(v.m_float);
    case type::Float32: return box_float32(v.m_float32);
    case type::UInt8:   return box(v.m_num);
    case type::UInt16:  return box(v.m_num);
    case type::UInt32:  return box_uint32(v.m_num);
    case type::UInt64:  return box_uint64(v.m_num);
    case type::USize:   return box_size_t(v.m_num);
    case type::Object:
    case type::Tagged:
    case type::TObject:
    case type::Irrelevant:
    case type::Void:
        return v.m_obj;
    case type::Struct:
    case type::Union:
        throw exception("not implemented yet");
    }
    lean_unreachable();
}

value unbox_t(object * o, type t) {
    switch (t) {
    case type::Float:   return value::from_float(unbox_float(o));
    case type::Float32: return value::from_float32(unbox_float32(o));
    case type::UInt8:   return unbox(o);
    case type::UInt16:  return unbox(o);
    case type::UInt32:  return unbox_uint32(o);
    case type::UInt64:  return unbox_uint64(o);
    case type::USize:   return unbox_size_t(o);
    case type::Irrelevant:
    case type::Void:
    case type::Object:
    case type::Tagged:
    case type::TObject:
        break;
    case type::Struct:
    case type::Union:
        throw exception("not implemented yet");
    }
    lean_unreachable();
}

/** \pre Very simple debug output of arbitrary values, should be extended. */
void print_value(tout & ios, value const & v, type t) {
    if (t == type::Float) {
        ios << v.m_float;
    } else if (t == type::Float32) {
        ios << v.m_float32;
    } else if (type_is_scalar(t)) {
        ios << v.m_num;
    } else {
        if (is_scalar(v.m_obj)) {
            ios << unbox(v.m_obj);
        } else if (v.m_obj == nullptr) {
            ios << "0x0"; // confusingly printed as "0" by the default operator<<
        } else {
            // merely following the trace of object addresses is surprisingly helpful for debugging
            ios << v.m_obj;
        }
    }
}

void print_value(tout const & ios, value const & v, type t) {
  return print_value(const_cast<tout &>(ios), v, t);
}

void * lookup_symbol_in_cur_exe(char const * sym) {
#ifdef LEAN_WINDOWS
    std::vector<HMODULE> hmods(128);
    DWORD bytes_needed;
    lean_always_assert(EnumProcessModules(GetCurrentProcess(), &hmods[0], hmods.size() * sizeof(HMODULE), &bytes_needed));
    unsigned num_mods = bytes_needed / sizeof(HMODULE);
    if (num_mods > hmods.size()) {
        hmods.resize(num_mods);
        lean_always_assert(EnumProcessModules(GetCurrentProcess(), &hmods[0], hmods.size() * sizeof(HMODULE), &bytes_needed));
    } else {
        hmods.resize(num_mods);
    }
    for (HMODULE hmod : hmods) {
        void * addr = reinterpret_cast<void *>(GetProcAddress(hmod, sym));
        if (addr) {
            return addr;
        }
    }
    return nullptr;
#else
    return dlsym(RTLD_DEFAULT, sym);
#endif
}

class interpreter;
LEAN_THREAD_PTR(interpreter, g_interpreter);

/* Evaluate common `extern` primitives directly using their native implementations
   to avoid setting up a frame and calling a boxed wrapper. */
enum class prim_kind : uint8_t {
    none,
    usize_add, usize_sub, usize_mul, usize_div, usize_mod, usize_land, usize_lor, usize_xor,
    usize_shift_left, usize_shift_right, usize_dec_eq, usize_dec_lt, usize_dec_le,
    usize_of_nat, usize_to_nat, usize_to_uint64,
    uint64_add, uint64_sub, uint64_mul, uint64_div, uint64_mod, uint64_land, uint64_lor, uint64_xor,
    uint64_shift_left, uint64_shift_right, uint64_dec_eq, uint64_dec_lt, uint64_dec_le,
    uint64_to_usize,
    array_uget, array_uget_borrowed, array_uset, array_usize, array_size,
    array_ensure_exclusive, array_set_exclusive_no_dec, array_uset_exclusive_no_dec,
    nat_add, nat_sub, nat_mul, nat_dec_lt, nat_dec_le, nat_dec_eq, nat_div, nat_mod,
    string_dec_eq, string_utf8_byte_size, string_decode, string_next, uint32_dec_eq,
    array_fget, array_fget_borrowed, array_get, array_get_borrowed,
    name_eq, string_memcmp, uint8_dec_eq, ptr_addr, ref_get
};

static constexpr struct { char const * m_prefix; char const * m_fn; prim_kind m_kind; } g_prims[] = {
    {"USize", "add", prim_kind::usize_add},
    {"USize", "sub", prim_kind::usize_sub},
    {"USize", "mul", prim_kind::usize_mul},
    {"USize", "div", prim_kind::usize_div},
    {"USize", "mod", prim_kind::usize_mod},
    {"USize", "land", prim_kind::usize_land},
    {"USize", "lor", prim_kind::usize_lor},
    {"USize", "xor", prim_kind::usize_xor},
    {"USize", "shiftLeft", prim_kind::usize_shift_left},
    {"USize", "shiftRight", prim_kind::usize_shift_right},
    {"USize", "decEq", prim_kind::usize_dec_eq},
    {"USize", "decLt", prim_kind::usize_dec_lt},
    {"USize", "decLe", prim_kind::usize_dec_le},
    {"USize", "ofNat", prim_kind::usize_of_nat},
    {"USize", "toNat", prim_kind::usize_to_nat},
    {"USize", "toUInt64", prim_kind::usize_to_uint64},
    {"UInt64", "add", prim_kind::uint64_add},
    {"UInt64", "sub", prim_kind::uint64_sub},
    {"UInt64", "mul", prim_kind::uint64_mul},
    {"UInt64", "div", prim_kind::uint64_div},
    {"UInt64", "mod", prim_kind::uint64_mod},
    {"UInt64", "land", prim_kind::uint64_land},
    {"UInt64", "lor", prim_kind::uint64_lor},
    {"UInt64", "xor", prim_kind::uint64_xor},
    {"UInt64", "shiftLeft", prim_kind::uint64_shift_left},
    {"UInt64", "shiftRight", prim_kind::uint64_shift_right},
    {"UInt64", "decEq", prim_kind::uint64_dec_eq},
    {"UInt64", "decLt", prim_kind::uint64_dec_lt},
    {"UInt64", "decLe", prim_kind::uint64_dec_le},
    {"UInt64", "toUSize", prim_kind::uint64_to_usize},
    {"Array", "uget", prim_kind::array_uget},
    {"Array", "ugetBorrowed", prim_kind::array_uget_borrowed},
    {"Array", "uset", prim_kind::array_uset},
    {"Array", "usize", prim_kind::array_usize},
    {"Array", "ensureExclusive", prim_kind::array_ensure_exclusive},
    {"Array", "setExclusiveNoDec", prim_kind::array_set_exclusive_no_dec},
    {"Array", "usetExclusiveNoDec", prim_kind::array_uset_exclusive_no_dec},
    {"Array", "size", prim_kind::array_size},
    {"Nat", "add", prim_kind::nat_add},
    {"Nat", "sub", prim_kind::nat_sub},
    {"Nat", "mul", prim_kind::nat_mul},
    {"Nat", "decLt", prim_kind::nat_dec_lt},
    {"Nat", "decLe", prim_kind::nat_dec_le},
    {"Nat", "decEq", prim_kind::nat_dec_eq},
    {"Nat", "beq", prim_kind::nat_dec_eq},
    {"Nat", "ble", prim_kind::nat_dec_le},
    {"Nat", "div", prim_kind::nat_div},
    {"Nat", "mod", prim_kind::nat_mod},
    {"String", "decodeChar", prim_kind::string_decode},
    {"String", "decEq", prim_kind::string_dec_eq},
    {"String", "utf8ByteSize", prim_kind::string_utf8_byte_size},
    {"UInt32", "decEq", prim_kind::uint32_dec_eq},
    {"UInt8", "decEq", prim_kind::uint8_dec_eq},
    {"Array", "getInternal", prim_kind::array_fget},
    {"Array", "getInternalBorrowed", prim_kind::array_fget_borrowed},
    {"Array", "get!Internal", prim_kind::array_get},
    {"Array", "get!InternalBorrowed", prim_kind::array_get_borrowed}
};

static prim_kind find_prim(name const & fn) {
    if (fn.is_string() && fn.is_atomic() && fn.get_string().num_bytes() == sizeof("ptrAddrUnsafe") - 1 &&
        strcmp(fn.get_string().data(), "ptrAddrUnsafe") == 0)
        return prim_kind::ptr_addr;
    if (fn.is_string() && fn.get_prefix().is_string() && !fn.get_prefix().is_atomic()) {
        auto part = [](name const & n, char const * s) {
            return n.is_string() && n.get_string().num_bytes() == strlen(s) && strcmp(n.get_string().data(), s) == 0;
        };
        auto const & p = fn.get_prefix();
        auto const & q = p.get_prefix();
        if (part(fn, "next") && part(p, "Pos") && part(q, "String") && q.is_atomic())
            return prim_kind::string_next;
        if (part(fn, "beq") && part(p, "Name") && part(q, "Lean") && q.is_atomic())
            return prim_kind::name_eq;
        if (part(fn, "get") && part(p, "Ref") && part(q, "Prim") &&
            part(q.get_prefix(), "ST") && q.get_prefix().is_atomic())
            return prim_kind::ref_get;
        if (part(fn, "memcmpStr") && part(p, "Internal") && part(q, "Pattern") &&
            part(q.get_prefix(), "Slice") && part(q.get_prefix().get_prefix(), "String") &&
            q.get_prefix().get_prefix().is_atomic())
            return prim_kind::string_memcmp;
    }
    if (!fn.is_string() || !fn.get_prefix().is_string() || !fn.get_prefix().is_atomic())
        return prim_kind::none;
    char const * prefix = fn.get_prefix().get_string().data();
    char const * s = fn.get_string().data();
    if (strlen(prefix) != fn.get_prefix().get_string().num_bytes() || strlen(s) != fn.get_string().num_bytes())
        return prim_kind::none;
    for (auto const & p : g_prims)
        if (strcmp(p.m_prefix, prefix) == 0 && strcmp(p.m_fn, s) == 0)
            return p.m_kind;
    return prim_kind::none;
}

struct native_symbol_cache_entry {
    // symbol address; `nullptr` if function does not have native code
    void * m_addr;
    // true iff we chose the boxed version of a function where the IR uses the unboxed version
    bool m_boxed;
    prim_kind m_prim = prim_kind::none;
    // Direct IR calls can use the original borrowing convention. Closures still need m_addr.
    void * m_direct = nullptr;
};

// Caches native symbol lookup successes _and_ failures; we assume no native code is loaded or
// unloaded after the interpreter is first invoked, so this can be a global cache.
name_hash_map<native_symbol_cache_entry> * g_native_symbol_cache;
// Imported modules without native code, recorded by `runInitAttrs` and reset when a dynamic library
// is loaded; guarded by the same mutex.
name_hash_map<bool> * g_non_native_modules;
std::shared_mutex * g_native_symbol_cache_mutex;

/* getModuleNameAt (env : Environment) (m : Nat) : Name */
extern "C" obj_res lean_ir_get_module_name_at(b_obj_arg env, b_obj_arg mod);

/* markNonNativeModule (mod : @& Name) : BaseIO Unit */
extern "C" LEAN_EXPORT obj_res lean_mark_non_native_module(b_obj_arg mod) {
    std::unique_lock<std::shared_mutex> lock(*g_native_symbol_cache_mutex);
    g_non_native_modules->insert({TO_REF(name, mod), true});
    return box(0);
}

void reset_non_native_modules() {
    std::unique_lock<std::shared_mutex> lock(*g_native_symbol_cache_mutex);
    g_non_native_modules->clear();
}

// The IR manages reference counts explicitly. Popping a frame only moves the
// stack top, and the next call can reuse the slots without resizing the vector.
template<typename T>
class slot_stack {
    std::vector<T> m_slots;
    size_t m_top = 0;
public:
    size_t size() const { return m_top; }
    T * data() { return m_slots.data(); }
    T & operator[](size_t i) {
        lean_assert(i < m_top);
        return m_slots[i];
    }
    void resize(size_t n) {
        if (n > m_slots.size()) m_slots.resize(n);
        m_top = n;
    }
    void shrink(size_t n) {
        lean_assert(n <= m_top);
        m_top = n;
    }
};

class interpreter {
    slot_stack<value> m_arg_stack;
    slot_stack<fn_body const *> m_jp_stack;
    std::vector<value> m_tail_args;
    struct frame {
        // The symbol cache or the calling closure stub owns the declaration throughout the call.
        name const & m_fn;
        // base pointers into the stack above
        size_t m_arg_bp;
        size_t m_jp_bp;

        frame(name const & mFn, size_t mArgBp, size_t mJpBp) : m_fn(mFn), m_arg_bp(mArgBp), m_jp_bp(mJpBp) {}
    };
    std::vector<frame> m_call_stack;
    elab_environment const & m_env;
    options const & m_opts;
    // if `false`, use IR code where possible
    bool m_prefer_native;
    struct constant_cache_entry {
      bool m_is_scalar;
      value m_val;
    };
    struct symbol_cache_entry;
#define LEAN_FOR_EACH_IR_OP(F) \
    F(expr) F(proj) F(proj_inc) F(sproj64) F(sproj8) F(uproj) F(ctor_scalar) \
    F(ctor_0_1) F(ctor_1_1) F(ctor_0_2) F(ctor_1_2) F(set) F(set_tag) F(uset) F(sset) F(inc) F(inc_one) \
    F(dec) F(dec_one) F(del) F(jump) F(jump_args) F(jump_one) F(jump_two) F(tail_moves) F(tail_short) F(branch) F(tag) F(ret) F(ret_unit) F(apply) F(call) \
    F(direct_unary) F(direct_pair) F(invoke) F(constant) F(owned_literal) F(shared) F(box_small) F(tail) F(unreachable) \
    F(nat_mul) F(usize_of_nat) F(usize_to_nat) F(usize_land) F(array_uset) F(string_memcmp) F(usize_add) \
    F(usize_sub) F(usize_dec_eq) F(usize_dec_lt) F(usize_dec_le) F(array_fget) F(array_fget_borrowed) \
    F(array_uget) F(array_uget_borrowed) F(array_size) F(array_usize) F(ptr_addr) F(nat_add) F(nat_sub) F(nat_dec_eq) \
    F(nat_dec_lt) F(nat_dec_le) F(name_eq) F(string_eq) F(string_size) F(uint8_dec_eq) F(uint32_dec_eq) F(ref_get) \
    F(string_decode) F(string_next) F(uint64_xor) F(uint64_shift_right) \
    F(uint64_dec_lt) F(uint64_dec_le) F(uint64_dec_eq) F(uint64_to_usize)
    enum class op : uint8_t {
#define LEAN_IR_OPCODE(name) name,
        LEAN_FOR_EACH_IR_OP(LEAN_IR_OPCODE)
#undef LEAN_IR_OPCODE
        end
    };
    struct instruction {
        op kind;
        uint8_t inline_args = 0;
        uint32_t dst = 0;
        uint32_t a = 0;
        uint32_t b = 0;
        union {
            fn_body const * form = nullptr;
            uint32_t third;
            struct { uint32_t dst, src; } second;
        };
        // Only resolved calls store a callee. Constant loads store the value instead.
        union {
            symbol_cache_entry const * callee;
            value literal;
        };
        explicit instruction(op k): kind(k), literal(box(0)) {}
    };
    struct program {
        std::vector<instruction> code;
        std::vector<uint32_t> operands;
    };
    struct symbol_cache_entry {
        // looking up IR from .oleans is slow enough to warrant its own cache; but as local IR can
        // be backtracked, this cache needs to be local as well.
        decl m_decl;
        decl_mod m_mod;
        native_symbol_cache_entry m_native;
        // The declaration owns every form in this program. Other entries stay at fixed addresses.
        mutable unsigned warmup = 5;
        mutable std::unique_ptr<program> code = nullptr;
    };
    /* Direct-mapped cache in front of `m_symbol_cache`, keyed by the address of persistent names
       (e.g. those in IR loaded from .oleans). They outlive the interpreter, so an address cannot
       be reused by another name while it runs. Entries point into the node-based `m_symbol_cache`,
       which is never erased from. */
    struct symbol_ptr_cache_entry {
        lean_object * m_key = nullptr;
        symbol_cache_entry const * m_val = nullptr;
    };
    static constexpr size_t symbol_ptr_cache_size = 1024;
    /*
    A native loop can invoke the same interpreted closure many times. To avoid looking up its
    callees and evaluating its constants on every iteration, each thread can keep one set of idle
    caches. A new interpreter takes ownership of that set only if the environment object and
    `m_prefer_native` match. An active interpreter owns its caches exclusively.

    Cache entries can point into imported .olean regions. For example, `withImportModules` unmaps
    those regions when its callback returns, even if a cache still holds a reference to the
    environment. Only environments with permanent imports may leave caches in the thread-local
    slot or add names to the global native symbol cache.

    Releasing cached values can run Lean code synchronously. `leave_caches` installs the incoming
    caches before releasing the old ones. At thread exit the finalizer empties the slot and
    prevents callbacks from filling it again.
    */
    struct caches {
        object * m_env; // owned, so that no other environment can take its address
        bool m_prefer_native;
        bool m_can_retain;
        // caches values of nullary functions ("constants")
        name_hash_map<constant_cache_entry> m_constant_cache;
        // caches symbol lookup successes _and_ failures
        name_hash_map<symbol_cache_entry> m_symbol_cache;
        // allocated on the first persistent lookup
        std::unique_ptr<symbol_ptr_cache_entry[]> m_symbol_ptr_cache;
        /* Keep reusable caches reachable from a global root for leak checkers. */
        caches * m_prev = nullptr;
        caches * m_next = nullptr;
        caches(object * env, bool prefer_native);
        void unlink();
        ~caches() {
            if (m_can_retain) unlink();
            for (auto & it : m_constant_cache)
                if (!it.second.m_is_scalar)
                    dec(it.second.m_val.m_obj);
            dec(m_env);
        }
    };
    static caches * g_all_caches;
    static std::mutex & all_caches_mutex();
    static caches * take_caches(object * env, bool prefer_native);
    static void leave_caches(caches * c);
    static caches *& left_caches();
    std::unique_ptr<caches> m_caches;
    name_hash_map<constant_cache_entry> & m_constant_cache;
    name_hash_map<symbol_cache_entry> & m_symbol_cache;
    std::unique_ptr<symbol_ptr_cache_entry[]> & m_symbol_ptr_cache;

    /** \brief Get current stack frame */
    inline frame & get_frame() {
        return m_call_stack.back();
    }

    inline value * slots() {
        return m_arg_stack.data() + get_frame().m_arg_bp;
    }

    /** \brief Get reference to stack slot of IR variable */
    inline value & var(var_id const & v, value * base) {
        // variables are 1-indexed
        size_t i = v.get_small_value() - 1;
        lean_assert(i < m_arg_stack.size() - get_frame().m_arg_bp);
        return base[i];
    }

    inline value & var(var_id const & v) { return var(v, slots()); }

    /** \brief Get reference to stack slot of a join point */
    inline fn_body const * & get_jp(jp_id const & j) {
        // join points are 1-indexed
        size_t i = get_frame().m_jp_bp + j.get_small_value() - 1;
        return m_jp_stack[i];
    }

public:
    template<class T>
    static inline T with_interpreter(elab_environment const & env, options const & opts, name const & fn, std::function<T(interpreter &)> const & f) {
        if (g_interpreter && is_eqp(g_interpreter->m_env, env) && is_eqp(g_interpreter->m_opts, opts)) {
            return f(*g_interpreter);
        } else {
            // We changed threads or the closure was stored and called in a different context.
            time_task t("interpretation", opts, fn);
            scope_trace_env scope_trace(env, opts);
            // the caches contain data from the Environment, so we cannot reuse them when changing it
            interpreter interp(env, opts);
            flet<interpreter *> fl(g_interpreter, &interp);
            return f(interp);
        }
    }

private:
    value eval_arg(arg const & a, value * base) {
        // an "irrelevant" argument is type- or proof-erased; we can use an arbitrary value for it
        return arg_is_irrelevant(a) ? box(0) : var(arg_var_id(a), base);
    }

    value eval_arg(arg const & a) { return eval_arg(a, slots()); }

    void eval_args(array_ref<arg> const & args, value * base, value * dst) {
        size_t n = args.size();
        for (size_t i = 0; i < n; i++)
            dst[i] = eval_arg(args[i], base);
    }

    /** \brief Allocate constructor object with given tag and arguments */
    object * alloc_ctor(ctor_info const & i, array_ref<arg> const & args) {
        size_t tag = ctor_info_tag(i).get_small_value();
        // number of boxed object fields
        size_t size = ctor_info_size(i).get_small_value();
        // number of unboxed USize fields (whose byte size the IR is ignorant of)
        size_t usize = ctor_info_usize(i).get_small_value();
        // byte size of all other unboxed fields
        size_t ssize = ctor_info_ssize(i).get_small_value();
        if (size == 0 && usize == 0 && ssize == 0) {
            // a constructor without data is optimized to a tagged pointer
            return box(tag);
        } else {
            object *o = alloc_cnstr(tag, size, usize * sizeof(void *) + ssize);
            for (size_t i = 0; i < args.size(); i++) {
                cnstr_set(o, i, eval_arg(args[i]).m_obj);
            }
            return o;
        }
    }

    /** \brief Return closure pointing to interpreter stub taking interpreter data, declaration to be called, and partially
        applied arguments. */
    object * mk_stub_closure(decl const & d, unsigned n, object ** args) {
        unsigned cls_size = 3 + decl_params(d).size();
        object * cls = alloc_closure(get_stub(cls_size), cls_size, 3 + n);
        closure_set(cls, 0, m_env.to_obj_arg());
        closure_set(cls, 1, m_opts.to_obj_arg());
        closure_set(cls, 2, d.to_obj_arg());
        for (unsigned i = 0; i < n ; i++)
            closure_set(cls, 3 + i, args[i]);
        return cls;
    }

    // Keep variable-sized argument buffers out of the common expression evaluation path.
    value eval_pap(expr const & e) {
        symbol_cache_entry const & sym = lookup_symbol(expr_pap_fun(e), expr_app_mod(e));
        if (sym.m_native.m_addr) {
            // point closure directly at native symbol
            object * cls = alloc_closure(sym.m_native.m_addr, decl_params(sym.m_decl).size(), expr_pap_args(e).size());
            for (unsigned i = 0; i < expr_pap_args(e).size(); i++) {
                closure_set(cls, i, eval_arg(expr_pap_args(e)[i]).m_obj);
            }
            return cls;
        } else {
            // point closure at interpreter stub
            object ** args = static_cast<object **>(LEAN_ALLOCA(expr_pap_args(e).size() * sizeof(object *))); // NOLINT
            for (size_t i = 0; i < expr_pap_args(e).size(); i++) {
                args[i] = eval_arg(expr_pap_args(e)[i]).m_obj;
            }
            return mk_stub_closure(sym.m_decl, expr_pap_args(e).size(), args);
        }
    }

    value eval_ap(expr const & e) {
        object ** args = static_cast<object **>(LEAN_ALLOCA(expr_ap_args(e).size() * sizeof(object *))); // NOLINT
        for (size_t i = 0; i < expr_ap_args(e).size(); i++) {
            args[i] = eval_arg(expr_ap_args(e)[i]).m_obj;
        }
        return apply_n(var(expr_ap_fun(e)).m_obj, expr_ap_args(e).size(), args);
    }

    value eval_expr(expr const & e, type t) {
        switch (expr_tag(e)) {
            case expr_kind::Ctor:
                return value { alloc_ctor(expr_ctor_info(e), expr_ctor_args(e)) };
            case expr_kind::Reset: { // release fields if unique reference in preparation for `Reuse` below
                object * o = var(expr_reset_obj(e)).m_obj;
                if (is_exclusive(o)) {
                    for (size_t i = 0; i < expr_reset_num_objs(e).get_small_value(); i++) {
                        cnstr_release(o, i);
                    }
                    return o;
                } else {
                    dec_ref(o);
                    return box(0);
                }
            }
            case expr_kind::Reuse: { // reuse dead allocation if possible
                object * o = var(expr_reuse_obj(e)).m_obj;
                // check if `Reset` above had a unique reference it consumed
                if (is_scalar(o)) {
                    // fall back to regular allocation
                    return alloc_ctor(expr_reuse_ctor(e), expr_reuse_args(e));
                } else {
                    // create new constructor object in-place
                    if (expr_reuse_update_header(e)) {
                        cnstr_set_tag(o, ctor_info_tag(expr_reuse_ctor(e)).get_small_value());
                    }
                    for (size_t i = 0; i < expr_reuse_args(e).size(); i++) {
                        cnstr_set(o, i, eval_arg(expr_reuse_args(e)[i]).m_obj);
                    }
                    return o;
                }
            }
            case expr_kind::Proj: // object field access
                return cnstr_get(var(expr_proj_obj(e)).m_obj, expr_proj_idx(e).get_small_value());
            case expr_kind::UProj: // USize field access
                return cnstr_get_usize(var(expr_uproj_obj(e)).m_obj, expr_uproj_idx(e).get_small_value());
            case expr_kind::SProj: { // other unboxed field access
                size_t offset = expr_sproj_idx(e).get_small_value() * sizeof(void *) +
                                expr_sproj_offset(e).get_small_value();
                object * o = var(expr_sproj_obj(e)).m_obj;
                switch (t) {
                    case type::Float: return value::from_float(cnstr_get_float(o, offset));
                    case type::Float32: return value::from_float32(cnstr_get_float32(o, offset));
                    case type::UInt8: return cnstr_get_uint8(o, offset);
                    case type::UInt16: return cnstr_get_uint16(o, offset);
                    case type::UInt32: return cnstr_get_uint32(o, offset);
                    case type::UInt64: return cnstr_get_uint64(o, offset);
                    case type::USize:
                    case type::Irrelevant:
                    case type::Void:
                    case type::Object:
                    case type::Tagged:
                    case type::TObject:
                    case type::Struct:
                    case type::Union:
                        break;
                }
                throw exception("invalid instruction");
            }
            case expr_kind::FAp: { // satured ("full") application of top-level function
                if (expr_fap_args(e).size()) {
                    return call(expr_fap_fun(e), expr_app_mod(e), expr_fap_args(e));
                } else {
                    // nullary function ("constant")
                    return load(expr_fap_fun(e), expr_app_mod(e), t);
                }
            }
            case expr_kind::PAp:
                return eval_pap(e);
            case expr_kind::Ap:
                return eval_ap(e);
            case expr_kind::Box: // box unboxed value
                return box_t(var(expr_box_obj(e)).m_num, expr_box_type(e));
            case expr_kind::Unbox: // unbox boxed value
                return unbox_t(var(expr_unbox_obj(e)).m_obj, t);
            case expr_kind::Lit: // load numeric or string literal
                switch (lit_val_tag(expr_lit_val(e))) {
                    case lit_val_kind::Num: {
                        nat const & n = lit_val_num(expr_lit_val(e));
                        switch (t) {
                            case type::Float:
                                return value::from_float(lean_float_of_nat(n.raw()));
                            case type::Float32:
                                return value::from_float32(lean_float32_of_nat(n.raw()));
                            case type::UInt8:
                            case type::UInt16:
                            case type::UInt32:
                            case type::USize:
                                return lean_usize_of_nat(n.raw());
                            case type::UInt64:
                                return lean_uint64_of_nat(n.raw());
                            // `nat` literal
                            case type::Object:
                            case type::Tagged:
                            case type::TObject:
                                return n.to_obj_arg();
                            case type::Irrelevant:
                            case type::Void:
                                break;
                            case type::Union:
                            case type::Struct:
                                break;
                        }
                        throw exception("invalid instruction");
                    }
                    case lit_val_kind::Str:
                        return lit_val_str(expr_lit_val(e)).to_obj_arg();
                    case lit_val_kind::ByteArray:
                        return lit_val_byte_array(expr_lit_val(e)).to_obj_arg();
                    case lit_val_kind::Float:
                        return value::from_float(lean_float_of_bits(lit_val_float_bits(expr_lit_val(e))));
                    case lit_val_kind::Float32:
                        return value::from_float32(lean_float32_of_bits(lit_val_float32_bits(expr_lit_val(e))));
                }
                break;
            case expr_kind::IsShared:
                return !is_exclusive(var(expr_is_shared_obj(e)).m_obj);
            case expr_kind::IsTaggedPtr:
                return !is_scalar(var(expr_is_tagged_ptr_obj(e)).m_obj);
        }
        throw exception(sstream() << "unexpected instruction kind " << static_cast<unsigned>(expr_tag(e)));
    }

    void check_system() {
        try {
            lean::check_system("interpreter");
        } catch (stack_space_exception & ex) {
            sstream ss;
            ss << ex.what() << "\n";
            ss << "interpreter stacktrace:\n";
            for (unsigned i = 0; i < m_call_stack.size(); i++) {
                ss << "#" << (i + 1) << " " << m_call_stack[m_call_stack.size() - i - 1].m_fn << "\n";
            }
            throw throwable(ss);
        }
    }

    void move_tail_args(array_ref<arg> const & args) {
        // Read every source before overwriting slots. Argument reads cannot reenter the interpreter.
        size_t n = args.size();
        if (m_tail_args.size() < n) m_tail_args.resize(n);
        value * base = slots();
        eval_args(args, base, m_tail_args.data());
        std::copy_n(m_tail_args.data(), n, base);
    }

    void eval_sset(fn_body const & b) {
        object * o = var(fn_body_sset_target(b)).m_obj;
        size_t offset = fn_body_sset_idx(b).get_small_value() * sizeof(void *) +
                        fn_body_sset_offset(b).get_small_value();
        value v = var(fn_body_sset_source(b));
        lean_assert(is_exclusive(o));
        switch (fn_body_sset_type(b)) {
            case type::Float: cnstr_set_float(o, offset, v.m_float); break;
            case type::Float32: cnstr_set_float32(o, offset, v.m_float32); break;
            case type::UInt8: cnstr_set_uint8(o, offset, v.m_num); break;
            case type::UInt16: cnstr_set_uint16(o, offset, v.m_num); break;
            case type::UInt32: cnstr_set_uint32(o, offset, v.m_num); break;
            case type::UInt64: cnstr_set_uint64(o, offset, v.m_num); break;
            case type::USize:
            case type::Irrelevant:
            case type::Void:
            case type::Object:
            case type::Tagged:
            case type::TObject:
            case type::Struct:
            case type::Union:
                throw exception(sstream() << "invalid instruction");
        }
    }

    // Only immediates can use the constant opcode without acquiring a reference.
    static void decode_literal(instruction & ins, lit_val const & lit, type t) {
        if (lit_val_tag(lit) != lit_val_kind::Num) return;
        object * n = lit_val_num(lit).raw();
        switch (t) {
        case type::UInt8:
        case type::UInt16:
        case type::UInt32:
        case type::USize:
            ins.literal = lean_usize_of_nat(n);
            break;
        case type::UInt64:
            ins.literal = lean_uint64_of_nat(n);
            break;
        case type::Object:
        case type::TObject:
        case type::Tagged:
            ins.literal = n;
            ins.kind = is_scalar(n) ? op::constant : op::owned_literal;
            return;
        default: return;
        }
        ins.kind = op::constant;
    }

    // Flatten branches and resolve local jumps, leaving symbol resolution until a call executes.
    std::unique_ptr<program> decode(decl const & d) {
        if (decl_max_var(d).get_small_value() > UINT32_MAX ||
            decl_max_jp(d).get_small_value() > 65536) return nullptr;
        auto code = std::make_unique<program>();
        auto & out = code->code;
        out.reserve(64);
        struct target { uint32_t first; fn_body const * jp; };
        std::vector<target> joins(decl_max_jp(d).get_small_value());
        auto reg = [](var_id const & v) { return static_cast<uint32_t>(v.get_small_value() - 1); };
        auto arg_reg = [&](arg const & a) { return arg_is_irrelevant(a) ? UINT32_MAX : reg(arg_var_id(a)); };
        auto block = [&](auto & self, fn_body const & start, unsigned depth) -> bool {
            if (depth >= 128) return false;
            if (depth % 16 == 0) check_system();
            auto * pc = &start;
            while (out.size() < 16384) {
                auto & b = *pc;
                switch (fn_body_tag(b)) {
                case fn_body_kind::VDecl: {
                    auto & e = fn_body_vdecl_expr(b);
                    auto & next = fn_body_vdecl_cont(b);
                    instruction ins(op::expr);
                    ins.dst = reg(fn_body_vdecl_var(b));
                    ins.form = pc;
                    if (expr_tag(e) == expr_kind::Proj && expr_proj_idx(e).get_small_value() <= UINT32_MAX) {
                        ins.kind = op::proj;
                        ins.a = reg(expr_proj_obj(e));
                        ins.b = expr_proj_idx(e).get_small_value();
                        if (fn_body_tag(next) == fn_body_kind::Inc && reg(fn_body_inc_var(next)) == ins.dst &&
                            fn_body_inc_val(next).get_small_value() == 1) {
                            ins.kind = op::proj_inc;
                            out.push_back(ins);
                            pc = &fn_body_inc_cont(next);
                            break;
                        }
                    } else if (expr_tag(e) == expr_kind::SProj) {
                        size_t idx = expr_sproj_idx(e).get_small_value();
                        size_t off = expr_sproj_offset(e).get_small_value();
                        if (off <= UINT32_MAX && idx <= (UINT32_MAX - off) / sizeof(void *)) {
                            ins.a = reg(expr_sproj_obj(e));
                            ins.b = idx * sizeof(void *) + off;
                            type t = fn_body_vdecl_type(b);
                            if (t == type::UInt64) ins.kind = op::sproj64;
                            if (t == type::UInt8) ins.kind = op::sproj8;
                        }
                    } else if (expr_tag(e) == expr_kind::UProj && expr_uproj_idx(e).get_small_value() <= UINT32_MAX) {
                        ins.kind = op::uproj;
                        ins.a = reg(expr_uproj_obj(e));
                        ins.b = expr_uproj_idx(e).get_small_value();
                    } else if (expr_tag(e) == expr_kind::Ctor) {
                        auto & info = expr_ctor_info(e);
                        auto & args = expr_ctor_args(e);
                        auto tag = ctor_info_tag(info).get_small_value();
                        if (args.size() == 0 && !ctor_info_size(info).get_small_value()) {
                            size_t bytes = ctor_info_usize(info).get_small_value() * sizeof(void *) +
                                           ctor_info_ssize(info).get_small_value();
                            if (!bytes) {
                                ins.literal = value(box(tag));
                                ins.kind = op::constant;
                            } else if (tag <= LeanMaxCtorTag && bytes <= LEAN_MAX_CTOR_SCALARS_SIZE) {
                                ins.a = tag;
                                ins.b = bytes;
                                ins.kind = op::ctor_scalar;
                            }
                        } else if (tag < 2 && (args.size() == 1 || args.size() == 2) &&
                            args.size() == ctor_info_size(info).get_small_value() &&
                            !ctor_info_usize(info).get_small_value() && !ctor_info_ssize(info).get_small_value()) {
                            ins.a = arg_reg(args[0]);
                            if (args.size() == 1) {
                                if (ins.a != UINT32_MAX) ins.kind = tag ? op::ctor_1_1 : op::ctor_0_1;
                            } else {
                                ins.b = arg_reg(args[1]);
                                if (ins.a != UINT32_MAX && ins.b != UINT32_MAX)
                                    ins.kind = tag ? op::ctor_1_2 : op::ctor_0_2;
                            }
                        }
                    } else if (expr_tag(e) == expr_kind::Lit) {
                        decode_literal(ins, expr_lit_val(e), fn_body_vdecl_type(b));
                    } else if (expr_tag(e) == expr_kind::IsShared) {
                        ins.kind = op::shared;
                        ins.a = reg(expr_is_shared_obj(e));
                    } else if (expr_tag(e) == expr_kind::Box &&
                               (expr_box_type(e) == type::UInt8 || expr_box_type(e) == type::UInt16)) {
                        ins.kind = op::box_small;
                        ins.a = reg(expr_box_obj(e));
                    } else if (expr_tag(e) == expr_kind::FAp) {
                        auto & args = expr_fap_args(e);
                        if (fn_body_tag(next) == fn_body_kind::Ret && arg_reg(fn_body_ret_arg(next)) == ins.dst &&
                            expr_fap_fun(e) == decl_fun_id(d)) {
                            // Copy directly if no argument reads a slot changed by an earlier move.
                            bool direct = args.size() <= (UINT32_MAX - code->operands.size()) / 2;
                            for (size_t i = 0; direct && i < args.size(); ++i) {
                                unsigned src = arg_reg(args[i]);
                                if (src < i && arg_reg(args[src]) != src) direct = false;
                            }
                            if (direct) {
                                ins.kind = op::tail_moves;
                                ins.a = code->operands.size();
                                for (size_t i = 0; i < args.size(); ++i) {
                                    unsigned src = arg_reg(args[i]);
                                    if (src == i) continue;
                                    code->operands.push_back(i);
                                    code->operands.push_back(src);
                                    ++ins.b;
                                }
                                // Keep one or two live moves in the instruction itself.
                                if (ins.b == 1 || ins.b == 2) {
                                    auto first = ins.a;
                                    auto const * moves = code->operands.data() + first;
                                    if (moves[1] != UINT32_MAX && (ins.b == 1 || moves[3] != UINT32_MAX)) {
                                        ins.kind = op::tail_short;
                                        bool pair = ins.b == 2;
                                        ins.a = moves[0];
                                        ins.b = moves[1];
                                        ins.second = {pair ? moves[2] : UINT32_MAX, pair ? moves[3] : 0};
                                        code->operands.resize(first);
                                    }
                                }
                            } else {
                                if (!save_operands(*code, ins, args)) return false;
                                ins.kind = op::tail;
                            }
                            out.push_back(ins);
                            return true;
                        }
                        ins.kind = op::apply;
                        if (args.size() > 0) ins.a = arg_reg(args[0]);
                        if (args.size() > 1) ins.b = arg_reg(args[1]);
                    }
                    out.push_back(ins);
                    pc = &next;
                    break;
                }
                case fn_body_kind::Set:
                    out.emplace_back(op::set);
                    out.back().dst = reg(fn_body_set_var(b));
                    out.back().a = arg_reg(fn_body_set_arg(b));
                    out.back().b = fn_body_set_idx(b).get_small_value();
                    pc = &fn_body_set_cont(b);
                    break;
                case fn_body_kind::SetTag:
                    out.emplace_back(op::set_tag);
                    out.back().dst = reg(fn_body_set_tag_var(b));
                    out.back().b = fn_body_set_tag_cidx(b).get_small_value();
                    pc = &fn_body_set_tag_cont(b);
                    break;
                case fn_body_kind::USet:
                    out.emplace_back(op::uset);
                    out.back().dst = reg(fn_body_uset_target(b));
                    out.back().a = reg(fn_body_uset_source(b));
                    out.back().b = fn_body_uset_idx(b).get_small_value();
                    pc = &fn_body_uset_cont(b);
                    break;
                case fn_body_kind::SSet:
                    out.emplace_back(op::sset);
                    out.back().form = pc;
                    pc = &fn_body_sset_cont(b);
                    break;
                case fn_body_kind::Inc:
                    if (fn_body_inc_val(b).get_small_value() > UINT32_MAX) return false;
                    out.emplace_back(fn_body_inc_val(b).get_small_value() == 1 ? op::inc_one : op::inc);
                    out.back().a = reg(fn_body_inc_var(b));
                    out.back().b = fn_body_inc_val(b).get_small_value();
                    pc = &fn_body_inc_cont(b);
                    break;
                case fn_body_kind::Dec:
                    if (fn_body_dec_val(b).get_small_value() > UINT32_MAX) return false;
                    out.emplace_back(fn_body_dec_val(b).get_small_value() == 1 ? op::dec_one : op::dec);
                    out.back().a = reg(fn_body_dec_var(b));
                    out.back().b = fn_body_dec_val(b).get_small_value();
                    pc = &fn_body_dec_cont(b);
                    break;
                case fn_body_kind::Del:
                    out.emplace_back(op::del);
                    out.back().a = reg(fn_body_del_var(b));
                    pc = &fn_body_del_cont(b);
                    break;
                case fn_body_kind::JDecl: {
                    auto j = fn_body_jdecl_id(b).get_small_value() - 1;
                    if (j >= joins.size()) return false;
                    // Fall through into the continuation. Thread unresolved jumps through dst.
                    auto prev = joins[j];
                    joins[j] = {UINT32_MAX, pc};
                    if (!self(self, fn_body_jdecl_cont(b), depth+1)) return false;
                    uint32_t target_pc = out.size();
                    if (!self(self, fn_body_jdecl_body(b), depth+1)) return false;
                    for (uint32_t k = joins[j].first; k != UINT32_MAX; ) {
                        auto next = out[k].dst;
                        out[k].dst = target_pc;
                        k = next;
                    }
                    joins[j] = prev;
                    return true;
                }
                case fn_body_kind::Jmp: {
                    auto j = fn_body_jmp_jp(b).get_small_value() - 1;
                    if (j >= joins.size() || !joins[j].jp) return false;
                    auto & args = fn_body_jmp_args(b);
                    auto & params = fn_body_jdecl_params(*joins[j].jp);
                    if (args.size() > (UINT32_MAX - code->operands.size()) / 2) return false;
                    out.emplace_back(args.size() ? op::jump_args : op::jump);
                    out.back().dst = joins[j].first;
                    joins[j].first = out.size() - 1;
                    if (args.size() == 1 && !arg_is_irrelevant(args[0])) {
                        out.back().kind = op::jump_one;
                        out.back().a = reg(param_var(params[0]));
                        out.back().b = arg_reg(args[0]);
                        return true;
                    }
                    if (args.size() == 2 && !arg_is_irrelevant(args[0]) && !arg_is_irrelevant(args[1])) {
                        auto & jump = out.back();
                        jump.kind = op::jump_two;
                        jump.a = reg(param_var(params[0]));
                        jump.b = arg_reg(args[0]);
                        jump.second = {reg(param_var(params[1])), arg_reg(args[1])};
                        return true;
                    }
                    out.back().a = code->operands.size();
                    out.back().b = args.size();
                    for (size_t i = 0; i < args.size(); ++i) {
                        code->operands.push_back(reg(param_var(params[i])));
                        code->operands.push_back(arg_reg(args[i]));
                    }
                    return true;
                }
                case fn_body_kind::Case: {
                    auto & alts = fn_body_case_alts(b);
                    if (!is_scalar(cnstr_get(b.raw(), 2))) return false;
                    bool scalar = type_is_scalar(fn_body_case_var_type(b));
                    for (auto & alt : alts) {
                        if (alt_core_tag(alt) == alt_core_kind::Default)
                            return self(self, alt_core_default_cont(alt), depth+1);
                        unsigned i = out.size();
                        out.emplace_back(scalar ? op::branch : op::tag);
                        out.back().a = reg(fn_body_case_var(b));
                        out.back().b = ctor_info_tag(alt_core_ctor_info(alt)).get_small_value();
                        if (!self(self, alt_core_ctor_cont(alt), depth+1)) return false;
                        out[i].dst = out.size();
                    }
                    out.emplace_back(op::unreachable);
                    return true;
                }
                case fn_body_kind::Ret:
                    out.emplace_back(arg_is_irrelevant(fn_body_ret_arg(b)) ? op::ret_unit : op::ret);
                    out.back().a = arg_reg(fn_body_ret_arg(b));
                    return true;
                case fn_body_kind::Unreachable:
                    out.emplace_back(op::unreachable);
                    return true;
                default: return false;
                }
            }
            return false;
        };
        if (!block(block, decl_fun_body(d), 0)) return nullptr;
        return code;
    }

    static bool save_operands(program & code, instruction & ins, array_ref<arg> const & args) {
        if (args.size() > UINT32_MAX - code.operands.size()) return false;
        ins.a = code.operands.size();
        ins.b = args.size();
        for (auto const & arg : args)
            code.operands.push_back(arg_is_irrelevant(arg) ? UINT32_MAX : arg_var_id(arg).get_small_value() - 1);
        return true;
    }

    static void copy_operands(program const & code, instruction const & i, value * base, value * dst) {
        for (size_t j = 0; j < i.b; ++j) {
            uint32_t src = code.operands[i.a + j];
            dst[j] = src == UINT32_MAX ? value(box(0)) : base[src];
        }
    }

    static void move_slots(program const & code, instruction const & i, value * r) {
        for (unsigned n = 0; n < i.b; ++n) {
            auto * pair = code.operands.data() + i.a + 2 * n;
            r[pair[0]] = pair[1] == UINT32_MAX ? value(box(0)) : r[pair[1]];
        }
    }

    void resolve(program & code, instruction & ins) {
        auto & b = *ins.form;
        auto & e = fn_body_vdecl_expr(b);
        auto & args = expr_fap_args(e);
        if (args.size() == 0) {
            ins.literal = load(expr_fap_fun(e), expr_app_mod(e), fn_body_vdecl_type(b));
            ins.kind = op::constant;
            return;
        }
        auto & sym = lookup_symbol(expr_fap_fun(e), expr_app_mod(e));
        ins.callee = &sym;
        auto prim = sym.m_native.m_prim;
        if (prim == prim_kind::none && sym.m_native.m_direct && args.size() == 1 && ins.a != UINT32_MAX) {
            ins.kind = op::direct_unary;
            return;
        }
        if (prim == prim_kind::none && sym.m_native.m_direct && args.size() == 2 &&
            ins.a != UINT32_MAX && ins.b != UINT32_MAX) {
            ins.kind = op::direct_pair;
            return;
        }
        if (prim == prim_kind::none && !sym.m_native.m_direct && !sym.m_native.m_addr &&
            decl_tag(sym.m_decl) != decl_kind::Extern) {
            // After resolution the call no longer needs its IR form. Keep up to three
            // register indices in the instruction and leave erased operands to copy_operands.
            if (args.size() <= 3 && ins.a != UINT32_MAX && ins.b != UINT32_MAX &&
                (args.size() < 3 || !arg_is_irrelevant(args[2]))) {
                if (args.size() == 3) ins.third = arg_var_id(args[2]).get_small_value() - 1;
                ins.inline_args = static_cast<uint8_t>(args.size());
            } else if (!save_operands(code, ins, args)) {
                ins.kind = op::call;
                return;
            }
            ins.kind = op::invoke;
            return;
        }
        if (prim == prim_kind::uint64_to_usize) {
            ins.kind = ins.a == UINT32_MAX ? op::call : op::uint64_to_usize;
            return;
        }
        if (prim == prim_kind::ref_get) {
            ins.a = arg_is_irrelevant(args[2]) ? UINT32_MAX : arg_var_id(args[2]).get_small_value() - 1;
            ins.kind = ins.a == UINT32_MAX ? op::call : op::ref_get;
            return;
        }
        if (prim == prim_kind::usize_of_nat || prim == prim_kind::usize_to_nat) {
            if (ins.a == UINT32_MAX) ins.kind = op::call;
            else ins.kind = prim == prim_kind::usize_of_nat ? op::usize_of_nat : op::usize_to_nat;
            return;
        }
        if (prim == prim_kind::array_uset || prim == prim_kind::string_memcmp) {
            // Array.uset has an erased type parameter and proof. Only decode the value slots.
            size_t first = prim == prim_kind::array_uset ? 1 : 0;
            size_t end = prim == prim_kind::array_uset ? 4 : 5;
            ins.kind = op::call;
            for (size_t j = first; j < end; ++j)
                if (arg_is_irrelevant(args[j])) return;
            if (save_operands(code, ins, args))
                ins.kind = prim == prim_kind::array_uset ? op::array_uset : op::string_memcmp;
            return;
        }
        // Erased operands have no stack slot. Array primitives ignore the first (type) argument.
        bool index = prim == prim_kind::array_fget || prim == prim_kind::array_fget_borrowed ||
                     prim == prim_kind::array_uget || prim == prim_kind::array_uget_borrowed;
        bool unary_with_type = prim == prim_kind::array_size || prim == prim_kind::array_usize ||
                               prim == prim_kind::ptr_addr;
        if (index) {
            if (arg_is_irrelevant(args[2])) {
                ins.kind = op::call;
                return;
            }
            ins.a = ins.b;
            ins.b = arg_var_id(args[2]).get_small_value() - 1;
        }
        if ((!unary_with_type && ins.a == UINT32_MAX) || ins.b == UINT32_MAX) {
            ins.kind = op::call;
            return;
        }
        switch (prim) {
        case prim_kind::name_eq: ins.kind = op::name_eq; break;
        case prim_kind::uint8_dec_eq: ins.kind = op::uint8_dec_eq; break;
        case prim_kind::string_decode: ins.kind = op::string_decode; break;
        case prim_kind::string_next: ins.kind = op::string_next; break;
        case prim_kind::string_dec_eq: ins.kind = op::string_eq; break;
        case prim_kind::string_utf8_byte_size: ins.kind = op::string_size; break;
        case prim_kind::uint32_dec_eq: ins.kind = op::uint32_dec_eq; break;
        case prim_kind::uint64_dec_lt: ins.kind = op::uint64_dec_lt; break;
        case prim_kind::uint64_dec_le: ins.kind = op::uint64_dec_le; break;
        case prim_kind::uint64_dec_eq: ins.kind = op::uint64_dec_eq; break;
        case prim_kind::uint64_xor: ins.kind = op::uint64_xor; break;
        case prim_kind::uint64_shift_right: ins.kind = op::uint64_shift_right; break;
        case prim_kind::nat_mul: ins.kind = op::nat_mul; break;
        case prim_kind::usize_land: ins.kind = op::usize_land; break;
        case prim_kind::usize_add: ins.kind = op::usize_add; break;
        case prim_kind::usize_sub: ins.kind = op::usize_sub; break;
        case prim_kind::usize_dec_eq: ins.kind = op::usize_dec_eq; break;
        case prim_kind::usize_dec_lt: ins.kind = op::usize_dec_lt; break;
        case prim_kind::usize_dec_le: ins.kind = op::usize_dec_le; break;
        case prim_kind::nat_add: ins.kind = op::nat_add; break;
        case prim_kind::nat_sub: ins.kind = op::nat_sub; break;
        case prim_kind::nat_dec_eq: ins.kind = op::nat_dec_eq; break;
        case prim_kind::nat_dec_lt: ins.kind = op::nat_dec_lt; break;
        case prim_kind::nat_dec_le: ins.kind = op::nat_dec_le; break;
        case prim_kind::array_size: ins.kind = op::array_size; break;
        case prim_kind::ptr_addr: ins.kind = op::ptr_addr; break;
        case prim_kind::array_usize: ins.kind = op::array_usize; break;
        case prim_kind::array_fget: ins.kind = op::array_fget; break;
        case prim_kind::array_fget_borrowed: ins.kind = op::array_fget_borrowed; break;
        case prim_kind::array_uget: ins.kind = op::array_uget; break;
        case prim_kind::array_uget_borrowed: ins.kind = op::array_uget_borrowed; break;
        default: ins.kind = op::call; break;
        }
    }

    value run(program & code) {
        auto * start = code.code.data();
        auto * pc = start;
        size_t bp = get_frame().m_arg_bp;
        check_system();
        // Only callouts can move the stack, including finalizers triggered by decrements.
        value * r = m_arg_stack.data() + bp;
        while (true) {
            instruction & i = *pc++;
            auto store_bool = [&](uint8_t result) {
                r[i.dst] = result;
                // A comparison always has a continuation. Its next branch may test a different slot.
                if (pc->kind == op::branch) {
                    auto & branch = *pc++;
                    if (static_cast<unsigned>(r[branch.a].m_num) != branch.b) pc = start + branch.dst;
                }
            };
            // Instructions are constructed by the decoder, never loaded from the input IR.
            lean_assert(i.kind < op::end);
            LEAN_ASSUME(i.kind < op::end);
#if defined(__GNUC__) && !defined(_MSC_VER) && !defined(__wasm__)
            // One pointer per opcode avoids decoding a relative jump table entry on each step.
#define LEAN_IR_LABEL(name) &&do_ ## name,
            static void * const dispatch[] = { LEAN_FOR_EACH_IR_OP(LEAN_IR_LABEL) };
#undef LEAN_IR_LABEL
#define LEAN_IR_CASE(name) do_ ## name:
            goto *dispatch[static_cast<unsigned>(i.kind)];
#else
#define LEAN_IR_CASE(name) case op::name:
            switch (i.kind) {
#endif
            LEAN_IR_CASE(sproj64) r[i.dst] = cnstr_get_uint64(r[i.a].m_obj, i.b); continue;
            LEAN_IR_CASE(sproj8) r[i.dst] = cnstr_get_uint8(r[i.a].m_obj, i.b); continue;
            LEAN_IR_CASE(uproj) r[i.dst] = cnstr_get_usize(r[i.a].m_obj, i.b); continue;
            LEAN_IR_CASE(proj_inc) {
                object * field = cnstr_get(r[i.a].m_obj, i.b);
                inc(field);
                r[i.dst] = field;
                continue;
            }
            LEAN_IR_CASE(proj)
                r[i.dst] = cnstr_get(r[i.a].m_obj, i.b);
                // A projection always has a continuation and cannot resize the stack.
                while (pc->kind == op::proj) {
                    r[pc->dst] = cnstr_get(r[pc->a].m_obj, pc->b);
                    ++pc;
                }
                continue;
            LEAN_IR_CASE(ctor_scalar) r[i.dst] = alloc_cnstr(i.a, 0, i.b); continue;
            LEAN_IR_CASE(ctor_0_1) r[i.dst] = lean_mk_ctor_0_1_0(r[i.a].m_obj); continue;
            LEAN_IR_CASE(ctor_1_1) r[i.dst] = lean_mk_ctor_1_1_0(r[i.a].m_obj); continue;
            LEAN_IR_CASE(ctor_0_2) r[i.dst] = lean_mk_ctor_0_2_0(r[i.a].m_obj, r[i.b].m_obj); continue;
            LEAN_IR_CASE(ctor_1_2) r[i.dst] = lean_mk_ctor_1_2_0(r[i.a].m_obj, r[i.b].m_obj); continue;
            LEAN_IR_CASE(inc_one) inc(r[i.a].m_obj); continue;
            LEAN_IR_CASE(dec_one) dec(r[i.a].m_obj); r = m_arg_stack.data() + bp; continue;
            LEAN_IR_CASE(inc) inc(r[i.a].m_obj, i.b); continue;
            LEAN_IR_CASE(dec) {
                object * o = r[i.a].m_obj;
                for (unsigned k = 0; k < i.b; ++k) dec(o);
                r = m_arg_stack.data() + bp;
                continue;
            }
            LEAN_IR_CASE(set)
                cnstr_set(r[i.dst].m_obj, i.b, i.a == UINT32_MAX ? box(0) : r[i.a].m_obj);
                continue;
            LEAN_IR_CASE(set_tag) cnstr_set_tag(r[i.dst].m_obj, i.b); continue;
            LEAN_IR_CASE(uset) cnstr_set_usize(r[i.dst].m_obj, i.b, r[i.a].m_num); continue;
            LEAN_IR_CASE(sset) eval_sset(*i.form); continue;
            LEAN_IR_CASE(del) lean_del_object(r[i.a].m_obj); continue;
            LEAN_IR_CASE(jump) pc = start + i.dst; continue;
            LEAN_IR_CASE(jump_one)
                r[i.a] = r[i.b];
                pc = start + i.dst;
                continue;
            LEAN_IR_CASE(jump_two)
                r[i.a] = r[i.b];
                r[i.second.dst] = r[i.second.src];
                pc = start + i.dst;
                continue;
            LEAN_IR_CASE(jump_args)
                move_slots(code, i, r);
                pc = start + i.dst;
                continue;
            LEAN_IR_CASE(tail_short)
                r[i.a] = r[i.b];
                if (i.second.dst != UINT32_MAX) r[i.second.dst] = r[i.second.src];
                goto restart;
            LEAN_IR_CASE(tail_moves)
                move_slots(code, i, r);
            restart:
                pc = start;
                check_system();
                r = m_arg_stack.data() + bp;
                continue;
            LEAN_IR_CASE(branch) if (static_cast<unsigned>(r[i.a].m_num) != i.b) pc = start + i.dst; continue;
            LEAN_IR_CASE(tag) if (lean_obj_tag(r[i.a].m_obj) != i.b) pc = start + i.dst; continue;
            LEAN_IR_CASE(ret) return r[i.a];
            LEAN_IR_CASE(ret_unit) return box(0);
            LEAN_IR_CASE(unreachable) throw exception("unreachable code");
            LEAN_IR_CASE(expr) {
                auto & b = *i.form;
                auto v = eval_expr(fn_body_vdecl_expr(b), fn_body_vdecl_type(b));
                r = m_arg_stack.data() + bp;
                r[i.dst] = v;
                continue;
            }
            LEAN_IR_CASE(apply)
                resolve(code, i);
                r = m_arg_stack.data() + bp;
                --pc;
                continue;
            LEAN_IR_CASE(invoke) {
                auto & callee = *i.callee;
                size_t top = m_arg_stack.size();
                alloc_slots(callee.m_decl, i.inline_args ? i.inline_args : i.b);
                // Growing the frame may have moved both the source and destination slots.
                value * stack = m_arg_stack.data();
                if (i.inline_args) {
                    stack[top] = stack[bp + i.a];
                    if (i.inline_args >= 2) stack[top+1] = stack[bp + i.b];
                    if (i.inline_args == 3) stack[top+2] = stack[bp + i.third];
                } else {
                    copy_operands(code, i, stack + bp, stack + top);
                }
                push_frame(callee.m_decl, top);
                value v = eval_decl_body(callee.m_decl, &callee);
                pop_frame(v, decl_type(callee.m_decl));
                r = m_arg_stack.data() + bp;
                r[i.dst] = v;
                continue;
            }
            LEAN_IR_CASE(direct_unary) {
                auto & callee = *i.callee;
                auto t = decl_type(callee.m_decl);
                push_frame(callee.m_decl, m_arg_stack.size());
                auto v = invoke_unary(callee.m_native.m_direct, t, r[i.a].m_obj);
                pop_frame(v, t);
                r = m_arg_stack.data() + bp;
                r[i.dst] = v;
                continue;
            }
            LEAN_IR_CASE(direct_pair) {
                auto & callee = *i.callee;
                auto t = decl_type(callee.m_decl);
                push_frame(callee.m_decl, m_arg_stack.size());
                auto v = invoke_pair(callee.m_native.m_direct, t, r[i.a].m_obj, r[i.b].m_obj);
                pop_frame(v, t);
                r = m_arg_stack.data() + bp;
                r[i.dst] = v;
                continue;
            }
            LEAN_IR_CASE(call) {
                auto & e = fn_body_vdecl_expr(*i.form);
                auto v = call_symbol(*i.callee, expr_fap_fun(e), expr_fap_args(e));
                r = m_arg_stack.data() + bp;
                r[i.dst] = v;
                continue;
            }
            LEAN_IR_CASE(owned_literal) inc(i.literal.m_obj); r[i.dst] = i.literal; continue;
            LEAN_IR_CASE(shared) store_bool(!is_exclusive(r[i.a].m_obj)); continue;
            LEAN_IR_CASE(box_small) r[i.dst] = box(r[i.a].m_num); continue;
            LEAN_IR_CASE(constant) r[i.dst] = i.literal; continue;
            LEAN_IR_CASE(tail) {
                if (m_tail_args.size() < i.b) m_tail_args.resize(i.b);
                copy_operands(code, i, r, m_tail_args.data());
                std::copy_n(m_tail_args.data(), i.b, r);
                pc = start;
                check_system();
                r = m_arg_stack.data() + bp;
                continue;
            }
            LEAN_IR_CASE(string_decode) r[i.dst] = lean_string_utf8_get_fast(r[i.a].m_obj, r[i.b].m_obj); continue;
            LEAN_IR_CASE(string_next) r[i.dst] = lean_string_utf8_next_fast(r[i.a].m_obj, r[i.b].m_obj); continue;
            LEAN_IR_CASE(string_eq) store_bool(lean_string_dec_eq(r[i.a].m_obj, r[i.b].m_obj)); continue;
            LEAN_IR_CASE(string_size) r[i.dst] = lean_string_utf8_byte_size(r[i.a].m_obj); continue;
            LEAN_IR_CASE(uint32_dec_eq) store_bool(lean_uint32_dec_eq(r[i.a].m_num, r[i.b].m_num)); continue;
            LEAN_IR_CASE(uint64_dec_lt) store_bool(lean_uint64_dec_lt(r[i.a].m_num, r[i.b].m_num)); continue;
            LEAN_IR_CASE(uint64_dec_le) store_bool(lean_uint64_dec_le(r[i.a].m_num, r[i.b].m_num)); continue;
            LEAN_IR_CASE(uint64_dec_eq) store_bool(lean_uint64_dec_eq(r[i.a].m_num, r[i.b].m_num)); continue;
            LEAN_IR_CASE(uint64_to_usize) r[i.dst] = lean_uint64_to_usize(r[i.a].m_num); continue;
            LEAN_IR_CASE(uint64_xor) r[i.dst] = lean_uint64_xor(r[i.a].m_num, r[i.b].m_num); continue;
            LEAN_IR_CASE(uint64_shift_right) r[i.dst] = lean_uint64_shift_right(r[i.a].m_num, r[i.b].m_num); continue;
            LEAN_IR_CASE(nat_mul) r[i.dst] = lean_nat_mul(r[i.a].m_obj, r[i.b].m_obj); continue;
            LEAN_IR_CASE(usize_land) r[i.dst] = lean_usize_land(r[i.a].m_num, r[i.b].m_num); continue;
            LEAN_IR_CASE(usize_of_nat) r[i.dst] = lean_usize_of_nat(r[i.a].m_obj); continue;
            LEAN_IR_CASE(usize_to_nat) r[i.dst] = lean_usize_to_nat(r[i.a].m_num); continue;
            LEAN_IR_CASE(array_uset) {
                auto * args = code.operands.data() + i.a;
                auto v = lean_array_uset(r[args[1]].m_obj, r[args[2]].m_num, r[args[3]].m_obj);
                r = m_arg_stack.data() + bp;
                r[i.dst] = v;
                continue;
            }
            LEAN_IR_CASE(string_memcmp) {
                auto * args = code.operands.data() + i.a;
                r[i.dst] = lean_string_memcmp(r[args[0]].m_obj, r[args[1]].m_obj, r[args[2]].m_obj,
                                              r[args[3]].m_obj, r[args[4]].m_obj);
                continue;
            }
            LEAN_IR_CASE(usize_add) r[i.dst] = lean_usize_add(r[i.a].m_num, r[i.b].m_num); continue;
            LEAN_IR_CASE(usize_sub) r[i.dst] = lean_usize_sub(r[i.a].m_num, r[i.b].m_num); continue;
            LEAN_IR_CASE(usize_dec_eq) store_bool(lean_usize_dec_eq(r[i.a].m_num, r[i.b].m_num)); continue;
            LEAN_IR_CASE(usize_dec_lt) store_bool(lean_usize_dec_lt(r[i.a].m_num, r[i.b].m_num)); continue;
            LEAN_IR_CASE(usize_dec_le) store_bool(lean_usize_dec_le(r[i.a].m_num, r[i.b].m_num)); continue;
            LEAN_IR_CASE(name_eq) store_bool(lean_name_eq(r[i.a].m_obj, r[i.b].m_obj)); continue;
            LEAN_IR_CASE(uint8_dec_eq) store_bool(lean_uint8_dec_eq(r[i.a].m_num, r[i.b].m_num)); continue;
            LEAN_IR_CASE(array_fget) r[i.dst] = lean_array_fget(r[i.a].m_obj, r[i.b].m_obj); continue;
            LEAN_IR_CASE(array_fget_borrowed) r[i.dst] = lean_array_fget_borrowed(r[i.a].m_obj, r[i.b].m_obj); continue;
            LEAN_IR_CASE(array_uget) r[i.dst] = lean_array_uget(r[i.a].m_obj, r[i.b].m_num); continue;
            LEAN_IR_CASE(array_uget_borrowed) r[i.dst] = lean_array_uget_borrowed(r[i.a].m_obj, r[i.b].m_num); continue;
            LEAN_IR_CASE(ref_get) r[i.dst] = lean_st_ref_get_inline(r[i.a].m_obj); continue;
            LEAN_IR_CASE(array_size) r[i.dst] = lean_array_get_size(r[i.b].m_obj); continue;
            LEAN_IR_CASE(ptr_addr) r[i.dst] = lean_ptr_addr(r[i.b].m_obj); continue;
            LEAN_IR_CASE(array_usize) r[i.dst] = lean_array_size(r[i.b].m_obj); continue;
            LEAN_IR_CASE(nat_add) r[i.dst] = lean_nat_add(r[i.a].m_obj, r[i.b].m_obj); continue;
            LEAN_IR_CASE(nat_sub) r[i.dst] = lean_nat_sub(r[i.a].m_obj, r[i.b].m_obj); continue;
            LEAN_IR_CASE(nat_dec_eq) store_bool(lean_nat_dec_eq(r[i.a].m_obj, r[i.b].m_obj)); continue;
            LEAN_IR_CASE(nat_dec_lt) store_bool(lean_nat_dec_lt(r[i.a].m_obj, r[i.b].m_obj)); continue;
            LEAN_IR_CASE(nat_dec_le) store_bool(lean_nat_dec_le(r[i.a].m_obj, r[i.b].m_obj)); continue;
#if !(defined(__GNUC__) && !defined(_MSC_VER) && !defined(__wasm__))
            default: lean_unreachable();
            }
#endif
#undef LEAN_IR_CASE
#undef LEAN_FOR_EACH_IR_OP
        }
    }

    program * get_program(symbol_cache_entry const * entry) {
        if (!entry) return nullptr;
        if (entry->warmup && --entry->warmup == 0)
            entry->code = decode(entry->m_decl);
        return entry->code.get();
    }

    value eval_body(fn_body const & b0, symbol_cache_entry const * entry) {
        check_system();

        // make reference reassignable...
        std::reference_wrapper<fn_body const> b(b0);
        while (true) {
            DEBUG_CODE(lean_trace(*g_interpreter_step,
                                  tout() << std::string(m_call_stack.size(), ' ') << format_fn_body_head(b) << "\n";);)
            switch (fn_body_tag(b)) {
                case fn_body_kind::VDecl: { // variable declaration
                    expr const & e = fn_body_vdecl_expr(b);
                    fn_body const & cont = fn_body_vdecl_cont(b);
                    // tail recursion?
                    bool returns_result = fn_body_tag(cont) == fn_body_kind::Ret &&
                        !arg_is_irrelevant(fn_body_ret_arg(cont)) &&
                        arg_var_id(fn_body_ret_arg(cont)) == fn_body_vdecl_var(b);
                    if (returns_result && expr_tag(e) == expr_kind::FAp && expr_fap_fun(e) == get_frame().m_fn) {
                        move_tail_args(expr_fap_args(e));
                        b = b0;
#ifndef LEAN_DEBUG
                        if (auto * code = get_program(entry)) return run(*code);
#endif
                        check_system();
                        break;
                    }
#ifndef LEAN_DEBUG
                    if (returns_result) return eval_expr(e, fn_body_vdecl_type(b));
#endif
                    value v = eval_expr(e, fn_body_vdecl_type(b));
                    // NOTE: `var` must be called *after* `eval_expr` because the stack may get resized and invalidate
                    // the pointer
                    var(fn_body_vdecl_var(b)) = v;
                    DEBUG_CODE(lean_trace(*g_interpreter_step,
                                          tout() << std::string(m_call_stack.size(), ' ') << "=> x_";
                                          tout() << fn_body_vdecl_var(b).get_small_value() << " = ";
                                          print_value(tout(), var(fn_body_vdecl_var(b)), fn_body_vdecl_type(b));
                                          tout() << "\n";);)
                    b = fn_body_vdecl_cont(b);
                    break;
                }
                case fn_body_kind::JDecl: { // join-point declaration; store in stack slot just like variables
                    get_jp(fn_body_jdecl_id(b)) = &b.get();
                    b = fn_body_jdecl_cont(b);
                    break;
                }
                case fn_body_kind::Set: { // set boxed field of unique reference
                    object * o = var(fn_body_set_var(b)).m_obj;
                    lean_assert(is_exclusive(o));
                    cnstr_set(o, fn_body_set_idx(b).get_small_value(), eval_arg(fn_body_set_arg(b)).m_obj);
                    b = fn_body_set_cont(b);
                    break;
                }
                case fn_body_kind::SetTag: { // set constructor tag of unique reference
                    object * o = var(fn_body_set_tag_var(b)).m_obj;
                    lean_assert(is_exclusive(o));
                    cnstr_set_tag(o, fn_body_set_tag_cidx(b).get_small_value());
                    b = fn_body_set_tag_cont(b);
                    break;
                }
                case fn_body_kind::USet: { // set USize field of unique reference
                    object * o = var(fn_body_uset_target(b)).m_obj;
                    lean_assert(is_exclusive(o));
                    cnstr_set_usize(o, fn_body_uset_idx(b).get_small_value(), var(fn_body_uset_source(b)).m_num);
                    b = fn_body_uset_cont(b);
                    break;
                }
                case fn_body_kind::SSet: { // set other unboxed field of unique reference
                    eval_sset(b);
                    b = fn_body_sset_cont(b);
                    break;
                }
                case fn_body_kind::Inc: // increment reference counter
                    inc(var(fn_body_inc_var(b)).m_obj, fn_body_inc_val(b).get_small_value());
                    b = fn_body_inc_cont(b);
                    break;
                case fn_body_kind::Dec: { // decrement reference counter
                    size_t n = fn_body_dec_val(b).get_small_value();
                    for (size_t i = 0; i < n; i++) {
                        dec(var(fn_body_dec_var(b)).m_obj);
                    }
                    b = fn_body_dec_cont(b);
                    break;
                }
                case fn_body_kind::Del: // delete object of unique reference
                    lean_del_object(var(fn_body_del_var(b)).m_obj);
                    b = fn_body_del_cont(b);
                    break;
                case fn_body_kind::Case: { // branch according to constructor tag
                    array_ref<alt_core> const & alts = fn_body_case_alts(b);
                    unsigned tag;
                    value v = var(fn_body_case_var(b));
                    if (type_is_scalar(fn_body_case_var_type(b))) {
                        tag = v.m_num;
                    } else {
                        tag = lean_obj_tag(v.m_obj);
                    }
                    b = case_cont(alts, tag);
                    break;
                }
                case fn_body_kind::Ret:
                    return eval_arg(fn_body_ret_arg(b));
                case fn_body_kind::Jmp: { // jump to join-point
                    fn_body const & jp = *get_jp(fn_body_jmp_jp(b));
                    lean_assert(fn_body_jdecl_params(jp).size() == fn_body_jmp_args(b).size());
                    for (size_t i = 0; i < fn_body_jdecl_params(jp).size(); i++) {
                        var(param_var(fn_body_jdecl_params(jp)[i])) = eval_arg(fn_body_jmp_args(b)[i]);
                    }
                    b = fn_body_jdecl_body(jp);
                    break;
                }
                case fn_body_kind::Unreachable:
                    throw exception("unreachable code");
            }
        }
    }

    void alloc_slots(decl const & d, size_t nargs) {
        // A dummy extern declaration may have parameters but a zero maxVar.
        size_t top = m_arg_stack.size() + std::max(nargs, decl_max_var(d).get_small_value());
        m_arg_stack.resize(top);
    }

    /** \brief Call the body of `d`, assuming that its slots and frame have been pushed. */
    value eval_decl_body(decl const & d, symbol_cache_entry const * entry = nullptr) {
#ifndef LEAN_DEBUG
        // Decoded jumps use instruction offsets and never access the join point stack.
        if (auto * code = get_program(entry)) return run(*code);
#endif
        fn_body const & b = decl_fun_body(d);
        lean_assert(m_arg_stack.size() >= get_frame().m_arg_bp + decl_max_var(d).get_small_value());
        m_jp_stack.resize(get_frame().m_jp_bp + decl_max_jp(d).get_small_value());
        return eval_body(b, entry);
    }

    // specify argument base pointer explicitly because we've usually already pushed some function arguments
    void push_frame(decl const & d, size_t arg_bp) {
        DEBUG_CODE({
            lean_trace(*g_interpreter_call,
                       tout() << std::string(m_call_stack.size(), ' ')
                              << decl_fun_id(d);
                       for (size_t i = arg_bp; i < m_arg_stack.size() && i - arg_bp < decl_params(d).size(); i++) {
                           tout() << " "; print_value(tout(), m_arg_stack[i], param_type(decl_params(d)[i - arg_bp]));
                       }
                       tout() << "\n";);
        });
        m_call_stack.emplace_back(decl_fun_id(d), arg_bp, m_jp_stack.size());
    }

    void pop_frame(value DEBUG_CODE(r), type DEBUG_CODE(t)) {
        m_arg_stack.shrink(get_frame().m_arg_bp);
        m_jp_stack.shrink(get_frame().m_jp_bp);
        m_call_stack.pop_back();
        DEBUG_CODE({
            lean_trace(*g_interpreter_call,
                       tout() << std::string(m_call_stack.size(), ' ')
                              << "=> ";
                       print_value(tout(), r, t);
                       tout() << "\n";);
       });
    }

    /** \brief Return cached lookup result for given unmangled function name in the current binary. */
    /* `mod` is the name of the module declaring `fn` if known, else the anonymous name. */
    const symbol_cache_entry& lookup_symbol(name const & fn, b_obj_arg mod = box(0)) {
        lean_object * k = fn.raw();
        if (lean_is_scalar(k) || !lean_is_persistent(k))
            return lookup_symbol_core(fn, mod);
        if (!m_symbol_ptr_cache)
            m_symbol_ptr_cache = std::make_unique<symbol_ptr_cache_entry[]>(symbol_ptr_cache_size);
        symbol_ptr_cache_entry & c = m_symbol_ptr_cache[(reinterpret_cast<size_t>(k) >> 4) & (symbol_ptr_cache_size - 1)];
        if (c.m_key == k)
            return *c.m_val;
        symbol_cache_entry const & e = lookup_symbol_core(fn, mod);
        c.m_key = k;
        c.m_val = &e;
        return e;
    }

    static bool has_direct_signature(decl const & d) {
        auto const & ps = decl_params(d);
        type result = decl_type(d);
        if (ps.size() == 0 || ps.size() > LEAN_CLOSURE_MAX_ARGS || result == type::Void)
            return false;
        if (type_is_scalar(result) &&
            !(ps.size() == 1 && (result == type::UInt8 || result == type::UInt32 || result == type::UInt64)) &&
            !(ps.size() == 2 && (result == type::UInt8 || result == type::UInt32)))
            return false;
        for (size_t i = 0; i < ps.size(); i++) {
            type t = param_type(ps[i]);
            if (type_is_scalar(t) || t == type::Void) return false;
        }
        return true;
    }

    const symbol_cache_entry& lookup_symbol_core(name const & fn, b_obj_arg mod) {
        auto e = m_symbol_cache.find(fn);
        if (e != m_symbol_cache.end()) {
            return e->second;
        }
        // Both the thread-local and global symbol caches can be warmed by other tasks.
        scope_restore_num_heartbeats restore;
        std::shared_lock<std::shared_mutex> lock(*g_native_symbol_cache_mutex);
        auto ne = g_native_symbol_cache->find(fn);
        if (ne != g_native_symbol_cache->end()) {
            std::pair<decl, decl_mod> d = get_decl(fn, mod);
            symbol_cache_entry e_new { d.first, d.second, ne->second };
            return m_symbol_cache.emplace(fn, std::move(e_new)).first->second;
        }
        lock.unlock();
        std::unique_lock<std::shared_mutex> unique_lock(*g_native_symbol_cache_mutex);
        ne = g_native_symbol_cache->find(fn);
        if (ne != g_native_symbol_cache->end()) {
            std::pair<decl, decl_mod> d = get_decl(fn, mod);
            symbol_cache_entry e_new { d.first, d.second, ne->second };
            return m_symbol_cache.emplace(fn, std::move(e_new)).first->second;
        }
        std::pair<decl, decl_mod> d = get_decl(fn, mod);
        symbol_cache_entry e_new { d.first, d.second, {nullptr, false} };
        if (decl_tag(e_new.m_decl) == decl_kind::Extern)
            e_new.m_native.m_prim = find_prim(fn);
        bool is_extern = decl_tag(e_new.m_decl) == decl_kind::Extern;
        if ((m_prefer_native || is_extern || has_init_attribute(m_env, e_new.m_mod, fn)) &&
            (is_extern || !is_from_non_native_module(e_new.m_mod))) {
            string_ref mangled = get_symbol_stem(m_env, e_new.m_mod, fn);
            string_ref boxed_mangled = mk_mangled_boxed_name(mangled);
            // check for boxed version first
            if (void *p_boxed = lookup_symbol_in_cur_exe(boxed_mangled.data())) {
                e_new.m_native.m_addr = p_boxed;
                e_new.m_native.m_boxed = true;
                // Extern functions may also omit erased parameters from their C signature.
                if (!is_extern && has_direct_signature(e_new.m_decl) &&
                    !get_export_name_for(m_env, e_new.m_mod, fn))
                    e_new.m_native.m_direct = lookup_symbol_in_cur_exe(mangled.data());
            } else {
                // `@[export]` affects only the unboxed symbol name
                if (optional<name> n = get_export_name_for(m_env, e_new.m_mod, fn)) {
                    mangled = n->get_string();
                }
                if (void *p = lookup_symbol_in_cur_exe(mangled.data())) {
                    // if there is no boxed version, there are no unboxed parameters, so use default version
                    e_new.m_native.m_addr = p;
                    if (!is_extern && has_direct_signature(e_new.m_decl))
                        e_new.m_native.m_direct = p;
                }
            }
        }
        // The name itself may live in a compacted region of the environment.
        if (m_caches->m_can_retain)
            g_native_symbol_cache->insert({ fn, e_new.m_native });
        return m_symbol_cache.emplace(fn, std::move(e_new)).first->second;
    }

    /** \brief Whether `mod` is an imported module without native code. Requires `g_native_symbol_cache_mutex`. */
    bool is_from_non_native_module(decl_mod mod) {
        if (mod == 0 || g_non_native_modules->empty())
            return false;
        name mod_name(lean_ir_get_module_name_at(m_env.raw(), box(mod)));
        return !mod_name.is_anonymous() && g_non_native_modules->find(mod_name) != g_non_native_modules->end();
    }

    /** \brief Retrieve Lean declaration and its module from elab_environment. */
    std::pair<decl, decl_mod> get_decl(name const & fn, b_obj_arg mod = box(0)) {
        option_ref<object_ref> r = find_ir_decl(m_env, mod, fn);
        if (!r) {
            if (lean_is_meta_restricted())
                throw exception(sstream() << "(interpreter) unknown declaration '" << fn << "'; note that code generation is disabled by `meta.restrict`");
            throw exception(sstream() << "(interpreter) unknown declaration '" << fn << "'");
        }
        object_ref p = r.get().value();
        return { cnstr_get_ref_t<decl>(p, 0), unbox(cnstr_get(p.raw(), 1)) };
    }

    /** \brief Evaluate nullary function ("constant"). */
    value load(name const & fn, b_obj_arg mod, type t) {
        auto cached_entry = m_constant_cache.find(fn);
        if (cached_entry != m_constant_cache.end()) {
            auto cached = cached_entry->second;
            return cached.m_val;
        }
        auto o_entry = g_init_globals->find(fn);
        if (o_entry != g_init_globals->end()) {
            // persistent, so no `inc` needed
            auto o = o_entry->second;
            return type_is_scalar(t) ? unbox_t(o, t) : o;
        }

        const symbol_cache_entry& e = lookup_symbol(fn, mod);
        if (e.m_native.m_addr) {
            // we can assume that all native code has been initialized (see e.g. `evalConst`)

            // constants do not have boxed wrappers, but we'll survive
            switch (t) {
                case type::Float: return value::from_float(*static_cast<double *>(e.m_native.m_addr));
                case type::Float32: return value::from_float32(*static_cast<float *>(e.m_native.m_addr));
                case type::UInt8: return *static_cast<uint8 *>(e.m_native.m_addr);
                case type::UInt16: return *static_cast<uint16 *>(e.m_native.m_addr);
                case type::UInt32: return *static_cast<uint32 *>(e.m_native.m_addr);
                case type::UInt64: return *static_cast<uint64 *>(e.m_native.m_addr);
                case type::USize: return *static_cast<size_t *>(e.m_native.m_addr);
                case type::Object:
                case type::Tagged:
                case type::TObject:
                case type::Irrelevant:
                case type::Void:
                    return *static_cast<object **>(e.m_native.m_addr);
                case type::Struct:
                case type::Union:
                    throw exception("not implemented yet");
            }
        }

        /*
        Suppose tasks A and B both read the interpreted constant `def xs := List.range 10000`.
        If A runs first on a worker with an empty cache, it allocates 10000 list cells. If B
        runs first on that worker and A reuses its cache, A allocates none. Charging A for
        building the list could make it exceed `maxHeartbeats` depending on task scheduling.

        Restore the caller's heartbeat count after we initialize and cache the constant.
        Allocations made by the caller, e.g. when mapping a function over `xs`, still count.
        */
        scope_restore_num_heartbeats restore;
        // no native code, so might be part of the current module
        if (get_regular_init_fn_name_for(m_env, e.m_mod, fn)) {
            // We don't know whether `[init]` decls can be re-executed, so let's not.
            throw exception(sstream() << "cannot evaluate `[init]` declaration '" << fn << "' in the same module");
        }
        // `Unreachable` can be from `mkDummyExternDecl`, which may mean that we failed to run the
        // initializer, suggesting some incorrect `meta` phase setup. Let's make sure we give a
        // better signal than a segfault in that case.
        if (fn_body_tag(decl_fun_body(e.m_decl)) == fn_body_kind::Unreachable)
            throw exception(sstream() << "interpreter: cannot evaluate '" << fn
                << "', its IR body is unreachable (likely a dummy extern from incorrect `meta` phase setup)");
        size_t arg_bp = m_arg_stack.size();
        alloc_slots(e.m_decl, 0);
        push_frame(e.m_decl, arg_bp);
        value r = eval_decl_body(e.m_decl, &e);
        pop_frame(r, t);
        m_constant_cache.insert({ fn, constant_cache_entry { type_is_scalar(t), r } });
        return r;
    }

    /* Evaluates primitive `k` as its native implementation does, respecting the IR borrow flags of
       its parameters: see `Array.uget [◾, &obj, usize, ◾] tobj` etc. */
    value eval_prim(prim_kind k, array_ref<arg> const & args) {
        auto n = [&](size_t i) { return eval_arg(args[i]).m_num; };
        auto obj = [&](size_t i) { return eval_arg(args[i]).m_obj; };
        switch (k) {
        case prim_kind::usize_add: return lean_usize_add(n(0), n(1));
        case prim_kind::usize_sub: return lean_usize_sub(n(0), n(1));
        case prim_kind::usize_mul: return lean_usize_mul(n(0), n(1));
        case prim_kind::usize_div: return lean_usize_div(n(0), n(1));
        case prim_kind::usize_mod: return lean_usize_mod(n(0), n(1));
        case prim_kind::usize_land: return lean_usize_land(n(0), n(1));
        case prim_kind::usize_lor: return lean_usize_lor(n(0), n(1));
        case prim_kind::usize_xor: return lean_usize_xor(n(0), n(1));
        case prim_kind::usize_shift_left: return lean_usize_shift_left(n(0), n(1));
        case prim_kind::usize_shift_right: return lean_usize_shift_right(n(0), n(1));
        case prim_kind::usize_dec_eq: return lean_usize_dec_eq(n(0), n(1));
        case prim_kind::usize_dec_lt: return lean_usize_dec_lt(n(0), n(1));
        case prim_kind::usize_dec_le: return lean_usize_dec_le(n(0), n(1));
        case prim_kind::usize_of_nat: return lean_usize_of_nat(obj(0));
        case prim_kind::usize_to_nat: return lean_usize_to_nat(n(0));
        case prim_kind::usize_to_uint64: return lean_usize_to_uint64(n(0));
        case prim_kind::uint64_add: return lean_uint64_add(n(0), n(1));
        case prim_kind::uint64_sub: return lean_uint64_sub(n(0), n(1));
        case prim_kind::uint64_mul: return lean_uint64_mul(n(0), n(1));
        case prim_kind::uint64_div: return lean_uint64_div(n(0), n(1));
        case prim_kind::uint64_mod: return lean_uint64_mod(n(0), n(1));
        case prim_kind::uint64_land: return lean_uint64_land(n(0), n(1));
        case prim_kind::uint64_lor: return lean_uint64_lor(n(0), n(1));
        case prim_kind::uint64_xor: return lean_uint64_xor(n(0), n(1));
        case prim_kind::uint64_shift_left: return lean_uint64_shift_left(n(0), n(1));
        case prim_kind::uint64_shift_right: return lean_uint64_shift_right(n(0), n(1));
        case prim_kind::uint64_dec_eq: return lean_uint64_dec_eq(n(0), n(1));
        case prim_kind::uint64_dec_lt: return lean_uint64_dec_lt(n(0), n(1));
        case prim_kind::uint64_dec_le: return lean_uint64_dec_le(n(0), n(1));
        case prim_kind::uint64_to_usize: return lean_uint64_to_usize(n(0));
        case prim_kind::array_uget: return lean_array_uget(obj(1), n(2));
        case prim_kind::array_uget_borrowed:
            return const_cast<object *>(lean_array_uget_borrowed(obj(1), n(2)));
        case prim_kind::array_uset: return lean_array_uset(obj(1), n(2), obj(3));
        case prim_kind::ptr_addr: return lean_ptr_addr(obj(1));
        case prim_kind::array_usize: return lean_array_size(obj(1));
        case prim_kind::ref_get: return lean_st_ref_get_inline(obj(2));
        case prim_kind::array_size: return lean_array_get_size(obj(1));
        case prim_kind::array_ensure_exclusive:
            return lean_ensure_exclusive_array(obj(1));
        case prim_kind::array_set_exclusive_no_dec:
            return lean_array_fset_exclusive_no_dec(obj(1), obj(2), obj(3));
        case prim_kind::array_uset_exclusive_no_dec:
            return lean_array_uset_exclusive_no_dec(obj(1), n(2), obj(3));
        case prim_kind::nat_add: return lean_nat_add(obj(0), obj(1));
        case prim_kind::nat_sub: return lean_nat_sub(obj(0), obj(1));
        case prim_kind::nat_mul: return lean_nat_mul(obj(0), obj(1));
        case prim_kind::nat_dec_lt: return lean_nat_dec_lt(obj(0), obj(1));
        case prim_kind::nat_dec_le: return lean_nat_dec_le(obj(0), obj(1));
        case prim_kind::nat_dec_eq: return lean_nat_dec_eq(obj(0), obj(1));
        case prim_kind::nat_div: return lean_nat_div(obj(0), obj(1));
        case prim_kind::nat_mod: return lean_nat_mod(obj(0), obj(1));
        case prim_kind::string_decode: return lean_string_utf8_get_fast(obj(0), obj(1));
        case prim_kind::string_next: return lean_string_utf8_next_fast(obj(0), obj(1));
        case prim_kind::string_dec_eq: return lean_string_dec_eq(obj(0), obj(1));
        case prim_kind::string_utf8_byte_size: return lean_string_utf8_byte_size(obj(0));
        case prim_kind::uint32_dec_eq: return lean_uint32_dec_eq(n(0), n(1));
        case prim_kind::array_fget: return lean_array_fget(obj(1), obj(2));
        case prim_kind::array_fget_borrowed: return lean_array_fget_borrowed(obj(1), obj(2));
        case prim_kind::array_get: return lean_array_get(obj(1), obj(2), obj(3));
        case prim_kind::array_get_borrowed: return lean_array_get_borrowed(obj(1), obj(2), obj(3));
        case prim_kind::name_eq: return lean_name_eq(obj(0), obj(1));
        case prim_kind::string_memcmp: return lean_string_memcmp(obj(0), obj(1), obj(2), obj(3), obj(4));
        case prim_kind::uint8_dec_eq: return lean_uint8_dec_eq(n(0), n(1));
        case prim_kind::none: break;
        }
        lean_unreachable();
    }

    value call(name const & fn, b_obj_arg mod, array_ref<arg> const & args) {
        return call_symbol(lookup_symbol(fn, mod), fn, args);
    }

    // The unboxed symbol uses the declared return type even on all-object inputs.
    static value invoke_unary(void * fn, type t, object * x) {
        if (t == type::UInt8)
            return reinterpret_cast<uint8_t (*)(object *)>(fn)(x);
        if (t == type::UInt32)
            return reinterpret_cast<uint32_t (*)(object *)>(fn)(x);
        if (t == type::UInt64)
            return reinterpret_cast<uint64_t (*)(object *)>(fn)(x);
        return reinterpret_cast<object * (*)(object *)>(fn)(x);
    }

    static value invoke_pair(void * fn, type t, object * x, object * y) {
        if (t == type::UInt8)
            return reinterpret_cast<uint8_t (*)(object *, object *)>(fn)(x, y);
        if (t == type::UInt32)
            return reinterpret_cast<uint32_t (*)(object *, object *)>(fn)(x, y);
        return reinterpret_cast<object * (*)(object *, object *)>(fn)(x, y);
    }

    value call_symbol(symbol_cache_entry const & e, name const & fn, array_ref<arg> const & args) {
        size_t old_size = m_arg_stack.size();
        value r;
        if (e.m_native.m_prim != prim_kind::none)
            return eval_prim(e.m_native.m_prim, args);
        type t = decl_type(e.m_decl);
        if (e.m_native.m_direct && args.size() == 1) {
            object * x = eval_arg(args[0]).m_obj;
            push_frame(e.m_decl, old_size);
            r = invoke_unary(e.m_native.m_direct, t, x);
        } else if (e.m_native.m_direct && args.size() == 2) {
            value * base = slots();
            object * x = eval_arg(args[0], base).m_obj;
            object * y = eval_arg(args[1], base).m_obj;
            push_frame(e.m_decl, old_size);
            r = invoke_pair(e.m_native.m_direct, t, x, y);
        } else if (e.m_native.m_direct) {
            lean_assert(args.size() == decl_params(e.m_decl).size());
            object ** argv = static_cast<object **>(LEAN_ALLOCA(args.size() * sizeof(object *))); // NOLINT
            for (size_t i = 0; i < args.size(); i++)
                argv[i] = eval_arg(args[i]).m_obj;
            push_frame(e.m_decl, old_size);
            r = curry(e.m_native.m_direct, args.size(), argv);
        } else if (e.m_native.m_addr) {
            object ** args2 = static_cast<object **>(LEAN_ALLOCA(args.size() * sizeof(object *))); // NOLINT
            for (size_t i = 0; i < args.size(); i++) {
                type t = param_type(decl_params(e.m_decl)[i]);
                args2[i] = box_t(eval_arg(args[i]), t);
                if (e.m_native.m_boxed && param_borrow(decl_params(e.m_decl)[i])) {
                    // NOTE: If we chose the boxed version where the IR chose the unboxed one, we need to manually increment
                    // originally borrowed parameters because the wrapper will decrement these after the call.
                    // Basically the wrapper is more homogeneous (removing both unboxed and borrowed parameters) than we
                    // would need in this instance.
                    // A scalar parameter would break this: `box_t` allocates a box that this call alone owns and the
                    // wrapper's decrement frees. `Lean.IR.ToIR.lowerParam` establishes that such a parameter is owned.
                    lean_assert(!type_is_scalar(t));
                    inc(args2[i]);
                }
            }
            push_frame(e.m_decl, old_size);
            lean_assert(!type_is_scalar(t) || e.m_native.m_boxed);
            object * o = curry(e.m_native.m_addr, args.size(), args2);
            if (type_is_scalar(t)) {
                // NOTE: this unboxing does not exist in the IR, so we should manually consume `o`
                r = unbox_t(o, t);
                lean_dec(o);
            } else {
                r = o;
            }
        } else {
            if (decl_tag(e.m_decl) == decl_kind::Extern) {
                string_ref mangled = get_symbol_stem(m_env, e.m_mod, fn);
                string_ref boxed_mangled = mk_mangled_boxed_name(mangled);
                throw exception(sstream() << "Could not find native implementation of external declaration '" << fn
                                          << "' (symbols '" << boxed_mangled.data() << "' or '" << mangled.data() << "').\n"
                                          << "For declarations from `Init`, `Std`, or `Lean`, you need to set `supportInterpreter := true` "
                                          << "in the relevant `lean_exe` statement in your `lakefile.lean`.");
            }
            // evaluate args in old stack frame
            alloc_slots(e.m_decl, args.size());
            eval_args(args, slots(), m_arg_stack.data() + old_size);
            push_frame(e.m_decl, old_size);
            r = eval_decl_body(e.m_decl, &e);
        }
        pop_frame(r, t);
        return r;
    }

    // closure stub
    object * stub_m(object ** args) {
        decl d(args[2]);
        size_t old_size = m_arg_stack.size();
        alloc_slots(d, decl_params(d).size());
        for (size_t i = 0; i < decl_params(d).size(); i++) {
            m_arg_stack[old_size + i] = args[3 + i];
        }
        push_frame(d, old_size);
        object * r = eval_decl_body(d).m_obj;
        pop_frame(r, type::TObject);
        return r;
    }

    // static closure stub
    static object * stub_m_aux(object ** args) {
        elab_environment env(args[0]);
        options opts(args[1]);
        return with_interpreter<object *>(env, opts, decl_fun_id(TO_REF(decl, args[2])), [&](interpreter & interp) {
            return interp.stub_m(args);
        });
    }

    // python3 -c 'for i in range(1,17): print(f"    static object * stub_{i}_aux(" + ", ".join([f"object * x_{j}" for j in range(1,i+1)]) + ") { object * args[] = { " + ", ".join([f"x_{j}" for j in range(1,i+1)]) + " }; return interpreter::stub_m_aux(args); }")'
    static object * stub_1_aux(object * x_1) { object * args[] = { x_1 }; return interpreter::stub_m_aux(args); }
    static object * stub_2_aux(object * x_1, object * x_2) { object * args[] = { x_1, x_2 }; return interpreter::stub_m_aux(args); }
    static object * stub_3_aux(object * x_1, object * x_2, object * x_3) { object * args[] = { x_1, x_2, x_3 }; return interpreter::stub_m_aux(args); }
    static object * stub_4_aux(object * x_1, object * x_2, object * x_3, object * x_4) { object * args[] = { x_1, x_2, x_3, x_4 }; return interpreter::stub_m_aux(args); }
    static object * stub_5_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5) { object * args[] = { x_1, x_2, x_3, x_4, x_5 }; return interpreter::stub_m_aux(args); }
    static object * stub_6_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6 }; return interpreter::stub_m_aux(args); }
    static object * stub_7_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6, object * x_7) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6, x_7 }; return interpreter::stub_m_aux(args); }
    static object * stub_8_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6, object * x_7, object * x_8) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8 }; return interpreter::stub_m_aux(args); }
    static object * stub_9_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6, object * x_7, object * x_8, object * x_9) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9 }; return interpreter::stub_m_aux(args); }
    static object * stub_10_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6, object * x_7, object * x_8, object * x_9, object * x_10) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9, x_10 }; return interpreter::stub_m_aux(args); }
    static object * stub_11_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6, object * x_7, object * x_8, object * x_9, object * x_10, object * x_11) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9, x_10, x_11 }; return interpreter::stub_m_aux(args); }
    static object * stub_12_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6, object * x_7, object * x_8, object * x_9, object * x_10, object * x_11, object * x_12) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9, x_10, x_11, x_12 }; return interpreter::stub_m_aux(args); }
    static object * stub_13_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6, object * x_7, object * x_8, object * x_9, object * x_10, object * x_11, object * x_12, object * x_13) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9, x_10, x_11, x_12, x_13 }; return interpreter::stub_m_aux(args); }
    static object * stub_14_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6, object * x_7, object * x_8, object * x_9, object * x_10, object * x_11, object * x_12, object * x_13, object * x_14) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9, x_10, x_11, x_12, x_13, x_14 }; return interpreter::stub_m_aux(args); }
    static object * stub_15_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6, object * x_7, object * x_8, object * x_9, object * x_10, object * x_11, object * x_12, object * x_13, object * x_14, object * x_15) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9, x_10, x_11, x_12, x_13, x_14, x_15 }; return interpreter::stub_m_aux(args); }
    static object * stub_16_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6, object * x_7, object * x_8, object * x_9, object * x_10, object * x_11, object * x_12, object * x_13, object * x_14, object * x_15, object * x_16) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9, x_10, x_11, x_12, x_13, x_14, x_15, x_16 }; return interpreter::stub_m_aux(args); }

    void * get_stub(unsigned params) {
        switch (params) {
            case 0: lean_unreachable();
            case 1: return reinterpret_cast<void *>(stub_1_aux);
            case 2: return reinterpret_cast<void *>(stub_2_aux);
            case 3: return reinterpret_cast<void *>(stub_3_aux);
            case 4: return reinterpret_cast<void *>(stub_4_aux);
            case 5: return reinterpret_cast<void *>(stub_5_aux);
            case 6: return reinterpret_cast<void *>(stub_6_aux);
            case 7: return reinterpret_cast<void *>(stub_7_aux);
            case 8: return reinterpret_cast<void *>(stub_8_aux);
            case 9: return reinterpret_cast<void *>(stub_9_aux);
            case 10: return reinterpret_cast<void *>(stub_10_aux);
            case 11: return reinterpret_cast<void *>(stub_11_aux);
            case 12: return reinterpret_cast<void *>(stub_12_aux);
            case 13: return reinterpret_cast<void *>(stub_13_aux);
            case 14: return reinterpret_cast<void *>(stub_14_aux);
            case 15: return reinterpret_cast<void *>(stub_15_aux);
            case 16: return reinterpret_cast<void *>(stub_16_aux);
            default: return reinterpret_cast<void *>(stub_m_aux);
        }
    }
public:
    explicit interpreter(elab_environment const & env, options const & opts) : m_env(env), m_opts(opts),
        m_prefer_native(opts.get_bool(*g_interpreter_prefer_native, LEAN_DEFAULT_INTERPRETER_PREFER_NATIVE)),
        m_caches(take_caches(env.raw(), m_prefer_native)), m_constant_cache(m_caches->m_constant_cache),
        m_symbol_cache(m_caches->m_symbol_cache), m_symbol_ptr_cache(m_caches->m_symbol_ptr_cache) {}

    interpreter(interpreter const &) = delete;

    ~interpreter() {
        if (m_caches->m_can_retain) leave_caches(m_caches.release());
    }

    /** A variant of `call` designed for external uses.
     *  * takes (owned) `object *`s instead of `arg`s.
     *  * supports under- and over-application.
     *  * supports "calling" (evaluating) nullary constants. */
    object * call_boxed(name const & fn, unsigned n, object ** args, b_obj_arg mod = box(0)) {
        const symbol_cache_entry& e = lookup_symbol(fn, mod);
        unsigned arity = decl_params(e.m_decl).size();
        object * r;
        if (arity == 0) {
            type t = decl_type(e.m_decl);
            r = box_t(load(fn, mod, t), t);
            if (!type_is_scalar(t)) {
                inc(r);
            }
        } else {
            // First allocate a closure with zero fixed parameters. This is slightly wasteful in the under-application
            // case, but simpler to handle.
            if (e.m_native.m_addr) {
                // `lookup_symbol` always prefers the boxed version for compiled functions, so nothing to do here
                r = alloc_closure(e.m_native.m_addr, arity, 0);
            } else {
                // `lookup_symbol` does not prefer the boxed version for interpreted functions, so check manually.
                decl d = e.m_decl;
                if (option_ref<decl> d_boxed = find_ir_decl_boxed(m_env, e.m_mod, fn)) {
                    d = *d_boxed.get();
                }
                r = mk_stub_closure(d, 0, nullptr);
            }
        }
        if (n > 0) {
            r = apply_n(r, n, args);
        }
        return r;
    }

    uint32 run_main(list_ref<string_ref> const & args) {
        decl d = get_decl("main").first;
        array_ref<param> const & params = decl_params(d);
        buffer<object *> call_args;
        if (params.size() == 2) { // List String -> IO _
            call_args.push_back(args.to_obj_arg());
        } else { // IO _
            lean_assert(params.size() == 1);
        }
        object * w = io_mk_world();
        call_args.push_back(w);
        w = call_boxed("main", call_args.size(), &call_args[0]);
        if (io_result_is_ok(w)) {
            int ret = 0;
            lean::expr ret_ty = m_env.get("main").get_type();
            if (is_arrow(ret_ty)) {
                ret_ty = binding_body(ret_ty);
            }
            // `IO UInt32` or `IO (P)Unit`
            if (is_const(app_arg(ret_ty), get_uint32_name())) {
                ret = unbox_uint32(io_result_get_value(w));
            }
            dec_ref(w);
            return ret;
        } else {
            io_result_show_error(w);
            dec_ref(w);
            return 1;
        }
    }

    /* Evaluates the nullary initializer `fn` declared in the module named `mod`. */
    object * eval_init(name const & fn, b_obj_arg mod) {
        const symbol_cache_entry& e = lookup_symbol(fn, mod);
        if (optional<name> decl_with_sorry = get_sorry_dep_at(m_env, e.m_mod, fn)) {
            throw exception(sstream() << "cannot evaluate code because '" << *decl_with_sorry
                << "' uses 'sorry' and/or contains errors");
        }
        return call_boxed(fn, 0, nullptr, mod);
    }

    /* `mod` is the name of the module declaring `decl` and `init_decl`. */
    object * run_init(name const & decl, name const & init_decl, b_obj_arg mod) {
        try {
            object * args[] = { io_mk_world() };
            object * r = call_boxed(init_decl, 1, args, mod);
            if (io_result_is_ok(r)) {
                object * o = io_result_get_value(r);
                mark_persistent(o);
                dec_ref(r);
                const symbol_cache_entry& e = lookup_symbol(decl, mod);
                if (e.m_native.m_addr) {
                    *((object **)e.m_native.m_addr) = o;
                } else {
                    g_init_globals->insert({ decl, o });
                }
                return lean_io_result_mk_ok(box(0));
            } else {
                return r;
            }
        } catch (exception & ex) {
            return io_result_mk_error(ex.what());
        }
    }
};

interpreter::caches * interpreter::g_all_caches = nullptr;
LEAN_THREAD_VALUE(bool, g_finalizing_caches, false);

std::mutex & interpreter::all_caches_mutex() {
    static std::mutex * m = new std::mutex(); // never destroyed: threads can exit after static destructors
    return *m;
}

interpreter::caches::caches(object * env, bool prefer_native) :
    m_env(env), m_prefer_native(prefer_native),
    m_can_retain(!g_finalizing_caches && lean_environment_imports_permanent(env)) {
    inc(env);
    if (!m_can_retain) return;
    std::lock_guard<std::mutex> lock(all_caches_mutex());
    m_next = g_all_caches;
    if (m_next) m_next->m_prev = this;
    g_all_caches = this;
}

void interpreter::caches::unlink() {
    std::lock_guard<std::mutex> lock(all_caches_mutex());
    if (m_prev) m_prev->m_next = m_next; else g_all_caches = m_next;
    if (m_next) m_next->m_prev = m_prev;
}

interpreter::caches *& interpreter::left_caches() {
    LEAN_THREAD_PTR(caches, g_left_caches);
    return g_left_caches;
}

interpreter::caches * interpreter::take_caches(object * env, bool prefer_native) {
    caches *& left = left_caches();
    caches * c = left;
    if (c && c->m_env == env && c->m_prefer_native == prefer_native) {
        left = nullptr;
        return c;
    }
    return new caches(env, prefer_native);
}

void interpreter::leave_caches(caches * c) {
    caches *& left = left_caches();
    LEAN_THREAD_VALUE(bool, g_finalizer_registered, false);
    if (!g_finalizer_registered) {
        g_finalizer_registered = true;
        register_thread_finalizer([](void *) {
            // A reentrant interpreter must not leave another cache after this finalizer runs.
            g_finalizing_caches = true;
            delete std::exchange(left_caches(), nullptr);
        }, nullptr);
    }
    // Dropping a cached value can synchronously reenter the interpreter.
    delete std::exchange(left, c);
}

extern "C" object * lean_decl_get_sorry_dep(b_obj_arg env, b_obj_arg n);

optional<name> get_sorry_dep(elab_environment const & env, name const & n) {
    return option_ref<name>(lean_decl_get_sorry_dep(env.raw(), n.raw())).get();
}

object * run_boxed(elab_environment const & env, options const & opts, name const & fn, unsigned n, object **args) {
    if (optional<name> decl_with_sorry = get_sorry_dep(env, fn)) {
        throw exception(sstream() << "cannot evaluate code because '" << *decl_with_sorry
            << "' uses 'sorry' and/or contains errors");
    }
    return interpreter::with_interpreter<object *>(env, opts, fn, [&](interpreter & interp) { return interp.call_boxed(fn, n, args); });
}

uint32 run_main(elab_environment const & env, options const & opts, list_ref<string_ref> const & args) {
    return interpreter::with_interpreter<uint32>(env, opts, "main", [&](interpreter & interp) { return interp.run_main(args); });
}

/* runMain (env : Environment) (opts : Options) (args : List String) : BaseIO UInt32 */
extern "C" LEAN_EXPORT uint32_t lean_eval_main(b_obj_arg env, b_obj_arg opts, b_obj_arg args) {
    uint32 ret = run_main(TO_REF(elab_environment, env), TO_REF(options, opts), TO_REF(list_ref<string_ref>, args));
    return ret;
}

extern "C" LEAN_EXPORT object * lean_eval_const(object * env, object * opts, object * c) {
    try {
        return mk_cnstr(1, run_boxed(TO_REF(elab_environment, env), TO_REF(options, opts), TO_REF(name, c), 0, 0)).steal();
    } catch (exception & ex) {
        return mk_cnstr(0, string_ref(ex.what())).steal();
    }
}

/* runModInitCore (sym : @& String) : IO Bool */
extern "C" LEAN_EXPORT obj_res lean_run_mod_init_core(b_obj_arg  sym) {
    if (void * init = lookup_symbol_in_cur_exe(string_cstr(sym))) {
        auto init_fn = reinterpret_cast<object *(*)(uint8_t)>(init);
        uint8_t builtin = 0;
        object * r = init_fn(builtin);
        if (io_result_is_ok(r)) {
            dec_ref(r);
            return lean_io_result_mk_ok(box(true));
        } else {
            return r;
        }
    } else {
        return lean_io_result_mk_ok(box(false));
    }
}

extern "C" LEAN_EXPORT object * lean_run_init(object * env, object * opts, object * mod, object * decl, object * init_decl) {
    return interpreter::with_interpreter<object *>(TO_REF(elab_environment, env), TO_REF(options, opts), TO_REF(name, decl), [&](interpreter & interp) {
        return interp.run_init(TO_REF(name, decl), TO_REF(name, init_decl), mod);
    });
}

/* evalInitIn (env : @& Environment) (opts : @& Options) (mod constName : @& Name) : Except String α */
extern "C" LEAN_EXPORT object * lean_eval_init_in(object * env, object * opts, object * mod, object * c) {
    try {
        elab_environment const & e = TO_REF(elab_environment, env);
        name const & fn = TO_REF(name, c);
        object * r = interpreter::with_interpreter<object *>(e, TO_REF(options, opts), fn, [&](interpreter & interp) {
            return interp.eval_init(fn, mod);
        });
        return mk_cnstr(1, r).steal();
    } catch (exception & ex) {
        return mk_cnstr(0, string_ref(ex.what())).steal();
    }
}
}

void initialize_ir_interpreter() {
    ir::g_interpreter_prefer_native = new name({"interpreter", "prefer_native"});
    mark_persistent(ir::g_interpreter_prefer_native->raw());
    ir::g_init_globals = new name_hash_map<object *>();
    register_bool_option(*ir::g_interpreter_prefer_native, LEAN_DEFAULT_INTERPRETER_PREFER_NATIVE, "(interpreter) whether to use precompiled code where available");
    DEBUG_CODE({
        ir::g_interpreter_call = new name({"interpreter", "call"});
        mark_persistent(ir::g_interpreter_call->raw());
        register_trace_class(*ir::g_interpreter_call);
        ir::g_interpreter_step = new name({"interpreter", "step"});
        mark_persistent(ir::g_interpreter_step->raw());
        register_trace_class(*ir::g_interpreter_step);
    });
    ir::g_native_symbol_cache = new name_hash_map<ir::native_symbol_cache_entry>();
    ir::g_non_native_modules = new name_hash_map<bool>();
    ir::g_native_symbol_cache_mutex = new std::shared_mutex();
}

void finalize_ir_interpreter() {
    delete ir::g_native_symbol_cache_mutex;
    delete ir::g_native_symbol_cache;
    delete ir::g_non_native_modules;
    DEBUG_CODE({
        delete ir::g_interpreter_call;
        delete ir::g_interpreter_step;
    });
    delete ir::g_init_globals;
    delete ir::g_interpreter_prefer_native;
}
}
