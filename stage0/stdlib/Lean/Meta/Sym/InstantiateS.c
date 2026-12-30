// Lean compiler output
// Module: Lean.Meta.Sym.InstantiateS
// Imports: public import Lean.Meta.Sym.SymM import Lean.Meta.Sym.LooseBVarsS import Init.Grind
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
lean_object* l_Std_HashMap_instInhabited___redArg();
lean_object* l_EStateM_instInhabited___redArg___lam__0(lean_object*, lean_object*);
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Expr_bvar___override(lean_object*);
lean_object* l_Lean_Meta_Sym_Internal_Builder_share1___redArg(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_liftLooseBVarsS_x27(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Expr_looseBVarRange(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Internal_Builder_assertShared(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_instMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_instMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_seqRight(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_runShareCommonM___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg();
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isBVar(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__0(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__2___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__2(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__4(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_instMonad___redArg___lam__0, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8___closed__0_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_instMonad___redArg___lam__1, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_instMonad___redArg___lam__2, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8___closed__2_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_map, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8___closed__3 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8___closed__3_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_pure, .m_arity = 5, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8___closed__4 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8___closed__4_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_seqRight, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8___closed__5 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8___closed__5_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_bind, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8___closed__6 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8___closed__6_value;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1_spec__3_spec__11___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1_spec__3_spec__11___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__3(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__6(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "_private.Lean.Meta.Sym.ReplaceS.0.Lean.Meta.Sym.visit"};
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.Meta.Sym.ReplaceS"};
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Sym_instantiateRevRangeS___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_instantiateRevRangeS___lam__0___closed__0;
static lean_once_cell_t l_Lean_Meta_Sym_instantiateRevRangeS___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_instantiateRevRangeS___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instantiateRevRangeS___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instantiateRevRangeS___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_instantiateRevRangeS___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.Meta.Sym.AlphaShareBuilder"};
static const lean_object* l_Lean_Meta_Sym_instantiateRevRangeS___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_instantiateRevRangeS___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_instantiateRevRangeS___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Lean.Meta.Sym.Internal.liftBuilderM"};
static const lean_object* l_Lean_Meta_Sym_instantiateRevRangeS___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_instantiateRevRangeS___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Sym_instantiateRevRangeS___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_instantiateRevRangeS___closed__2;
static const lean_string_object l_Lean_Meta_Sym_instantiateRevRangeS___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Lean.Meta.Sym.InstantiateS"};
static const lean_object* l_Lean_Meta_Sym_instantiateRevRangeS___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_instantiateRevRangeS___closed__3_value;
static const lean_string_object l_Lean_Meta_Sym_instantiateRevRangeS___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Lean.Meta.Sym.instantiateRevRangeS"};
static const lean_object* l_Lean_Meta_Sym_instantiateRevRangeS___closed__4 = (const lean_object*)&l_Lean_Meta_Sym_instantiateRevRangeS___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Sym_instantiateRevRangeS___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_instantiateRevRangeS___closed__5;
static lean_once_cell_t l_Lean_Meta_Sym_instantiateRevRangeS___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_instantiateRevRangeS___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_instantiateRevRangeS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instantiateRevRangeS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1_spec__3_spec__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1_spec__3_spec__11___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_instantiateRevS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instantiateRevS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__1___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__1(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 71, .m_capacity = 71, .m_length = 70, .m_data = "_private.Lean.Meta.Sym.InstantiateS.0.Lean.Meta.Sym.instantiateRangeS'"};
static const lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateS_x27(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateS_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_instantiateS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instantiateS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_betaRevS_x27_go_spec__0_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_betaRevS_x27_go_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_betaRevS_x27_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_betaRevS_x27_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_betaRevS_x27_go(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_betaRevS_x27_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_betaRevS_x27(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_betaRevS_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitBVar_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitBVar_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitBVar_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitBVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitBVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitAppDefault(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitApp___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "application expected"};
static const lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitApp___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitApp___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitApp___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Expr.updateAppS!"};
static const lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitApp___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitApp___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitApp___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitApp___redArg___closed__2;
static const lean_string_object l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitAppBeta___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 86, .m_capacity = 86, .m_length = 85, .m_data = "_private.Lean.Meta.Sym.InstantiateS.0.Lean.Meta.Sym.instantiateRevBetaS'.visitAppBeta"};
static const lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitAppBeta___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitAppBeta___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitAppBeta___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitAppBeta___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitAppBeta(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitApp___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "_private.Lean.Meta.Sym.InstantiateS.0.Lean.Meta.Sym.instantiateRevBetaS'.visit"};
static const lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visit___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visit___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visit___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visit___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visit(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitChild(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitChild___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitAppDefault___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitApp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitAppBeta___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_instantiateRevBetaS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instantiateRevBetaS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_betaRevS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_betaRevS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_betaS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_betaS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__0___redArg(lean_object* v_idx_1_, lean_object* v___y_2_){
_start:
{
lean_object* v___x_3_; lean_object* v___x_4_; 
v___x_3_ = l_Lean_Expr_bvar___override(v_idx_1_);
v___x_4_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_3_, v___y_2_);
return v___x_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__0(lean_object* v_idx_5_, uint8_t v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_){
_start:
{
lean_object* v___x_9_; 
v___x_9_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__0___redArg(v_idx_5_, v___y_8_);
return v___x_9_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__0___boxed(lean_object* v_idx_10_, lean_object* v___y_11_, lean_object* v___y_12_, lean_object* v___y_13_){
_start:
{
uint8_t v___y_14259__boxed_14_; lean_object* v_res_15_; 
v___y_14259__boxed_14_ = lean_unbox(v___y_11_);
v_res_15_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__0(v_idx_10_, v___y_14259__boxed_14_, v___y_12_, v___y_13_);
lean_dec_ref(v___y_12_);
return v_res_15_;
}
}
static lean_object* _init_l_panic___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__2___closed__0(void){
_start:
{
lean_object* v___x_16_; 
v___x_16_ = l_Lean_Meta_Sym_instInhabitedSymM___redArg();
return v___x_16_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__2(lean_object* v_msg_17_, lean_object* v___y_18_, lean_object* v___y_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_){
_start:
{
lean_object* v___x_25_; lean_object* v___x_1834__overap_26_; lean_object* v___x_27_; 
v___x_25_ = lean_obj_once(&l_panic___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__2___closed__0, &l_panic___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__2___closed__0_once, _init_l_panic___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__2___closed__0);
v___x_1834__overap_26_ = lean_panic_fn_borrowed(v___x_25_, v_msg_17_);
lean_inc(v___y_23_);
lean_inc_ref(v___y_22_);
lean_inc(v___y_21_);
lean_inc_ref(v___y_20_);
lean_inc(v___y_19_);
lean_inc_ref(v___y_18_);
v___x_27_ = lean_apply_7(v___x_1834__overap_26_, v___y_18_, v___y_19_, v___y_20_, v___y_21_, v___y_22_, v___y_23_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_27_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_27_);
lean_dec_ref(v___x_27_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__2___boxed(lean_object* v_msg_28_, lean_object* v___y_29_, lean_object* v___y_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_){
_start:
{
lean_object* v_res_36_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__2(v_msg_28_, v___y_29_, v___y_30_, v___y_31_, v___y_32_, v___y_33_, v___y_34_);
v_res_36_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_36_, 0, _res.v0);
}
lean_dec(v___y_34_);
lean_dec_ref(v___y_33_);
lean_dec(v___y_32_);
lean_dec_ref(v___y_31_);
lean_dec(v___y_30_);
lean_dec_ref(v___y_29_);
return v_res_36_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__2(lean_object* v_f_37_, lean_object* v_a_38_, lean_object* v___y_39_, uint8_t v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_){
_start:
{
lean_object* v___y_44_; lean_object* v___y_45_; 
if (v___y_40_ == 0)
{
v___y_44_ = v___y_39_;
v___y_45_ = v___y_42_;
goto v___jp_43_;
}
else
{
lean_object* v___x_67_; 
v___x_67_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_f_37_, v___y_40_, v___y_41_, v___y_42_);
if (lean_ptr_tag(v___x_67_) == 0)
{
lean_object* v_a_68_; lean_object* v___x_69_; 
v_a_68_ = lean_ctor_get(v___x_67_, 1);
lean_inc(v_a_68_);
lean_dec_ref_known(v___x_67_, 2);
v___x_69_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_a_38_, v___y_40_, v___y_41_, v_a_68_);
if (lean_ptr_tag(v___x_69_) == 0)
{
lean_object* v_a_70_; 
v_a_70_ = lean_ctor_get(v___x_69_, 1);
lean_inc(v_a_70_);
lean_dec_ref_known(v___x_69_, 2);
v___y_44_ = v___y_39_;
v___y_45_ = v_a_70_;
goto v___jp_43_;
}
else
{
lean_object* v_a_71_; lean_object* v_a_72_; lean_object* v___x_74_; uint8_t v_isShared_75_; uint8_t v_isSharedCheck_79_; 
lean_dec_ref(v___y_39_);
lean_dec_ref(v_a_38_);
lean_dec_ref(v_f_37_);
v_a_71_ = lean_ctor_get(v___x_69_, 0);
v_a_72_ = lean_ctor_get(v___x_69_, 1);
v_isSharedCheck_79_ = !lean_is_exclusive(v___x_69_);
if (v_isSharedCheck_79_ == 0)
{
v___x_74_ = v___x_69_;
v_isShared_75_ = v_isSharedCheck_79_;
goto v_resetjp_73_;
}
else
{
lean_inc(v_a_72_);
lean_inc(v_a_71_);
lean_dec(v___x_69_);
v___x_74_ = lean_box(0);
v_isShared_75_ = v_isSharedCheck_79_;
goto v_resetjp_73_;
}
v_resetjp_73_:
{
lean_object* v___x_77_; 
if (v_isShared_75_ == 0)
{
v___x_77_ = v___x_74_;
goto v_reusejp_76_;
}
else
{
lean_object* v_reuseFailAlloc_78_; 
v_reuseFailAlloc_78_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_78_, 0, v_a_71_);
lean_ctor_set(v_reuseFailAlloc_78_, 1, v_a_72_);
v___x_77_ = v_reuseFailAlloc_78_;
goto v_reusejp_76_;
}
v_reusejp_76_:
{
return v___x_77_;
}
}
}
}
else
{
lean_object* v_a_80_; lean_object* v_a_81_; lean_object* v___x_83_; uint8_t v_isShared_84_; uint8_t v_isSharedCheck_88_; 
lean_dec_ref(v___y_39_);
lean_dec_ref(v_a_38_);
lean_dec_ref(v_f_37_);
v_a_80_ = lean_ctor_get(v___x_67_, 0);
v_a_81_ = lean_ctor_get(v___x_67_, 1);
v_isSharedCheck_88_ = !lean_is_exclusive(v___x_67_);
if (v_isSharedCheck_88_ == 0)
{
v___x_83_ = v___x_67_;
v_isShared_84_ = v_isSharedCheck_88_;
goto v_resetjp_82_;
}
else
{
lean_inc(v_a_81_);
lean_inc(v_a_80_);
lean_dec(v___x_67_);
v___x_83_ = lean_box(0);
v_isShared_84_ = v_isSharedCheck_88_;
goto v_resetjp_82_;
}
v_resetjp_82_:
{
lean_object* v___x_86_; 
if (v_isShared_84_ == 0)
{
v___x_86_ = v___x_83_;
goto v_reusejp_85_;
}
else
{
lean_object* v_reuseFailAlloc_87_; 
v_reuseFailAlloc_87_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_87_, 0, v_a_80_);
lean_ctor_set(v_reuseFailAlloc_87_, 1, v_a_81_);
v___x_86_ = v_reuseFailAlloc_87_;
goto v_reusejp_85_;
}
v_reusejp_85_:
{
return v___x_86_;
}
}
}
}
v___jp_43_:
{
lean_object* v___x_46_; lean_object* v___x_47_; 
v___x_46_ = l_Lean_Expr_app___override(v_f_37_, v_a_38_);
v___x_47_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_46_, v___y_45_);
if (lean_ptr_tag(v___x_47_) == 0)
{
lean_object* v_a_48_; lean_object* v_a_49_; lean_object* v___x_51_; uint8_t v_isShared_52_; uint8_t v_isSharedCheck_57_; 
v_a_48_ = lean_ctor_get(v___x_47_, 0);
v_a_49_ = lean_ctor_get(v___x_47_, 1);
v_isSharedCheck_57_ = !lean_is_exclusive(v___x_47_);
if (v_isSharedCheck_57_ == 0)
{
v___x_51_ = v___x_47_;
v_isShared_52_ = v_isSharedCheck_57_;
goto v_resetjp_50_;
}
else
{
lean_inc(v_a_49_);
lean_inc(v_a_48_);
lean_dec(v___x_47_);
v___x_51_ = lean_box(0);
v_isShared_52_ = v_isSharedCheck_57_;
goto v_resetjp_50_;
}
v_resetjp_50_:
{
lean_object* v___x_53_; lean_object* v___x_55_; 
v___x_53_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_53_, 0, v_a_48_);
lean_ctor_set(v___x_53_, 1, v___y_44_);
if (v_isShared_52_ == 0)
{
lean_ctor_set(v___x_51_, 0, v___x_53_);
v___x_55_ = v___x_51_;
goto v_reusejp_54_;
}
else
{
lean_object* v_reuseFailAlloc_56_; 
v_reuseFailAlloc_56_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_56_, 0, v___x_53_);
lean_ctor_set(v_reuseFailAlloc_56_, 1, v_a_49_);
v___x_55_ = v_reuseFailAlloc_56_;
goto v_reusejp_54_;
}
v_reusejp_54_:
{
return v___x_55_;
}
}
}
else
{
lean_object* v_a_58_; lean_object* v_a_59_; lean_object* v___x_61_; uint8_t v_isShared_62_; uint8_t v_isSharedCheck_66_; 
lean_dec_ref(v___y_44_);
v_a_58_ = lean_ctor_get(v___x_47_, 0);
v_a_59_ = lean_ctor_get(v___x_47_, 1);
v_isSharedCheck_66_ = !lean_is_exclusive(v___x_47_);
if (v_isSharedCheck_66_ == 0)
{
v___x_61_ = v___x_47_;
v_isShared_62_ = v_isSharedCheck_66_;
goto v_resetjp_60_;
}
else
{
lean_inc(v_a_59_);
lean_inc(v_a_58_);
lean_dec(v___x_47_);
v___x_61_ = lean_box(0);
v_isShared_62_ = v_isSharedCheck_66_;
goto v_resetjp_60_;
}
v_resetjp_60_:
{
lean_object* v___x_64_; 
if (v_isShared_62_ == 0)
{
v___x_64_ = v___x_61_;
goto v_reusejp_63_;
}
else
{
lean_object* v_reuseFailAlloc_65_; 
v_reuseFailAlloc_65_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_65_, 0, v_a_58_);
lean_ctor_set(v_reuseFailAlloc_65_, 1, v_a_59_);
v___x_64_ = v_reuseFailAlloc_65_;
goto v_reusejp_63_;
}
v_reusejp_63_:
{
return v___x_64_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__2___boxed(lean_object* v_f_89_, lean_object* v_a_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_){
_start:
{
uint8_t v___y_14299__boxed_95_; lean_object* v_res_96_; 
v___y_14299__boxed_95_ = lean_unbox(v___y_92_);
v_res_96_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__2(v_f_89_, v_a_90_, v___y_91_, v___y_14299__boxed_95_, v___y_93_, v___y_94_);
lean_dec_ref(v___y_93_);
return v_res_96_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__4(lean_object* v_x_97_, uint8_t v_bi_98_, lean_object* v_t_99_, lean_object* v_b_100_, lean_object* v___y_101_, uint8_t v___y_102_, lean_object* v___y_103_, lean_object* v___y_104_){
_start:
{
lean_object* v___y_106_; lean_object* v___y_107_; 
if (v___y_102_ == 0)
{
v___y_106_ = v___y_101_;
v___y_107_ = v___y_104_;
goto v___jp_105_;
}
else
{
lean_object* v___x_129_; 
v___x_129_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_t_99_, v___y_102_, v___y_103_, v___y_104_);
if (lean_ptr_tag(v___x_129_) == 0)
{
lean_object* v_a_130_; lean_object* v___x_131_; 
v_a_130_ = lean_ctor_get(v___x_129_, 1);
lean_inc(v_a_130_);
lean_dec_ref_known(v___x_129_, 2);
v___x_131_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_b_100_, v___y_102_, v___y_103_, v_a_130_);
if (lean_ptr_tag(v___x_131_) == 0)
{
lean_object* v_a_132_; 
v_a_132_ = lean_ctor_get(v___x_131_, 1);
lean_inc(v_a_132_);
lean_dec_ref_known(v___x_131_, 2);
v___y_106_ = v___y_101_;
v___y_107_ = v_a_132_;
goto v___jp_105_;
}
else
{
lean_object* v_a_133_; lean_object* v_a_134_; lean_object* v___x_136_; uint8_t v_isShared_137_; uint8_t v_isSharedCheck_141_; 
lean_dec_ref(v___y_101_);
lean_dec_ref(v_b_100_);
lean_dec_ref(v_t_99_);
lean_dec(v_x_97_);
v_a_133_ = lean_ctor_get(v___x_131_, 0);
v_a_134_ = lean_ctor_get(v___x_131_, 1);
v_isSharedCheck_141_ = !lean_is_exclusive(v___x_131_);
if (v_isSharedCheck_141_ == 0)
{
v___x_136_ = v___x_131_;
v_isShared_137_ = v_isSharedCheck_141_;
goto v_resetjp_135_;
}
else
{
lean_inc(v_a_134_);
lean_inc(v_a_133_);
lean_dec(v___x_131_);
v___x_136_ = lean_box(0);
v_isShared_137_ = v_isSharedCheck_141_;
goto v_resetjp_135_;
}
v_resetjp_135_:
{
lean_object* v___x_139_; 
if (v_isShared_137_ == 0)
{
v___x_139_ = v___x_136_;
goto v_reusejp_138_;
}
else
{
lean_object* v_reuseFailAlloc_140_; 
v_reuseFailAlloc_140_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_140_, 0, v_a_133_);
lean_ctor_set(v_reuseFailAlloc_140_, 1, v_a_134_);
v___x_139_ = v_reuseFailAlloc_140_;
goto v_reusejp_138_;
}
v_reusejp_138_:
{
return v___x_139_;
}
}
}
}
else
{
lean_object* v_a_142_; lean_object* v_a_143_; lean_object* v___x_145_; uint8_t v_isShared_146_; uint8_t v_isSharedCheck_150_; 
lean_dec_ref(v___y_101_);
lean_dec_ref(v_b_100_);
lean_dec_ref(v_t_99_);
lean_dec(v_x_97_);
v_a_142_ = lean_ctor_get(v___x_129_, 0);
v_a_143_ = lean_ctor_get(v___x_129_, 1);
v_isSharedCheck_150_ = !lean_is_exclusive(v___x_129_);
if (v_isSharedCheck_150_ == 0)
{
v___x_145_ = v___x_129_;
v_isShared_146_ = v_isSharedCheck_150_;
goto v_resetjp_144_;
}
else
{
lean_inc(v_a_143_);
lean_inc(v_a_142_);
lean_dec(v___x_129_);
v___x_145_ = lean_box(0);
v_isShared_146_ = v_isSharedCheck_150_;
goto v_resetjp_144_;
}
v_resetjp_144_:
{
lean_object* v___x_148_; 
if (v_isShared_146_ == 0)
{
v___x_148_ = v___x_145_;
goto v_reusejp_147_;
}
else
{
lean_object* v_reuseFailAlloc_149_; 
v_reuseFailAlloc_149_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_149_, 0, v_a_142_);
lean_ctor_set(v_reuseFailAlloc_149_, 1, v_a_143_);
v___x_148_ = v_reuseFailAlloc_149_;
goto v_reusejp_147_;
}
v_reusejp_147_:
{
return v___x_148_;
}
}
}
}
v___jp_105_:
{
lean_object* v___x_108_; lean_object* v___x_109_; 
v___x_108_ = l_Lean_Expr_forallE___override(v_x_97_, v_t_99_, v_b_100_, v_bi_98_);
v___x_109_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_108_, v___y_107_);
if (lean_ptr_tag(v___x_109_) == 0)
{
lean_object* v_a_110_; lean_object* v_a_111_; lean_object* v___x_113_; uint8_t v_isShared_114_; uint8_t v_isSharedCheck_119_; 
v_a_110_ = lean_ctor_get(v___x_109_, 0);
v_a_111_ = lean_ctor_get(v___x_109_, 1);
v_isSharedCheck_119_ = !lean_is_exclusive(v___x_109_);
if (v_isSharedCheck_119_ == 0)
{
v___x_113_ = v___x_109_;
v_isShared_114_ = v_isSharedCheck_119_;
goto v_resetjp_112_;
}
else
{
lean_inc(v_a_111_);
lean_inc(v_a_110_);
lean_dec(v___x_109_);
v___x_113_ = lean_box(0);
v_isShared_114_ = v_isSharedCheck_119_;
goto v_resetjp_112_;
}
v_resetjp_112_:
{
lean_object* v___x_115_; lean_object* v___x_117_; 
v___x_115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_115_, 0, v_a_110_);
lean_ctor_set(v___x_115_, 1, v___y_106_);
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 0, v___x_115_);
v___x_117_ = v___x_113_;
goto v_reusejp_116_;
}
else
{
lean_object* v_reuseFailAlloc_118_; 
v_reuseFailAlloc_118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_118_, 0, v___x_115_);
lean_ctor_set(v_reuseFailAlloc_118_, 1, v_a_111_);
v___x_117_ = v_reuseFailAlloc_118_;
goto v_reusejp_116_;
}
v_reusejp_116_:
{
return v___x_117_;
}
}
}
else
{
lean_object* v_a_120_; lean_object* v_a_121_; lean_object* v___x_123_; uint8_t v_isShared_124_; uint8_t v_isSharedCheck_128_; 
lean_dec_ref(v___y_106_);
v_a_120_ = lean_ctor_get(v___x_109_, 0);
v_a_121_ = lean_ctor_get(v___x_109_, 1);
v_isSharedCheck_128_ = !lean_is_exclusive(v___x_109_);
if (v_isSharedCheck_128_ == 0)
{
v___x_123_ = v___x_109_;
v_isShared_124_ = v_isSharedCheck_128_;
goto v_resetjp_122_;
}
else
{
lean_inc(v_a_121_);
lean_inc(v_a_120_);
lean_dec(v___x_109_);
v___x_123_ = lean_box(0);
v_isShared_124_ = v_isSharedCheck_128_;
goto v_resetjp_122_;
}
v_resetjp_122_:
{
lean_object* v___x_126_; 
if (v_isShared_124_ == 0)
{
v___x_126_ = v___x_123_;
goto v_reusejp_125_;
}
else
{
lean_object* v_reuseFailAlloc_127_; 
v_reuseFailAlloc_127_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_127_, 0, v_a_120_);
lean_ctor_set(v_reuseFailAlloc_127_, 1, v_a_121_);
v___x_126_ = v_reuseFailAlloc_127_;
goto v_reusejp_125_;
}
v_reusejp_125_:
{
return v___x_126_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__4___boxed(lean_object* v_x_151_, lean_object* v_bi_152_, lean_object* v_t_153_, lean_object* v_b_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_, lean_object* v___y_158_){
_start:
{
uint8_t v_bi_boxed_159_; uint8_t v___y_14405__boxed_160_; lean_object* v_res_161_; 
v_bi_boxed_159_ = lean_unbox(v_bi_152_);
v___y_14405__boxed_160_ = lean_unbox(v___y_156_);
v_res_161_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__4(v_x_151_, v_bi_boxed_159_, v_t_153_, v_b_154_, v___y_155_, v___y_14405__boxed_160_, v___y_157_, v___y_158_);
lean_dec_ref(v___y_157_);
return v_res_161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__7(lean_object* v_structName_162_, lean_object* v_idx_163_, lean_object* v_struct_164_, lean_object* v___y_165_, uint8_t v___y_166_, lean_object* v___y_167_, lean_object* v___y_168_){
_start:
{
lean_object* v___y_170_; lean_object* v___y_171_; 
if (v___y_166_ == 0)
{
v___y_170_ = v___y_165_;
v___y_171_ = v___y_168_;
goto v___jp_169_;
}
else
{
lean_object* v___x_193_; 
v___x_193_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_struct_164_, v___y_166_, v___y_167_, v___y_168_);
if (lean_ptr_tag(v___x_193_) == 0)
{
lean_object* v_a_194_; 
v_a_194_ = lean_ctor_get(v___x_193_, 1);
lean_inc(v_a_194_);
lean_dec_ref_known(v___x_193_, 2);
v___y_170_ = v___y_165_;
v___y_171_ = v_a_194_;
goto v___jp_169_;
}
else
{
lean_object* v_a_195_; lean_object* v_a_196_; lean_object* v___x_198_; uint8_t v_isShared_199_; uint8_t v_isSharedCheck_203_; 
lean_dec_ref(v___y_165_);
lean_dec_ref(v_struct_164_);
lean_dec(v_idx_163_);
lean_dec(v_structName_162_);
v_a_195_ = lean_ctor_get(v___x_193_, 0);
v_a_196_ = lean_ctor_get(v___x_193_, 1);
v_isSharedCheck_203_ = !lean_is_exclusive(v___x_193_);
if (v_isSharedCheck_203_ == 0)
{
v___x_198_ = v___x_193_;
v_isShared_199_ = v_isSharedCheck_203_;
goto v_resetjp_197_;
}
else
{
lean_inc(v_a_196_);
lean_inc(v_a_195_);
lean_dec(v___x_193_);
v___x_198_ = lean_box(0);
v_isShared_199_ = v_isSharedCheck_203_;
goto v_resetjp_197_;
}
v_resetjp_197_:
{
lean_object* v___x_201_; 
if (v_isShared_199_ == 0)
{
v___x_201_ = v___x_198_;
goto v_reusejp_200_;
}
else
{
lean_object* v_reuseFailAlloc_202_; 
v_reuseFailAlloc_202_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_202_, 0, v_a_195_);
lean_ctor_set(v_reuseFailAlloc_202_, 1, v_a_196_);
v___x_201_ = v_reuseFailAlloc_202_;
goto v_reusejp_200_;
}
v_reusejp_200_:
{
return v___x_201_;
}
}
}
}
v___jp_169_:
{
lean_object* v___x_172_; lean_object* v___x_173_; 
v___x_172_ = l_Lean_Expr_proj___override(v_structName_162_, v_idx_163_, v_struct_164_);
v___x_173_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_172_, v___y_171_);
if (lean_ptr_tag(v___x_173_) == 0)
{
lean_object* v_a_174_; lean_object* v_a_175_; lean_object* v___x_177_; uint8_t v_isShared_178_; uint8_t v_isSharedCheck_183_; 
v_a_174_ = lean_ctor_get(v___x_173_, 0);
v_a_175_ = lean_ctor_get(v___x_173_, 1);
v_isSharedCheck_183_ = !lean_is_exclusive(v___x_173_);
if (v_isSharedCheck_183_ == 0)
{
v___x_177_ = v___x_173_;
v_isShared_178_ = v_isSharedCheck_183_;
goto v_resetjp_176_;
}
else
{
lean_inc(v_a_175_);
lean_inc(v_a_174_);
lean_dec(v___x_173_);
v___x_177_ = lean_box(0);
v_isShared_178_ = v_isSharedCheck_183_;
goto v_resetjp_176_;
}
v_resetjp_176_:
{
lean_object* v___x_179_; lean_object* v___x_181_; 
v___x_179_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_179_, 0, v_a_174_);
lean_ctor_set(v___x_179_, 1, v___y_170_);
if (v_isShared_178_ == 0)
{
lean_ctor_set(v___x_177_, 0, v___x_179_);
v___x_181_ = v___x_177_;
goto v_reusejp_180_;
}
else
{
lean_object* v_reuseFailAlloc_182_; 
v_reuseFailAlloc_182_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_182_, 0, v___x_179_);
lean_ctor_set(v_reuseFailAlloc_182_, 1, v_a_175_);
v___x_181_ = v_reuseFailAlloc_182_;
goto v_reusejp_180_;
}
v_reusejp_180_:
{
return v___x_181_;
}
}
}
else
{
lean_object* v_a_184_; lean_object* v_a_185_; lean_object* v___x_187_; uint8_t v_isShared_188_; uint8_t v_isSharedCheck_192_; 
lean_dec_ref(v___y_170_);
v_a_184_ = lean_ctor_get(v___x_173_, 0);
v_a_185_ = lean_ctor_get(v___x_173_, 1);
v_isSharedCheck_192_ = !lean_is_exclusive(v___x_173_);
if (v_isSharedCheck_192_ == 0)
{
v___x_187_ = v___x_173_;
v_isShared_188_ = v_isSharedCheck_192_;
goto v_resetjp_186_;
}
else
{
lean_inc(v_a_185_);
lean_inc(v_a_184_);
lean_dec(v___x_173_);
v___x_187_ = lean_box(0);
v_isShared_188_ = v_isSharedCheck_192_;
goto v_resetjp_186_;
}
v_resetjp_186_:
{
lean_object* v___x_190_; 
if (v_isShared_188_ == 0)
{
v___x_190_ = v___x_187_;
goto v_reusejp_189_;
}
else
{
lean_object* v_reuseFailAlloc_191_; 
v_reuseFailAlloc_191_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_191_, 0, v_a_184_);
lean_ctor_set(v_reuseFailAlloc_191_, 1, v_a_185_);
v___x_190_ = v_reuseFailAlloc_191_;
goto v_reusejp_189_;
}
v_reusejp_189_:
{
return v___x_190_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__7___boxed(lean_object* v_structName_204_, lean_object* v_idx_205_, lean_object* v_struct_206_, lean_object* v___y_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_){
_start:
{
uint8_t v___y_14511__boxed_211_; lean_object* v_res_212_; 
v___y_14511__boxed_211_ = lean_unbox(v___y_208_);
v_res_212_ = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__7(v_structName_204_, v_idx_205_, v_struct_206_, v___y_207_, v___y_14511__boxed_211_, v___y_209_, v___y_210_);
lean_dec_ref(v___y_209_);
return v_res_212_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8(lean_object* v_msg_220_, lean_object* v___y_221_, uint8_t v___y_222_, lean_object* v___y_223_, lean_object* v___y_224_){
_start:
{
lean_object* v___f_225_; lean_object* v___f_226_; lean_object* v___f_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___f_237_; lean_object* v___f_238_; lean_object* v___f_239_; lean_object* v___f_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_13790__overap_249_; lean_object* v___x_250_; lean_object* v___x_251_; 
v___f_225_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8___closed__0));
v___f_226_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8___closed__1));
v___f_227_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8___closed__2));
v___x_228_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8___closed__3));
v___x_229_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_229_, 0, v___x_228_);
lean_ctor_set(v___x_229_, 1, v___f_225_);
v___x_230_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8___closed__4));
v___x_231_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8___closed__5));
v___x_232_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_232_, 0, v___x_229_);
lean_ctor_set(v___x_232_, 1, v___x_230_);
lean_ctor_set(v___x_232_, 2, v___f_226_);
lean_ctor_set(v___x_232_, 3, v___f_227_);
lean_ctor_set(v___x_232_, 4, v___x_231_);
v___x_233_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8___closed__6));
v___x_234_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_234_, 0, v___x_232_);
lean_ctor_set(v___x_234_, 1, v___x_233_);
v___x_235_ = l_ReaderT_instMonad___redArg(v___x_234_);
v___x_236_ = l_ReaderT_instMonad___redArg(v___x_235_);
lean_inc_ref_n(v___x_236_, 6);
v___f_237_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_237_, 0, v___x_236_);
v___f_238_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_238_, 0, v___x_236_);
v___f_239_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_239_, 0, v___x_236_);
v___f_240_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_240_, 0, v___x_236_);
v___x_241_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_241_, 0, lean_box(0));
lean_closure_set(v___x_241_, 1, lean_box(0));
lean_closure_set(v___x_241_, 2, v___x_236_);
v___x_242_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_242_, 0, v___x_241_);
lean_ctor_set(v___x_242_, 1, v___f_237_);
v___x_243_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_243_, 0, lean_box(0));
lean_closure_set(v___x_243_, 1, lean_box(0));
lean_closure_set(v___x_243_, 2, v___x_236_);
v___x_244_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_244_, 0, v___x_242_);
lean_ctor_set(v___x_244_, 1, v___x_243_);
lean_ctor_set(v___x_244_, 2, v___f_238_);
lean_ctor_set(v___x_244_, 3, v___f_239_);
lean_ctor_set(v___x_244_, 4, v___f_240_);
v___x_245_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_245_, 0, lean_box(0));
lean_closure_set(v___x_245_, 1, lean_box(0));
lean_closure_set(v___x_245_, 2, v___x_236_);
v___x_246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_246_, 0, v___x_244_);
lean_ctor_set(v___x_246_, 1, v___x_245_);
v___x_247_ = l_Lean_instInhabitedExpr;
v___x_248_ = l_instInhabitedOfMonad___redArg(v___x_246_, v___x_247_);
v___x_13790__overap_249_ = lean_panic_fn_borrowed(v___x_248_, v_msg_220_);
lean_dec(v___x_248_);
v___x_250_ = lean_box(v___y_222_);
lean_inc_ref(v___y_223_);
v___x_251_ = lean_apply_4(v___x_13790__overap_249_, v___y_221_, v___x_250_, v___y_223_, v___y_224_);
return v___x_251_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8___boxed(lean_object* v_msg_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_){
_start:
{
uint8_t v___y_14608__boxed_257_; lean_object* v_res_258_; 
v___y_14608__boxed_257_ = lean_unbox(v___y_254_);
v_res_258_ = l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8(v_msg_252_, v___y_253_, v___y_14608__boxed_257_, v___y_255_, v___y_256_);
lean_dec_ref(v___y_255_);
return v_res_258_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1_spec__3_spec__11___redArg(lean_object* v_a_259_, lean_object* v_x_260_){
_start:
{
if (!lean_is_scalar(v_x_260_))
{
lean_object* v_key_262_; lean_object* v_value_263_; lean_object* v_tail_264_; lean_object* v_fst_265_; lean_object* v_snd_266_; lean_object* v_fst_267_; lean_object* v_snd_268_; size_t v___x_269_; size_t v___x_270_; uint8_t v___x_271_; 
v_key_262_ = lean_ctor_get(v_x_260_, 0);
v_value_263_ = lean_ctor_get(v_x_260_, 1);
v_tail_264_ = lean_ctor_get(v_x_260_, 2);
v_fst_265_ = lean_ctor_get(v_key_262_, 0);
v_snd_266_ = lean_ctor_get(v_key_262_, 1);
v_fst_267_ = lean_ctor_get(v_a_259_, 0);
v_snd_268_ = lean_ctor_get(v_a_259_, 1);
v___x_269_ = lean_ptr_addr(v_fst_265_);
v___x_270_ = lean_ptr_addr(v_fst_267_);
v___x_271_ = lean_usize_dec_eq(v___x_269_, v___x_270_);
if (v___x_271_ == 0)
{
v_x_260_ = v_tail_264_;
goto _start;
}
else
{
uint8_t v___x_273_; 
v___x_273_ = lean_nat_dec_eq(v_snd_266_, v_snd_268_);
if (v___x_273_ == 0)
{
v_x_260_ = v_tail_264_;
goto _start;
}
else
{
lean_object* v___x_275_; 
lean_inc(v_value_263_);
v___x_275_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_275_, 0, v_value_263_);
return v___x_275_;
}
}
}
else
{
lean_object* v___x_261_; 
v___x_261_ = lean_box(0);
return v___x_261_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1_spec__3_spec__11___redArg___boxed(lean_object* v_a_276_, lean_object* v_x_277_){
_start:
{
lean_object* v_res_278_; 
v_res_278_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1_spec__3_spec__11___redArg(v_a_276_, v_x_277_);
lean_dec(v_x_277_);
lean_dec_ref(v_a_276_);
return v_res_278_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1_spec__3___redArg(lean_object* v_m_279_, lean_object* v_a_280_){
_start:
{
lean_object* v_buckets_281_; lean_object* v_fst_282_; lean_object* v_snd_283_; lean_object* v___x_284_; size_t v___x_285_; size_t v___x_286_; size_t v___x_287_; uint64_t v___x_288_; uint64_t v___x_289_; uint64_t v___x_290_; uint64_t v___x_291_; uint64_t v___x_292_; uint64_t v_fold_293_; uint64_t v___x_294_; uint64_t v___x_295_; uint64_t v___x_296_; size_t v___x_297_; size_t v___x_298_; size_t v___x_299_; size_t v___x_300_; size_t v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; 
v_buckets_281_ = lean_ctor_get(v_m_279_, 1);
v_fst_282_ = lean_ctor_get(v_a_280_, 0);
v_snd_283_ = lean_ctor_get(v_a_280_, 1);
v___x_284_ = lean_array_get_size(v_buckets_281_);
v___x_285_ = lean_ptr_addr(v_fst_282_);
v___x_286_ = ((size_t)3ULL);
v___x_287_ = lean_usize_shift_right(v___x_285_, v___x_286_);
v___x_288_ = lean_usize_to_uint64(v___x_287_);
v___x_289_ = lean_uint64_of_nat(v_snd_283_);
v___x_290_ = lean_uint64_mix_hash(v___x_288_, v___x_289_);
v___x_291_ = 32ULL;
v___x_292_ = lean_uint64_shift_right(v___x_290_, v___x_291_);
v_fold_293_ = lean_uint64_xor(v___x_290_, v___x_292_);
v___x_294_ = 16ULL;
v___x_295_ = lean_uint64_shift_right(v_fold_293_, v___x_294_);
v___x_296_ = lean_uint64_xor(v_fold_293_, v___x_295_);
v___x_297_ = lean_uint64_to_usize(v___x_296_);
v___x_298_ = lean_usize_of_nat(v___x_284_);
v___x_299_ = ((size_t)1ULL);
v___x_300_ = lean_usize_sub(v___x_298_, v___x_299_);
v___x_301_ = lean_usize_land(v___x_297_, v___x_300_);
v___x_302_ = lean_array_uget_borrowed(v_buckets_281_, v___x_301_);
v___x_303_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1_spec__3_spec__11___redArg(v_a_280_, v___x_302_);
return v___x_303_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1_spec__3___redArg___boxed(lean_object* v_m_304_, lean_object* v_a_305_){
_start:
{
lean_object* v_res_306_; 
v_res_306_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1_spec__3___redArg(v_m_304_, v_a_305_);
lean_dec_ref(v_a_305_);
lean_dec_ref(v_m_304_);
return v_res_306_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__3(lean_object* v_x_307_, uint8_t v_bi_308_, lean_object* v_t_309_, lean_object* v_b_310_, lean_object* v___y_311_, uint8_t v___y_312_, lean_object* v___y_313_, lean_object* v___y_314_){
_start:
{
lean_object* v___y_316_; lean_object* v___y_317_; 
if (v___y_312_ == 0)
{
v___y_316_ = v___y_311_;
v___y_317_ = v___y_314_;
goto v___jp_315_;
}
else
{
lean_object* v___x_339_; 
v___x_339_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_t_309_, v___y_312_, v___y_313_, v___y_314_);
if (lean_ptr_tag(v___x_339_) == 0)
{
lean_object* v_a_340_; lean_object* v___x_341_; 
v_a_340_ = lean_ctor_get(v___x_339_, 1);
lean_inc(v_a_340_);
lean_dec_ref_known(v___x_339_, 2);
v___x_341_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_b_310_, v___y_312_, v___y_313_, v_a_340_);
if (lean_ptr_tag(v___x_341_) == 0)
{
lean_object* v_a_342_; 
v_a_342_ = lean_ctor_get(v___x_341_, 1);
lean_inc(v_a_342_);
lean_dec_ref_known(v___x_341_, 2);
v___y_316_ = v___y_311_;
v___y_317_ = v_a_342_;
goto v___jp_315_;
}
else
{
lean_object* v_a_343_; lean_object* v_a_344_; lean_object* v___x_346_; uint8_t v_isShared_347_; uint8_t v_isSharedCheck_351_; 
lean_dec_ref(v___y_311_);
lean_dec_ref(v_b_310_);
lean_dec_ref(v_t_309_);
lean_dec(v_x_307_);
v_a_343_ = lean_ctor_get(v___x_341_, 0);
v_a_344_ = lean_ctor_get(v___x_341_, 1);
v_isSharedCheck_351_ = !lean_is_exclusive(v___x_341_);
if (v_isSharedCheck_351_ == 0)
{
v___x_346_ = v___x_341_;
v_isShared_347_ = v_isSharedCheck_351_;
goto v_resetjp_345_;
}
else
{
lean_inc(v_a_344_);
lean_inc(v_a_343_);
lean_dec(v___x_341_);
v___x_346_ = lean_box(0);
v_isShared_347_ = v_isSharedCheck_351_;
goto v_resetjp_345_;
}
v_resetjp_345_:
{
lean_object* v___x_349_; 
if (v_isShared_347_ == 0)
{
v___x_349_ = v___x_346_;
goto v_reusejp_348_;
}
else
{
lean_object* v_reuseFailAlloc_350_; 
v_reuseFailAlloc_350_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_350_, 0, v_a_343_);
lean_ctor_set(v_reuseFailAlloc_350_, 1, v_a_344_);
v___x_349_ = v_reuseFailAlloc_350_;
goto v_reusejp_348_;
}
v_reusejp_348_:
{
return v___x_349_;
}
}
}
}
else
{
lean_object* v_a_352_; lean_object* v_a_353_; lean_object* v___x_355_; uint8_t v_isShared_356_; uint8_t v_isSharedCheck_360_; 
lean_dec_ref(v___y_311_);
lean_dec_ref(v_b_310_);
lean_dec_ref(v_t_309_);
lean_dec(v_x_307_);
v_a_352_ = lean_ctor_get(v___x_339_, 0);
v_a_353_ = lean_ctor_get(v___x_339_, 1);
v_isSharedCheck_360_ = !lean_is_exclusive(v___x_339_);
if (v_isSharedCheck_360_ == 0)
{
v___x_355_ = v___x_339_;
v_isShared_356_ = v_isSharedCheck_360_;
goto v_resetjp_354_;
}
else
{
lean_inc(v_a_353_);
lean_inc(v_a_352_);
lean_dec(v___x_339_);
v___x_355_ = lean_box(0);
v_isShared_356_ = v_isSharedCheck_360_;
goto v_resetjp_354_;
}
v_resetjp_354_:
{
lean_object* v___x_358_; 
if (v_isShared_356_ == 0)
{
v___x_358_ = v___x_355_;
goto v_reusejp_357_;
}
else
{
lean_object* v_reuseFailAlloc_359_; 
v_reuseFailAlloc_359_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_359_, 0, v_a_352_);
lean_ctor_set(v_reuseFailAlloc_359_, 1, v_a_353_);
v___x_358_ = v_reuseFailAlloc_359_;
goto v_reusejp_357_;
}
v_reusejp_357_:
{
return v___x_358_;
}
}
}
}
v___jp_315_:
{
lean_object* v___x_318_; lean_object* v___x_319_; 
v___x_318_ = l_Lean_Expr_lam___override(v_x_307_, v_t_309_, v_b_310_, v_bi_308_);
v___x_319_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_318_, v___y_317_);
if (lean_ptr_tag(v___x_319_) == 0)
{
lean_object* v_a_320_; lean_object* v_a_321_; lean_object* v___x_323_; uint8_t v_isShared_324_; uint8_t v_isSharedCheck_329_; 
v_a_320_ = lean_ctor_get(v___x_319_, 0);
v_a_321_ = lean_ctor_get(v___x_319_, 1);
v_isSharedCheck_329_ = !lean_is_exclusive(v___x_319_);
if (v_isSharedCheck_329_ == 0)
{
v___x_323_ = v___x_319_;
v_isShared_324_ = v_isSharedCheck_329_;
goto v_resetjp_322_;
}
else
{
lean_inc(v_a_321_);
lean_inc(v_a_320_);
lean_dec(v___x_319_);
v___x_323_ = lean_box(0);
v_isShared_324_ = v_isSharedCheck_329_;
goto v_resetjp_322_;
}
v_resetjp_322_:
{
lean_object* v___x_325_; lean_object* v___x_327_; 
v___x_325_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_325_, 0, v_a_320_);
lean_ctor_set(v___x_325_, 1, v___y_316_);
if (v_isShared_324_ == 0)
{
lean_ctor_set(v___x_323_, 0, v___x_325_);
v___x_327_ = v___x_323_;
goto v_reusejp_326_;
}
else
{
lean_object* v_reuseFailAlloc_328_; 
v_reuseFailAlloc_328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_328_, 0, v___x_325_);
lean_ctor_set(v_reuseFailAlloc_328_, 1, v_a_321_);
v___x_327_ = v_reuseFailAlloc_328_;
goto v_reusejp_326_;
}
v_reusejp_326_:
{
return v___x_327_;
}
}
}
else
{
lean_object* v_a_330_; lean_object* v_a_331_; lean_object* v___x_333_; uint8_t v_isShared_334_; uint8_t v_isSharedCheck_338_; 
lean_dec_ref(v___y_316_);
v_a_330_ = lean_ctor_get(v___x_319_, 0);
v_a_331_ = lean_ctor_get(v___x_319_, 1);
v_isSharedCheck_338_ = !lean_is_exclusive(v___x_319_);
if (v_isSharedCheck_338_ == 0)
{
v___x_333_ = v___x_319_;
v_isShared_334_ = v_isSharedCheck_338_;
goto v_resetjp_332_;
}
else
{
lean_inc(v_a_331_);
lean_inc(v_a_330_);
lean_dec(v___x_319_);
v___x_333_ = lean_box(0);
v_isShared_334_ = v_isSharedCheck_338_;
goto v_resetjp_332_;
}
v_resetjp_332_:
{
lean_object* v___x_336_; 
if (v_isShared_334_ == 0)
{
v___x_336_ = v___x_333_;
goto v_reusejp_335_;
}
else
{
lean_object* v_reuseFailAlloc_337_; 
v_reuseFailAlloc_337_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_337_, 0, v_a_330_);
lean_ctor_set(v_reuseFailAlloc_337_, 1, v_a_331_);
v___x_336_ = v_reuseFailAlloc_337_;
goto v_reusejp_335_;
}
v_reusejp_335_:
{
return v___x_336_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__3___boxed(lean_object* v_x_361_, lean_object* v_bi_362_, lean_object* v_t_363_, lean_object* v_b_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_){
_start:
{
uint8_t v_bi_boxed_369_; uint8_t v___y_14756__boxed_370_; lean_object* v_res_371_; 
v_bi_boxed_369_ = lean_unbox(v_bi_362_);
v___y_14756__boxed_370_ = lean_unbox(v___y_366_);
v_res_371_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__3(v_x_361_, v_bi_boxed_369_, v_t_363_, v_b_364_, v___y_365_, v___y_14756__boxed_370_, v___y_367_, v___y_368_);
lean_dec_ref(v___y_367_);
return v_res_371_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__5(lean_object* v_x_372_, lean_object* v_t_373_, lean_object* v_v_374_, lean_object* v_b_375_, uint8_t v_nondep_376_, lean_object* v___y_377_, uint8_t v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_){
_start:
{
lean_object* v___y_382_; lean_object* v___y_383_; 
if (v___y_378_ == 0)
{
v___y_382_ = v___y_377_;
v___y_383_ = v___y_380_;
goto v___jp_381_;
}
else
{
lean_object* v___x_405_; 
v___x_405_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_t_373_, v___y_378_, v___y_379_, v___y_380_);
if (lean_ptr_tag(v___x_405_) == 0)
{
lean_object* v_a_406_; lean_object* v___x_407_; 
v_a_406_ = lean_ctor_get(v___x_405_, 1);
lean_inc(v_a_406_);
lean_dec_ref_known(v___x_405_, 2);
v___x_407_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_v_374_, v___y_378_, v___y_379_, v_a_406_);
if (lean_ptr_tag(v___x_407_) == 0)
{
lean_object* v_a_408_; lean_object* v___x_409_; 
v_a_408_ = lean_ctor_get(v___x_407_, 1);
lean_inc(v_a_408_);
lean_dec_ref_known(v___x_407_, 2);
v___x_409_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_b_375_, v___y_378_, v___y_379_, v_a_408_);
if (lean_ptr_tag(v___x_409_) == 0)
{
lean_object* v_a_410_; 
v_a_410_ = lean_ctor_get(v___x_409_, 1);
lean_inc(v_a_410_);
lean_dec_ref_known(v___x_409_, 2);
v___y_382_ = v___y_377_;
v___y_383_ = v_a_410_;
goto v___jp_381_;
}
else
{
lean_object* v_a_411_; lean_object* v_a_412_; lean_object* v___x_414_; uint8_t v_isShared_415_; uint8_t v_isSharedCheck_419_; 
lean_dec_ref(v___y_377_);
lean_dec_ref(v_b_375_);
lean_dec_ref(v_v_374_);
lean_dec_ref(v_t_373_);
lean_dec(v_x_372_);
v_a_411_ = lean_ctor_get(v___x_409_, 0);
v_a_412_ = lean_ctor_get(v___x_409_, 1);
v_isSharedCheck_419_ = !lean_is_exclusive(v___x_409_);
if (v_isSharedCheck_419_ == 0)
{
v___x_414_ = v___x_409_;
v_isShared_415_ = v_isSharedCheck_419_;
goto v_resetjp_413_;
}
else
{
lean_inc(v_a_412_);
lean_inc(v_a_411_);
lean_dec(v___x_409_);
v___x_414_ = lean_box(0);
v_isShared_415_ = v_isSharedCheck_419_;
goto v_resetjp_413_;
}
v_resetjp_413_:
{
lean_object* v___x_417_; 
if (v_isShared_415_ == 0)
{
v___x_417_ = v___x_414_;
goto v_reusejp_416_;
}
else
{
lean_object* v_reuseFailAlloc_418_; 
v_reuseFailAlloc_418_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_418_, 0, v_a_411_);
lean_ctor_set(v_reuseFailAlloc_418_, 1, v_a_412_);
v___x_417_ = v_reuseFailAlloc_418_;
goto v_reusejp_416_;
}
v_reusejp_416_:
{
return v___x_417_;
}
}
}
}
else
{
lean_object* v_a_420_; lean_object* v_a_421_; lean_object* v___x_423_; uint8_t v_isShared_424_; uint8_t v_isSharedCheck_428_; 
lean_dec_ref(v___y_377_);
lean_dec_ref(v_b_375_);
lean_dec_ref(v_v_374_);
lean_dec_ref(v_t_373_);
lean_dec(v_x_372_);
v_a_420_ = lean_ctor_get(v___x_407_, 0);
v_a_421_ = lean_ctor_get(v___x_407_, 1);
v_isSharedCheck_428_ = !lean_is_exclusive(v___x_407_);
if (v_isSharedCheck_428_ == 0)
{
v___x_423_ = v___x_407_;
v_isShared_424_ = v_isSharedCheck_428_;
goto v_resetjp_422_;
}
else
{
lean_inc(v_a_421_);
lean_inc(v_a_420_);
lean_dec(v___x_407_);
v___x_423_ = lean_box(0);
v_isShared_424_ = v_isSharedCheck_428_;
goto v_resetjp_422_;
}
v_resetjp_422_:
{
lean_object* v___x_426_; 
if (v_isShared_424_ == 0)
{
v___x_426_ = v___x_423_;
goto v_reusejp_425_;
}
else
{
lean_object* v_reuseFailAlloc_427_; 
v_reuseFailAlloc_427_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_427_, 0, v_a_420_);
lean_ctor_set(v_reuseFailAlloc_427_, 1, v_a_421_);
v___x_426_ = v_reuseFailAlloc_427_;
goto v_reusejp_425_;
}
v_reusejp_425_:
{
return v___x_426_;
}
}
}
}
else
{
lean_object* v_a_429_; lean_object* v_a_430_; lean_object* v___x_432_; uint8_t v_isShared_433_; uint8_t v_isSharedCheck_437_; 
lean_dec_ref(v___y_377_);
lean_dec_ref(v_b_375_);
lean_dec_ref(v_v_374_);
lean_dec_ref(v_t_373_);
lean_dec(v_x_372_);
v_a_429_ = lean_ctor_get(v___x_405_, 0);
v_a_430_ = lean_ctor_get(v___x_405_, 1);
v_isSharedCheck_437_ = !lean_is_exclusive(v___x_405_);
if (v_isSharedCheck_437_ == 0)
{
v___x_432_ = v___x_405_;
v_isShared_433_ = v_isSharedCheck_437_;
goto v_resetjp_431_;
}
else
{
lean_inc(v_a_430_);
lean_inc(v_a_429_);
lean_dec(v___x_405_);
v___x_432_ = lean_box(0);
v_isShared_433_ = v_isSharedCheck_437_;
goto v_resetjp_431_;
}
v_resetjp_431_:
{
lean_object* v___x_435_; 
if (v_isShared_433_ == 0)
{
v___x_435_ = v___x_432_;
goto v_reusejp_434_;
}
else
{
lean_object* v_reuseFailAlloc_436_; 
v_reuseFailAlloc_436_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_436_, 0, v_a_429_);
lean_ctor_set(v_reuseFailAlloc_436_, 1, v_a_430_);
v___x_435_ = v_reuseFailAlloc_436_;
goto v_reusejp_434_;
}
v_reusejp_434_:
{
return v___x_435_;
}
}
}
}
v___jp_381_:
{
lean_object* v___x_384_; lean_object* v___x_385_; 
v___x_384_ = l_Lean_Expr_letE___override(v_x_372_, v_t_373_, v_v_374_, v_b_375_, v_nondep_376_);
v___x_385_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_384_, v___y_383_);
if (lean_ptr_tag(v___x_385_) == 0)
{
lean_object* v_a_386_; lean_object* v_a_387_; lean_object* v___x_389_; uint8_t v_isShared_390_; uint8_t v_isSharedCheck_395_; 
v_a_386_ = lean_ctor_get(v___x_385_, 0);
v_a_387_ = lean_ctor_get(v___x_385_, 1);
v_isSharedCheck_395_ = !lean_is_exclusive(v___x_385_);
if (v_isSharedCheck_395_ == 0)
{
v___x_389_ = v___x_385_;
v_isShared_390_ = v_isSharedCheck_395_;
goto v_resetjp_388_;
}
else
{
lean_inc(v_a_387_);
lean_inc(v_a_386_);
lean_dec(v___x_385_);
v___x_389_ = lean_box(0);
v_isShared_390_ = v_isSharedCheck_395_;
goto v_resetjp_388_;
}
v_resetjp_388_:
{
lean_object* v___x_391_; lean_object* v___x_393_; 
v___x_391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_391_, 0, v_a_386_);
lean_ctor_set(v___x_391_, 1, v___y_382_);
if (v_isShared_390_ == 0)
{
lean_ctor_set(v___x_389_, 0, v___x_391_);
v___x_393_ = v___x_389_;
goto v_reusejp_392_;
}
else
{
lean_object* v_reuseFailAlloc_394_; 
v_reuseFailAlloc_394_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_394_, 0, v___x_391_);
lean_ctor_set(v_reuseFailAlloc_394_, 1, v_a_387_);
v___x_393_ = v_reuseFailAlloc_394_;
goto v_reusejp_392_;
}
v_reusejp_392_:
{
return v___x_393_;
}
}
}
else
{
lean_object* v_a_396_; lean_object* v_a_397_; lean_object* v___x_399_; uint8_t v_isShared_400_; uint8_t v_isSharedCheck_404_; 
lean_dec_ref(v___y_382_);
v_a_396_ = lean_ctor_get(v___x_385_, 0);
v_a_397_ = lean_ctor_get(v___x_385_, 1);
v_isSharedCheck_404_ = !lean_is_exclusive(v___x_385_);
if (v_isSharedCheck_404_ == 0)
{
v___x_399_ = v___x_385_;
v_isShared_400_ = v_isSharedCheck_404_;
goto v_resetjp_398_;
}
else
{
lean_inc(v_a_397_);
lean_inc(v_a_396_);
lean_dec(v___x_385_);
v___x_399_ = lean_box(0);
v_isShared_400_ = v_isSharedCheck_404_;
goto v_resetjp_398_;
}
v_resetjp_398_:
{
lean_object* v___x_402_; 
if (v_isShared_400_ == 0)
{
v___x_402_ = v___x_399_;
goto v_reusejp_401_;
}
else
{
lean_object* v_reuseFailAlloc_403_; 
v_reuseFailAlloc_403_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_403_, 0, v_a_396_);
lean_ctor_set(v_reuseFailAlloc_403_, 1, v_a_397_);
v___x_402_ = v_reuseFailAlloc_403_;
goto v_reusejp_401_;
}
v_reusejp_401_:
{
return v___x_402_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__5___boxed(lean_object* v_x_438_, lean_object* v_t_439_, lean_object* v_v_440_, lean_object* v_b_441_, lean_object* v_nondep_442_, lean_object* v___y_443_, lean_object* v___y_444_, lean_object* v___y_445_, lean_object* v___y_446_){
_start:
{
uint8_t v_nondep_boxed_447_; uint8_t v___y_14862__boxed_448_; lean_object* v_res_449_; 
v_nondep_boxed_447_ = lean_unbox(v_nondep_442_);
v___y_14862__boxed_448_ = lean_unbox(v___y_444_);
v_res_449_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__5(v_x_438_, v_t_439_, v_v_440_, v_b_441_, v_nondep_boxed_447_, v___y_443_, v___y_14862__boxed_448_, v___y_445_, v___y_446_);
lean_dec_ref(v___y_445_);
return v_res_449_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__6(lean_object* v_d_450_, lean_object* v_e_451_, lean_object* v___y_452_, uint8_t v___y_453_, lean_object* v___y_454_, lean_object* v___y_455_){
_start:
{
lean_object* v___y_457_; lean_object* v___y_458_; 
if (v___y_453_ == 0)
{
v___y_457_ = v___y_452_;
v___y_458_ = v___y_455_;
goto v___jp_456_;
}
else
{
lean_object* v___x_480_; 
v___x_480_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_e_451_, v___y_453_, v___y_454_, v___y_455_);
if (lean_ptr_tag(v___x_480_) == 0)
{
lean_object* v_a_481_; 
v_a_481_ = lean_ctor_get(v___x_480_, 1);
lean_inc(v_a_481_);
lean_dec_ref_known(v___x_480_, 2);
v___y_457_ = v___y_452_;
v___y_458_ = v_a_481_;
goto v___jp_456_;
}
else
{
lean_object* v_a_482_; lean_object* v_a_483_; lean_object* v___x_485_; uint8_t v_isShared_486_; uint8_t v_isSharedCheck_490_; 
lean_dec_ref(v___y_452_);
lean_dec_ref(v_e_451_);
lean_dec(v_d_450_);
v_a_482_ = lean_ctor_get(v___x_480_, 0);
v_a_483_ = lean_ctor_get(v___x_480_, 1);
v_isSharedCheck_490_ = !lean_is_exclusive(v___x_480_);
if (v_isSharedCheck_490_ == 0)
{
v___x_485_ = v___x_480_;
v_isShared_486_ = v_isSharedCheck_490_;
goto v_resetjp_484_;
}
else
{
lean_inc(v_a_483_);
lean_inc(v_a_482_);
lean_dec(v___x_480_);
v___x_485_ = lean_box(0);
v_isShared_486_ = v_isSharedCheck_490_;
goto v_resetjp_484_;
}
v_resetjp_484_:
{
lean_object* v___x_488_; 
if (v_isShared_486_ == 0)
{
v___x_488_ = v___x_485_;
goto v_reusejp_487_;
}
else
{
lean_object* v_reuseFailAlloc_489_; 
v_reuseFailAlloc_489_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_489_, 0, v_a_482_);
lean_ctor_set(v_reuseFailAlloc_489_, 1, v_a_483_);
v___x_488_ = v_reuseFailAlloc_489_;
goto v_reusejp_487_;
}
v_reusejp_487_:
{
return v___x_488_;
}
}
}
}
v___jp_456_:
{
lean_object* v___x_459_; lean_object* v___x_460_; 
v___x_459_ = l_Lean_Expr_mdata___override(v_d_450_, v_e_451_);
v___x_460_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_459_, v___y_458_);
if (lean_ptr_tag(v___x_460_) == 0)
{
lean_object* v_a_461_; lean_object* v_a_462_; lean_object* v___x_464_; uint8_t v_isShared_465_; uint8_t v_isSharedCheck_470_; 
v_a_461_ = lean_ctor_get(v___x_460_, 0);
v_a_462_ = lean_ctor_get(v___x_460_, 1);
v_isSharedCheck_470_ = !lean_is_exclusive(v___x_460_);
if (v_isSharedCheck_470_ == 0)
{
v___x_464_ = v___x_460_;
v_isShared_465_ = v_isSharedCheck_470_;
goto v_resetjp_463_;
}
else
{
lean_inc(v_a_462_);
lean_inc(v_a_461_);
lean_dec(v___x_460_);
v___x_464_ = lean_box(0);
v_isShared_465_ = v_isSharedCheck_470_;
goto v_resetjp_463_;
}
v_resetjp_463_:
{
lean_object* v___x_466_; lean_object* v___x_468_; 
v___x_466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_466_, 0, v_a_461_);
lean_ctor_set(v___x_466_, 1, v___y_457_);
if (v_isShared_465_ == 0)
{
lean_ctor_set(v___x_464_, 0, v___x_466_);
v___x_468_ = v___x_464_;
goto v_reusejp_467_;
}
else
{
lean_object* v_reuseFailAlloc_469_; 
v_reuseFailAlloc_469_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_469_, 0, v___x_466_);
lean_ctor_set(v_reuseFailAlloc_469_, 1, v_a_462_);
v___x_468_ = v_reuseFailAlloc_469_;
goto v_reusejp_467_;
}
v_reusejp_467_:
{
return v___x_468_;
}
}
}
else
{
lean_object* v_a_471_; lean_object* v_a_472_; lean_object* v___x_474_; uint8_t v_isShared_475_; uint8_t v_isSharedCheck_479_; 
lean_dec_ref(v___y_457_);
v_a_471_ = lean_ctor_get(v___x_460_, 0);
v_a_472_ = lean_ctor_get(v___x_460_, 1);
v_isSharedCheck_479_ = !lean_is_exclusive(v___x_460_);
if (v_isSharedCheck_479_ == 0)
{
v___x_474_ = v___x_460_;
v_isShared_475_ = v_isSharedCheck_479_;
goto v_resetjp_473_;
}
else
{
lean_inc(v_a_472_);
lean_inc(v_a_471_);
lean_dec(v___x_460_);
v___x_474_ = lean_box(0);
v_isShared_475_ = v_isSharedCheck_479_;
goto v_resetjp_473_;
}
v_resetjp_473_:
{
lean_object* v___x_477_; 
if (v_isShared_475_ == 0)
{
v___x_477_ = v___x_474_;
goto v_reusejp_476_;
}
else
{
lean_object* v_reuseFailAlloc_478_; 
v_reuseFailAlloc_478_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_478_, 0, v_a_471_);
lean_ctor_set(v_reuseFailAlloc_478_, 1, v_a_472_);
v___x_477_ = v_reuseFailAlloc_478_;
goto v_reusejp_476_;
}
v_reusejp_476_:
{
return v___x_477_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__6___boxed(lean_object* v_d_491_, lean_object* v_e_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_){
_start:
{
uint8_t v___y_14991__boxed_497_; lean_object* v_res_498_; 
v___y_14991__boxed_497_ = lean_unbox(v___y_494_);
v_res_498_ = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__6(v_d_491_, v_e_492_, v___y_493_, v___y_14991__boxed_497_, v___y_495_, v___y_496_);
lean_dec_ref(v___y_495_);
return v_res_498_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1___closed__3(void){
_start:
{
lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; 
v___x_502_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1___closed__2));
v___x_503_ = lean_unsigned_to_nat(67u);
v___x_504_ = lean_unsigned_to_nat(35u);
v___x_505_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1___closed__1));
v___x_506_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1___closed__0));
v___x_507_ = l_mkPanicMessageWithDecl(v___x_506_, v___x_505_, v___x_504_, v___x_503_, v___x_502_);
return v___x_507_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1(lean_object* v_beginIdx_508_, lean_object* v_n_509_, lean_object* v_subst_510_, lean_object* v_e_511_, lean_object* v_offset_512_, lean_object* v_a_513_, uint8_t v_a_514_, lean_object* v_a_515_, lean_object* v_a_516_){
_start:
{
switch(lean_ptr_tag(v_e_511_))
{
case 5:
{
lean_object* v_fn_517_; lean_object* v_arg_518_; lean_object* v___x_519_; 
v_fn_517_ = lean_ctor_get(v_e_511_, 0);
v_arg_518_ = lean_ctor_get(v_e_511_, 1);
lean_inc(v_offset_512_);
lean_inc_ref(v_fn_517_);
v___x_519_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1(v_beginIdx_508_, v_n_509_, v_subst_510_, v_fn_517_, v_offset_512_, v_a_513_, v_a_514_, v_a_515_, v_a_516_);
if (lean_ptr_tag(v___x_519_) == 0)
{
lean_object* v_a_520_; lean_object* v_a_521_; lean_object* v_fst_522_; lean_object* v_snd_523_; lean_object* v___x_524_; 
v_a_520_ = lean_ctor_get(v___x_519_, 0);
lean_inc(v_a_520_);
v_a_521_ = lean_ctor_get(v___x_519_, 1);
lean_inc(v_a_521_);
lean_dec_ref_known(v___x_519_, 2);
v_fst_522_ = lean_ctor_get(v_a_520_, 0);
lean_inc(v_fst_522_);
v_snd_523_ = lean_ctor_get(v_a_520_, 1);
lean_inc(v_snd_523_);
lean_dec(v_a_520_);
lean_inc_ref(v_arg_518_);
v___x_524_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1(v_beginIdx_508_, v_n_509_, v_subst_510_, v_arg_518_, v_offset_512_, v_snd_523_, v_a_514_, v_a_515_, v_a_521_);
if (lean_ptr_tag(v___x_524_) == 0)
{
lean_object* v_a_525_; lean_object* v_a_526_; lean_object* v___x_528_; uint8_t v_isShared_529_; uint8_t v_isSharedCheck_550_; 
v_a_525_ = lean_ctor_get(v___x_524_, 0);
v_a_526_ = lean_ctor_get(v___x_524_, 1);
v_isSharedCheck_550_ = !lean_is_exclusive(v___x_524_);
if (v_isSharedCheck_550_ == 0)
{
v___x_528_ = v___x_524_;
v_isShared_529_ = v_isSharedCheck_550_;
goto v_resetjp_527_;
}
else
{
lean_inc(v_a_526_);
lean_inc(v_a_525_);
lean_dec(v___x_524_);
v___x_528_ = lean_box(0);
v_isShared_529_ = v_isSharedCheck_550_;
goto v_resetjp_527_;
}
v_resetjp_527_:
{
lean_object* v_fst_530_; lean_object* v_snd_531_; lean_object* v___x_533_; uint8_t v_isShared_534_; uint8_t v_isSharedCheck_549_; 
v_fst_530_ = lean_ctor_get(v_a_525_, 0);
v_snd_531_ = lean_ctor_get(v_a_525_, 1);
v_isSharedCheck_549_ = !lean_is_exclusive(v_a_525_);
if (v_isSharedCheck_549_ == 0)
{
v___x_533_ = v_a_525_;
v_isShared_534_ = v_isSharedCheck_549_;
goto v_resetjp_532_;
}
else
{
lean_inc(v_snd_531_);
lean_inc(v_fst_530_);
lean_dec(v_a_525_);
v___x_533_ = lean_box(0);
v_isShared_534_ = v_isSharedCheck_549_;
goto v_resetjp_532_;
}
v_resetjp_532_:
{
size_t v___x_535_; size_t v___x_536_; uint8_t v___x_537_; 
v___x_535_ = lean_ptr_addr(v_fn_517_);
v___x_536_ = lean_ptr_addr(v_fst_522_);
v___x_537_ = lean_usize_dec_eq(v___x_535_, v___x_536_);
if (v___x_537_ == 0)
{
lean_object* v___x_538_; 
lean_del_object(v___x_533_);
lean_del_object(v___x_528_);
lean_dec_ref_known(v_e_511_, 2);
v___x_538_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__2(v_fst_522_, v_fst_530_, v_snd_531_, v_a_514_, v_a_515_, v_a_526_);
return v___x_538_;
}
else
{
size_t v___x_539_; size_t v___x_540_; uint8_t v___x_541_; 
v___x_539_ = lean_ptr_addr(v_arg_518_);
v___x_540_ = lean_ptr_addr(v_fst_530_);
v___x_541_ = lean_usize_dec_eq(v___x_539_, v___x_540_);
if (v___x_541_ == 0)
{
lean_object* v___x_542_; 
lean_del_object(v___x_533_);
lean_del_object(v___x_528_);
lean_dec_ref_known(v_e_511_, 2);
v___x_542_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__2(v_fst_522_, v_fst_530_, v_snd_531_, v_a_514_, v_a_515_, v_a_526_);
return v___x_542_;
}
else
{
lean_object* v___x_544_; 
lean_dec(v_fst_530_);
lean_dec(v_fst_522_);
if (v_isShared_534_ == 0)
{
lean_ctor_set(v___x_533_, 0, v_e_511_);
v___x_544_ = v___x_533_;
goto v_reusejp_543_;
}
else
{
lean_object* v_reuseFailAlloc_548_; 
v_reuseFailAlloc_548_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_548_, 0, v_e_511_);
lean_ctor_set(v_reuseFailAlloc_548_, 1, v_snd_531_);
v___x_544_ = v_reuseFailAlloc_548_;
goto v_reusejp_543_;
}
v_reusejp_543_:
{
lean_object* v___x_546_; 
if (v_isShared_529_ == 0)
{
lean_ctor_set(v___x_528_, 0, v___x_544_);
v___x_546_ = v___x_528_;
goto v_reusejp_545_;
}
else
{
lean_object* v_reuseFailAlloc_547_; 
v_reuseFailAlloc_547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_547_, 0, v___x_544_);
lean_ctor_set(v_reuseFailAlloc_547_, 1, v_a_526_);
v___x_546_ = v_reuseFailAlloc_547_;
goto v_reusejp_545_;
}
v_reusejp_545_:
{
return v___x_546_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_522_);
lean_dec_ref_known(v_e_511_, 2);
return v___x_524_;
}
}
else
{
lean_dec_ref_known(v_e_511_, 2);
lean_dec(v_offset_512_);
return v___x_519_;
}
}
case 6:
{
lean_object* v_binderName_551_; lean_object* v_binderType_552_; lean_object* v_body_553_; uint8_t v_binderInfo_554_; lean_object* v___x_555_; 
v_binderName_551_ = lean_ctor_get(v_e_511_, 0);
v_binderType_552_ = lean_ctor_get(v_e_511_, 1);
v_body_553_ = lean_ctor_get(v_e_511_, 2);
v_binderInfo_554_ = lean_ctor_get_uint8(v_e_511_, sizeof(void*)*3 + 8);
lean_inc(v_offset_512_);
lean_inc_ref(v_binderType_552_);
v___x_555_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1(v_beginIdx_508_, v_n_509_, v_subst_510_, v_binderType_552_, v_offset_512_, v_a_513_, v_a_514_, v_a_515_, v_a_516_);
if (lean_ptr_tag(v___x_555_) == 0)
{
lean_object* v_a_556_; lean_object* v_a_557_; lean_object* v_fst_558_; lean_object* v_snd_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; 
v_a_556_ = lean_ctor_get(v___x_555_, 0);
lean_inc(v_a_556_);
v_a_557_ = lean_ctor_get(v___x_555_, 1);
lean_inc(v_a_557_);
lean_dec_ref_known(v___x_555_, 2);
v_fst_558_ = lean_ctor_get(v_a_556_, 0);
lean_inc(v_fst_558_);
v_snd_559_ = lean_ctor_get(v_a_556_, 1);
lean_inc(v_snd_559_);
lean_dec(v_a_556_);
v___x_560_ = lean_unsigned_to_nat(1u);
v___x_561_ = lean_nat_add(v_offset_512_, v___x_560_);
lean_dec(v_offset_512_);
lean_inc_ref(v_body_553_);
v___x_562_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1(v_beginIdx_508_, v_n_509_, v_subst_510_, v_body_553_, v___x_561_, v_snd_559_, v_a_514_, v_a_515_, v_a_557_);
if (lean_ptr_tag(v___x_562_) == 0)
{
lean_object* v_a_563_; lean_object* v_a_564_; lean_object* v___x_566_; uint8_t v_isShared_567_; uint8_t v_isSharedCheck_588_; 
v_a_563_ = lean_ctor_get(v___x_562_, 0);
v_a_564_ = lean_ctor_get(v___x_562_, 1);
v_isSharedCheck_588_ = !lean_is_exclusive(v___x_562_);
if (v_isSharedCheck_588_ == 0)
{
v___x_566_ = v___x_562_;
v_isShared_567_ = v_isSharedCheck_588_;
goto v_resetjp_565_;
}
else
{
lean_inc(v_a_564_);
lean_inc(v_a_563_);
lean_dec(v___x_562_);
v___x_566_ = lean_box(0);
v_isShared_567_ = v_isSharedCheck_588_;
goto v_resetjp_565_;
}
v_resetjp_565_:
{
lean_object* v_fst_568_; lean_object* v_snd_569_; lean_object* v___x_571_; uint8_t v_isShared_572_; uint8_t v_isSharedCheck_587_; 
v_fst_568_ = lean_ctor_get(v_a_563_, 0);
v_snd_569_ = lean_ctor_get(v_a_563_, 1);
v_isSharedCheck_587_ = !lean_is_exclusive(v_a_563_);
if (v_isSharedCheck_587_ == 0)
{
v___x_571_ = v_a_563_;
v_isShared_572_ = v_isSharedCheck_587_;
goto v_resetjp_570_;
}
else
{
lean_inc(v_snd_569_);
lean_inc(v_fst_568_);
lean_dec(v_a_563_);
v___x_571_ = lean_box(0);
v_isShared_572_ = v_isSharedCheck_587_;
goto v_resetjp_570_;
}
v_resetjp_570_:
{
size_t v___x_573_; size_t v___x_574_; uint8_t v___x_575_; 
v___x_573_ = lean_ptr_addr(v_binderType_552_);
v___x_574_ = lean_ptr_addr(v_fst_558_);
v___x_575_ = lean_usize_dec_eq(v___x_573_, v___x_574_);
if (v___x_575_ == 0)
{
lean_object* v___x_576_; 
lean_inc(v_binderName_551_);
lean_del_object(v___x_571_);
lean_del_object(v___x_566_);
lean_dec_ref_known(v_e_511_, 3);
v___x_576_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__3(v_binderName_551_, v_binderInfo_554_, v_fst_558_, v_fst_568_, v_snd_569_, v_a_514_, v_a_515_, v_a_564_);
return v___x_576_;
}
else
{
size_t v___x_577_; size_t v___x_578_; uint8_t v___x_579_; 
v___x_577_ = lean_ptr_addr(v_body_553_);
v___x_578_ = lean_ptr_addr(v_fst_568_);
v___x_579_ = lean_usize_dec_eq(v___x_577_, v___x_578_);
if (v___x_579_ == 0)
{
lean_object* v___x_580_; 
lean_inc(v_binderName_551_);
lean_del_object(v___x_571_);
lean_del_object(v___x_566_);
lean_dec_ref_known(v_e_511_, 3);
v___x_580_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__3(v_binderName_551_, v_binderInfo_554_, v_fst_558_, v_fst_568_, v_snd_569_, v_a_514_, v_a_515_, v_a_564_);
return v___x_580_;
}
else
{
lean_object* v___x_582_; 
lean_dec(v_fst_568_);
lean_dec(v_fst_558_);
if (v_isShared_572_ == 0)
{
lean_ctor_set(v___x_571_, 0, v_e_511_);
v___x_582_ = v___x_571_;
goto v_reusejp_581_;
}
else
{
lean_object* v_reuseFailAlloc_586_; 
v_reuseFailAlloc_586_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_586_, 0, v_e_511_);
lean_ctor_set(v_reuseFailAlloc_586_, 1, v_snd_569_);
v___x_582_ = v_reuseFailAlloc_586_;
goto v_reusejp_581_;
}
v_reusejp_581_:
{
lean_object* v___x_584_; 
if (v_isShared_567_ == 0)
{
lean_ctor_set(v___x_566_, 0, v___x_582_);
v___x_584_ = v___x_566_;
goto v_reusejp_583_;
}
else
{
lean_object* v_reuseFailAlloc_585_; 
v_reuseFailAlloc_585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_585_, 0, v___x_582_);
lean_ctor_set(v_reuseFailAlloc_585_, 1, v_a_564_);
v___x_584_ = v_reuseFailAlloc_585_;
goto v_reusejp_583_;
}
v_reusejp_583_:
{
return v___x_584_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_558_);
lean_dec_ref_known(v_e_511_, 3);
return v___x_562_;
}
}
else
{
lean_dec_ref_known(v_e_511_, 3);
lean_dec(v_offset_512_);
return v___x_555_;
}
}
case 7:
{
lean_object* v_binderName_589_; lean_object* v_binderType_590_; lean_object* v_body_591_; uint8_t v_binderInfo_592_; lean_object* v___x_593_; 
v_binderName_589_ = lean_ctor_get(v_e_511_, 0);
v_binderType_590_ = lean_ctor_get(v_e_511_, 1);
v_body_591_ = lean_ctor_get(v_e_511_, 2);
v_binderInfo_592_ = lean_ctor_get_uint8(v_e_511_, sizeof(void*)*3 + 8);
lean_inc(v_offset_512_);
lean_inc_ref(v_binderType_590_);
v___x_593_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1(v_beginIdx_508_, v_n_509_, v_subst_510_, v_binderType_590_, v_offset_512_, v_a_513_, v_a_514_, v_a_515_, v_a_516_);
if (lean_ptr_tag(v___x_593_) == 0)
{
lean_object* v_a_594_; lean_object* v_a_595_; lean_object* v_fst_596_; lean_object* v_snd_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; 
v_a_594_ = lean_ctor_get(v___x_593_, 0);
lean_inc(v_a_594_);
v_a_595_ = lean_ctor_get(v___x_593_, 1);
lean_inc(v_a_595_);
lean_dec_ref_known(v___x_593_, 2);
v_fst_596_ = lean_ctor_get(v_a_594_, 0);
lean_inc(v_fst_596_);
v_snd_597_ = lean_ctor_get(v_a_594_, 1);
lean_inc(v_snd_597_);
lean_dec(v_a_594_);
v___x_598_ = lean_unsigned_to_nat(1u);
v___x_599_ = lean_nat_add(v_offset_512_, v___x_598_);
lean_dec(v_offset_512_);
lean_inc_ref(v_body_591_);
v___x_600_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1(v_beginIdx_508_, v_n_509_, v_subst_510_, v_body_591_, v___x_599_, v_snd_597_, v_a_514_, v_a_515_, v_a_595_);
if (lean_ptr_tag(v___x_600_) == 0)
{
lean_object* v_a_601_; lean_object* v_a_602_; lean_object* v___x_604_; uint8_t v_isShared_605_; uint8_t v_isSharedCheck_626_; 
v_a_601_ = lean_ctor_get(v___x_600_, 0);
v_a_602_ = lean_ctor_get(v___x_600_, 1);
v_isSharedCheck_626_ = !lean_is_exclusive(v___x_600_);
if (v_isSharedCheck_626_ == 0)
{
v___x_604_ = v___x_600_;
v_isShared_605_ = v_isSharedCheck_626_;
goto v_resetjp_603_;
}
else
{
lean_inc(v_a_602_);
lean_inc(v_a_601_);
lean_dec(v___x_600_);
v___x_604_ = lean_box(0);
v_isShared_605_ = v_isSharedCheck_626_;
goto v_resetjp_603_;
}
v_resetjp_603_:
{
lean_object* v_fst_606_; lean_object* v_snd_607_; lean_object* v___x_609_; uint8_t v_isShared_610_; uint8_t v_isSharedCheck_625_; 
v_fst_606_ = lean_ctor_get(v_a_601_, 0);
v_snd_607_ = lean_ctor_get(v_a_601_, 1);
v_isSharedCheck_625_ = !lean_is_exclusive(v_a_601_);
if (v_isSharedCheck_625_ == 0)
{
v___x_609_ = v_a_601_;
v_isShared_610_ = v_isSharedCheck_625_;
goto v_resetjp_608_;
}
else
{
lean_inc(v_snd_607_);
lean_inc(v_fst_606_);
lean_dec(v_a_601_);
v___x_609_ = lean_box(0);
v_isShared_610_ = v_isSharedCheck_625_;
goto v_resetjp_608_;
}
v_resetjp_608_:
{
size_t v___x_611_; size_t v___x_612_; uint8_t v___x_613_; 
v___x_611_ = lean_ptr_addr(v_binderType_590_);
v___x_612_ = lean_ptr_addr(v_fst_596_);
v___x_613_ = lean_usize_dec_eq(v___x_611_, v___x_612_);
if (v___x_613_ == 0)
{
lean_object* v___x_614_; 
lean_inc(v_binderName_589_);
lean_del_object(v___x_609_);
lean_del_object(v___x_604_);
lean_dec_ref_known(v_e_511_, 3);
v___x_614_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__4(v_binderName_589_, v_binderInfo_592_, v_fst_596_, v_fst_606_, v_snd_607_, v_a_514_, v_a_515_, v_a_602_);
return v___x_614_;
}
else
{
size_t v___x_615_; size_t v___x_616_; uint8_t v___x_617_; 
v___x_615_ = lean_ptr_addr(v_body_591_);
v___x_616_ = lean_ptr_addr(v_fst_606_);
v___x_617_ = lean_usize_dec_eq(v___x_615_, v___x_616_);
if (v___x_617_ == 0)
{
lean_object* v___x_618_; 
lean_inc(v_binderName_589_);
lean_del_object(v___x_609_);
lean_del_object(v___x_604_);
lean_dec_ref_known(v_e_511_, 3);
v___x_618_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__4(v_binderName_589_, v_binderInfo_592_, v_fst_596_, v_fst_606_, v_snd_607_, v_a_514_, v_a_515_, v_a_602_);
return v___x_618_;
}
else
{
lean_object* v___x_620_; 
lean_dec(v_fst_606_);
lean_dec(v_fst_596_);
if (v_isShared_610_ == 0)
{
lean_ctor_set(v___x_609_, 0, v_e_511_);
v___x_620_ = v___x_609_;
goto v_reusejp_619_;
}
else
{
lean_object* v_reuseFailAlloc_624_; 
v_reuseFailAlloc_624_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_624_, 0, v_e_511_);
lean_ctor_set(v_reuseFailAlloc_624_, 1, v_snd_607_);
v___x_620_ = v_reuseFailAlloc_624_;
goto v_reusejp_619_;
}
v_reusejp_619_:
{
lean_object* v___x_622_; 
if (v_isShared_605_ == 0)
{
lean_ctor_set(v___x_604_, 0, v___x_620_);
v___x_622_ = v___x_604_;
goto v_reusejp_621_;
}
else
{
lean_object* v_reuseFailAlloc_623_; 
v_reuseFailAlloc_623_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_623_, 0, v___x_620_);
lean_ctor_set(v_reuseFailAlloc_623_, 1, v_a_602_);
v___x_622_ = v_reuseFailAlloc_623_;
goto v_reusejp_621_;
}
v_reusejp_621_:
{
return v___x_622_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_596_);
lean_dec_ref_known(v_e_511_, 3);
return v___x_600_;
}
}
else
{
lean_dec_ref_known(v_e_511_, 3);
lean_dec(v_offset_512_);
return v___x_593_;
}
}
case 8:
{
lean_object* v_declName_627_; lean_object* v_type_628_; lean_object* v_value_629_; lean_object* v_body_630_; uint8_t v_nondep_631_; lean_object* v___x_632_; 
v_declName_627_ = lean_ctor_get(v_e_511_, 0);
v_type_628_ = lean_ctor_get(v_e_511_, 1);
v_value_629_ = lean_ctor_get(v_e_511_, 2);
v_body_630_ = lean_ctor_get(v_e_511_, 3);
v_nondep_631_ = lean_ctor_get_uint8(v_e_511_, sizeof(void*)*4 + 8);
lean_inc(v_offset_512_);
lean_inc_ref(v_type_628_);
v___x_632_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1(v_beginIdx_508_, v_n_509_, v_subst_510_, v_type_628_, v_offset_512_, v_a_513_, v_a_514_, v_a_515_, v_a_516_);
if (lean_ptr_tag(v___x_632_) == 0)
{
lean_object* v_a_633_; lean_object* v_a_634_; lean_object* v_fst_635_; lean_object* v_snd_636_; lean_object* v___x_637_; 
v_a_633_ = lean_ctor_get(v___x_632_, 0);
lean_inc(v_a_633_);
v_a_634_ = lean_ctor_get(v___x_632_, 1);
lean_inc(v_a_634_);
lean_dec_ref_known(v___x_632_, 2);
v_fst_635_ = lean_ctor_get(v_a_633_, 0);
lean_inc(v_fst_635_);
v_snd_636_ = lean_ctor_get(v_a_633_, 1);
lean_inc(v_snd_636_);
lean_dec(v_a_633_);
lean_inc(v_offset_512_);
lean_inc_ref(v_value_629_);
v___x_637_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1(v_beginIdx_508_, v_n_509_, v_subst_510_, v_value_629_, v_offset_512_, v_snd_636_, v_a_514_, v_a_515_, v_a_634_);
if (lean_ptr_tag(v___x_637_) == 0)
{
lean_object* v_a_638_; lean_object* v_a_639_; lean_object* v_fst_640_; lean_object* v_snd_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; 
v_a_638_ = lean_ctor_get(v___x_637_, 0);
lean_inc(v_a_638_);
v_a_639_ = lean_ctor_get(v___x_637_, 1);
lean_inc(v_a_639_);
lean_dec_ref_known(v___x_637_, 2);
v_fst_640_ = lean_ctor_get(v_a_638_, 0);
lean_inc(v_fst_640_);
v_snd_641_ = lean_ctor_get(v_a_638_, 1);
lean_inc(v_snd_641_);
lean_dec(v_a_638_);
v___x_642_ = lean_unsigned_to_nat(1u);
v___x_643_ = lean_nat_add(v_offset_512_, v___x_642_);
lean_dec(v_offset_512_);
lean_inc_ref(v_body_630_);
v___x_644_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1(v_beginIdx_508_, v_n_509_, v_subst_510_, v_body_630_, v___x_643_, v_snd_641_, v_a_514_, v_a_515_, v_a_639_);
if (lean_ptr_tag(v___x_644_) == 0)
{
lean_object* v_a_645_; lean_object* v_a_646_; lean_object* v___x_648_; uint8_t v_isShared_649_; uint8_t v_isSharedCheck_674_; 
v_a_645_ = lean_ctor_get(v___x_644_, 0);
v_a_646_ = lean_ctor_get(v___x_644_, 1);
v_isSharedCheck_674_ = !lean_is_exclusive(v___x_644_);
if (v_isSharedCheck_674_ == 0)
{
v___x_648_ = v___x_644_;
v_isShared_649_ = v_isSharedCheck_674_;
goto v_resetjp_647_;
}
else
{
lean_inc(v_a_646_);
lean_inc(v_a_645_);
lean_dec(v___x_644_);
v___x_648_ = lean_box(0);
v_isShared_649_ = v_isSharedCheck_674_;
goto v_resetjp_647_;
}
v_resetjp_647_:
{
lean_object* v_fst_650_; lean_object* v_snd_651_; lean_object* v___x_653_; uint8_t v_isShared_654_; uint8_t v_isSharedCheck_673_; 
v_fst_650_ = lean_ctor_get(v_a_645_, 0);
v_snd_651_ = lean_ctor_get(v_a_645_, 1);
v_isSharedCheck_673_ = !lean_is_exclusive(v_a_645_);
if (v_isSharedCheck_673_ == 0)
{
v___x_653_ = v_a_645_;
v_isShared_654_ = v_isSharedCheck_673_;
goto v_resetjp_652_;
}
else
{
lean_inc(v_snd_651_);
lean_inc(v_fst_650_);
lean_dec(v_a_645_);
v___x_653_ = lean_box(0);
v_isShared_654_ = v_isSharedCheck_673_;
goto v_resetjp_652_;
}
v_resetjp_652_:
{
size_t v___x_655_; size_t v___x_656_; uint8_t v___x_657_; 
v___x_655_ = lean_ptr_addr(v_type_628_);
v___x_656_ = lean_ptr_addr(v_fst_635_);
v___x_657_ = lean_usize_dec_eq(v___x_655_, v___x_656_);
if (v___x_657_ == 0)
{
lean_object* v___x_658_; 
lean_inc(v_declName_627_);
lean_del_object(v___x_653_);
lean_del_object(v___x_648_);
lean_dec_ref_known(v_e_511_, 4);
v___x_658_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__5(v_declName_627_, v_fst_635_, v_fst_640_, v_fst_650_, v_nondep_631_, v_snd_651_, v_a_514_, v_a_515_, v_a_646_);
return v___x_658_;
}
else
{
size_t v___x_659_; size_t v___x_660_; uint8_t v___x_661_; 
v___x_659_ = lean_ptr_addr(v_value_629_);
v___x_660_ = lean_ptr_addr(v_fst_640_);
v___x_661_ = lean_usize_dec_eq(v___x_659_, v___x_660_);
if (v___x_661_ == 0)
{
lean_object* v___x_662_; 
lean_inc(v_declName_627_);
lean_del_object(v___x_653_);
lean_del_object(v___x_648_);
lean_dec_ref_known(v_e_511_, 4);
v___x_662_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__5(v_declName_627_, v_fst_635_, v_fst_640_, v_fst_650_, v_nondep_631_, v_snd_651_, v_a_514_, v_a_515_, v_a_646_);
return v___x_662_;
}
else
{
size_t v___x_663_; size_t v___x_664_; uint8_t v___x_665_; 
v___x_663_ = lean_ptr_addr(v_body_630_);
v___x_664_ = lean_ptr_addr(v_fst_650_);
v___x_665_ = lean_usize_dec_eq(v___x_663_, v___x_664_);
if (v___x_665_ == 0)
{
lean_object* v___x_666_; 
lean_inc(v_declName_627_);
lean_del_object(v___x_653_);
lean_del_object(v___x_648_);
lean_dec_ref_known(v_e_511_, 4);
v___x_666_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__5(v_declName_627_, v_fst_635_, v_fst_640_, v_fst_650_, v_nondep_631_, v_snd_651_, v_a_514_, v_a_515_, v_a_646_);
return v___x_666_;
}
else
{
lean_object* v___x_668_; 
lean_dec(v_fst_650_);
lean_dec(v_fst_640_);
lean_dec(v_fst_635_);
if (v_isShared_654_ == 0)
{
lean_ctor_set(v___x_653_, 0, v_e_511_);
v___x_668_ = v___x_653_;
goto v_reusejp_667_;
}
else
{
lean_object* v_reuseFailAlloc_672_; 
v_reuseFailAlloc_672_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_672_, 0, v_e_511_);
lean_ctor_set(v_reuseFailAlloc_672_, 1, v_snd_651_);
v___x_668_ = v_reuseFailAlloc_672_;
goto v_reusejp_667_;
}
v_reusejp_667_:
{
lean_object* v___x_670_; 
if (v_isShared_649_ == 0)
{
lean_ctor_set(v___x_648_, 0, v___x_668_);
v___x_670_ = v___x_648_;
goto v_reusejp_669_;
}
else
{
lean_object* v_reuseFailAlloc_671_; 
v_reuseFailAlloc_671_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_671_, 0, v___x_668_);
lean_ctor_set(v_reuseFailAlloc_671_, 1, v_a_646_);
v___x_670_ = v_reuseFailAlloc_671_;
goto v_reusejp_669_;
}
v_reusejp_669_:
{
return v___x_670_;
}
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_640_);
lean_dec(v_fst_635_);
lean_dec_ref_known(v_e_511_, 4);
return v___x_644_;
}
}
else
{
lean_dec(v_fst_635_);
lean_dec_ref_known(v_e_511_, 4);
lean_dec(v_offset_512_);
return v___x_637_;
}
}
else
{
lean_dec_ref_known(v_e_511_, 4);
lean_dec(v_offset_512_);
return v___x_632_;
}
}
case 10:
{
lean_object* v_data_675_; lean_object* v_expr_676_; lean_object* v___x_677_; 
v_data_675_ = lean_ctor_get(v_e_511_, 0);
v_expr_676_ = lean_ctor_get(v_e_511_, 1);
lean_inc_ref(v_expr_676_);
v___x_677_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1(v_beginIdx_508_, v_n_509_, v_subst_510_, v_expr_676_, v_offset_512_, v_a_513_, v_a_514_, v_a_515_, v_a_516_);
if (lean_ptr_tag(v___x_677_) == 0)
{
lean_object* v_a_678_; lean_object* v_a_679_; lean_object* v___x_681_; uint8_t v_isShared_682_; uint8_t v_isSharedCheck_699_; 
v_a_678_ = lean_ctor_get(v___x_677_, 0);
v_a_679_ = lean_ctor_get(v___x_677_, 1);
v_isSharedCheck_699_ = !lean_is_exclusive(v___x_677_);
if (v_isSharedCheck_699_ == 0)
{
v___x_681_ = v___x_677_;
v_isShared_682_ = v_isSharedCheck_699_;
goto v_resetjp_680_;
}
else
{
lean_inc(v_a_679_);
lean_inc(v_a_678_);
lean_dec(v___x_677_);
v___x_681_ = lean_box(0);
v_isShared_682_ = v_isSharedCheck_699_;
goto v_resetjp_680_;
}
v_resetjp_680_:
{
lean_object* v_fst_683_; lean_object* v_snd_684_; lean_object* v___x_686_; uint8_t v_isShared_687_; uint8_t v_isSharedCheck_698_; 
v_fst_683_ = lean_ctor_get(v_a_678_, 0);
v_snd_684_ = lean_ctor_get(v_a_678_, 1);
v_isSharedCheck_698_ = !lean_is_exclusive(v_a_678_);
if (v_isSharedCheck_698_ == 0)
{
v___x_686_ = v_a_678_;
v_isShared_687_ = v_isSharedCheck_698_;
goto v_resetjp_685_;
}
else
{
lean_inc(v_snd_684_);
lean_inc(v_fst_683_);
lean_dec(v_a_678_);
v___x_686_ = lean_box(0);
v_isShared_687_ = v_isSharedCheck_698_;
goto v_resetjp_685_;
}
v_resetjp_685_:
{
size_t v___x_688_; size_t v___x_689_; uint8_t v___x_690_; 
v___x_688_ = lean_ptr_addr(v_expr_676_);
v___x_689_ = lean_ptr_addr(v_fst_683_);
v___x_690_ = lean_usize_dec_eq(v___x_688_, v___x_689_);
if (v___x_690_ == 0)
{
lean_object* v___x_691_; 
lean_inc(v_data_675_);
lean_del_object(v___x_686_);
lean_del_object(v___x_681_);
lean_dec_ref_known(v_e_511_, 2);
v___x_691_ = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__6(v_data_675_, v_fst_683_, v_snd_684_, v_a_514_, v_a_515_, v_a_679_);
return v___x_691_;
}
else
{
lean_object* v___x_693_; 
lean_dec(v_fst_683_);
if (v_isShared_687_ == 0)
{
lean_ctor_set(v___x_686_, 0, v_e_511_);
v___x_693_ = v___x_686_;
goto v_reusejp_692_;
}
else
{
lean_object* v_reuseFailAlloc_697_; 
v_reuseFailAlloc_697_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_697_, 0, v_e_511_);
lean_ctor_set(v_reuseFailAlloc_697_, 1, v_snd_684_);
v___x_693_ = v_reuseFailAlloc_697_;
goto v_reusejp_692_;
}
v_reusejp_692_:
{
lean_object* v___x_695_; 
if (v_isShared_682_ == 0)
{
lean_ctor_set(v___x_681_, 0, v___x_693_);
v___x_695_ = v___x_681_;
goto v_reusejp_694_;
}
else
{
lean_object* v_reuseFailAlloc_696_; 
v_reuseFailAlloc_696_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_696_, 0, v___x_693_);
lean_ctor_set(v_reuseFailAlloc_696_, 1, v_a_679_);
v___x_695_ = v_reuseFailAlloc_696_;
goto v_reusejp_694_;
}
v_reusejp_694_:
{
return v___x_695_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_511_, 2);
return v___x_677_;
}
}
case 11:
{
lean_object* v_typeName_700_; lean_object* v_idx_701_; lean_object* v_struct_702_; lean_object* v___x_703_; 
v_typeName_700_ = lean_ctor_get(v_e_511_, 0);
v_idx_701_ = lean_ctor_get(v_e_511_, 1);
v_struct_702_ = lean_ctor_get(v_e_511_, 2);
lean_inc_ref(v_struct_702_);
v___x_703_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1(v_beginIdx_508_, v_n_509_, v_subst_510_, v_struct_702_, v_offset_512_, v_a_513_, v_a_514_, v_a_515_, v_a_516_);
if (lean_ptr_tag(v___x_703_) == 0)
{
lean_object* v_a_704_; lean_object* v_a_705_; lean_object* v___x_707_; uint8_t v_isShared_708_; uint8_t v_isSharedCheck_725_; 
v_a_704_ = lean_ctor_get(v___x_703_, 0);
v_a_705_ = lean_ctor_get(v___x_703_, 1);
v_isSharedCheck_725_ = !lean_is_exclusive(v___x_703_);
if (v_isSharedCheck_725_ == 0)
{
v___x_707_ = v___x_703_;
v_isShared_708_ = v_isSharedCheck_725_;
goto v_resetjp_706_;
}
else
{
lean_inc(v_a_705_);
lean_inc(v_a_704_);
lean_dec(v___x_703_);
v___x_707_ = lean_box(0);
v_isShared_708_ = v_isSharedCheck_725_;
goto v_resetjp_706_;
}
v_resetjp_706_:
{
lean_object* v_fst_709_; lean_object* v_snd_710_; lean_object* v___x_712_; uint8_t v_isShared_713_; uint8_t v_isSharedCheck_724_; 
v_fst_709_ = lean_ctor_get(v_a_704_, 0);
v_snd_710_ = lean_ctor_get(v_a_704_, 1);
v_isSharedCheck_724_ = !lean_is_exclusive(v_a_704_);
if (v_isSharedCheck_724_ == 0)
{
v___x_712_ = v_a_704_;
v_isShared_713_ = v_isSharedCheck_724_;
goto v_resetjp_711_;
}
else
{
lean_inc(v_snd_710_);
lean_inc(v_fst_709_);
lean_dec(v_a_704_);
v___x_712_ = lean_box(0);
v_isShared_713_ = v_isSharedCheck_724_;
goto v_resetjp_711_;
}
v_resetjp_711_:
{
size_t v___x_714_; size_t v___x_715_; uint8_t v___x_716_; 
v___x_714_ = lean_ptr_addr(v_struct_702_);
v___x_715_ = lean_ptr_addr(v_fst_709_);
v___x_716_ = lean_usize_dec_eq(v___x_714_, v___x_715_);
if (v___x_716_ == 0)
{
lean_object* v___x_717_; 
lean_inc(v_idx_701_);
lean_inc(v_typeName_700_);
lean_del_object(v___x_712_);
lean_del_object(v___x_707_);
lean_dec_ref_known(v_e_511_, 3);
v___x_717_ = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__7(v_typeName_700_, v_idx_701_, v_fst_709_, v_snd_710_, v_a_514_, v_a_515_, v_a_705_);
return v___x_717_;
}
else
{
lean_object* v___x_719_; 
lean_dec(v_fst_709_);
if (v_isShared_713_ == 0)
{
lean_ctor_set(v___x_712_, 0, v_e_511_);
v___x_719_ = v___x_712_;
goto v_reusejp_718_;
}
else
{
lean_object* v_reuseFailAlloc_723_; 
v_reuseFailAlloc_723_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_723_, 0, v_e_511_);
lean_ctor_set(v_reuseFailAlloc_723_, 1, v_snd_710_);
v___x_719_ = v_reuseFailAlloc_723_;
goto v_reusejp_718_;
}
v_reusejp_718_:
{
lean_object* v___x_721_; 
if (v_isShared_708_ == 0)
{
lean_ctor_set(v___x_707_, 0, v___x_719_);
v___x_721_ = v___x_707_;
goto v_reusejp_720_;
}
else
{
lean_object* v_reuseFailAlloc_722_; 
v_reuseFailAlloc_722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_722_, 0, v___x_719_);
lean_ctor_set(v_reuseFailAlloc_722_, 1, v_a_705_);
v___x_721_ = v_reuseFailAlloc_722_;
goto v_reusejp_720_;
}
v_reusejp_720_:
{
return v___x_721_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_511_, 3);
return v___x_703_;
}
}
default: 
{
lean_object* v___x_726_; lean_object* v___x_727_; 
lean_dec(v_offset_512_);
lean_dec_ref(v_e_511_);
v___x_726_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1___closed__3, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1___closed__3_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1___closed__3);
v___x_727_ = l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8(v___x_726_, v_a_513_, v_a_514_, v_a_515_, v_a_516_);
return v___x_727_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1(lean_object* v_beginIdx_728_, lean_object* v_n_729_, lean_object* v_subst_730_, lean_object* v_e_731_, lean_object* v_offset_732_, lean_object* v_a_733_, uint8_t v_a_734_, lean_object* v_a_735_, lean_object* v_a_736_){
_start:
{
lean_object* v_key_737_; lean_object* v___x_738_; 
lean_inc(v_offset_732_);
lean_inc_ref(v_e_731_);
v_key_737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_key_737_, 0, v_e_731_);
lean_ctor_set(v_key_737_, 1, v_offset_732_);
v___x_738_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1_spec__3___redArg(v_a_733_, v_key_737_);
if (lean_obj_tag(v___x_738_) == 1)
{
lean_object* v_val_739_; lean_object* v___x_740_; lean_object* v___x_741_; 
lean_dec_ref_known(v_key_737_, 2);
lean_dec(v_offset_732_);
lean_dec_ref(v_e_731_);
v_val_739_ = lean_ctor_get(v___x_738_, 0);
lean_inc(v_val_739_);
lean_dec_ref_known(v___x_738_, 1);
v___x_740_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_740_, 0, v_val_739_);
lean_ctor_set(v___x_740_, 1, v_a_733_);
v___x_741_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_741_, 0, v___x_740_);
lean_ctor_set(v___x_741_, 1, v_a_736_);
return v___x_741_;
}
else
{
lean_object* v_s_u2081_742_; 
lean_dec(v___x_738_);
v_s_u2081_742_ = lean_nat_add(v_beginIdx_728_, v_offset_732_);
switch(lean_ptr_tag(v_e_731_))
{
case 0:
{
lean_object* v_deBruijnIndex_743_; uint8_t v___x_744_; 
v_deBruijnIndex_743_ = lean_ctor_get(v_e_731_, 0);
v___x_744_ = lean_nat_dec_le(v_s_u2081_742_, v_deBruijnIndex_743_);
lean_dec(v_s_u2081_742_);
if (v___x_744_ == 0)
{
lean_object* v___x_745_; 
lean_dec(v_offset_732_);
v___x_745_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_737_, v_e_731_, v_a_733_, v_a_734_, v_a_735_, v_a_736_);
return v___x_745_;
}
else
{
lean_object* v___x_746_; uint8_t v___x_747_; 
lean_inc(v_deBruijnIndex_743_);
lean_dec_ref_known(v_e_731_, 1);
v___x_746_ = lean_nat_add(v_offset_732_, v_n_729_);
v___x_747_ = lean_nat_dec_lt(v_deBruijnIndex_743_, v___x_746_);
lean_dec(v___x_746_);
if (v___x_747_ == 0)
{
lean_object* v___x_748_; lean_object* v___x_749_; 
lean_dec(v_offset_732_);
v___x_748_ = lean_nat_sub(v_deBruijnIndex_743_, v_n_729_);
lean_dec(v_deBruijnIndex_743_);
v___x_749_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__0___redArg(v___x_748_, v_a_736_);
if (lean_ptr_tag(v___x_749_) == 0)
{
lean_object* v_a_750_; lean_object* v_a_751_; lean_object* v___x_752_; 
v_a_750_ = lean_ctor_get(v___x_749_, 0);
lean_inc(v_a_750_);
v_a_751_ = lean_ctor_get(v___x_749_, 1);
lean_inc(v_a_751_);
lean_dec_ref_known(v___x_749_, 2);
v___x_752_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_737_, v_a_750_, v_a_733_, v_a_734_, v_a_735_, v_a_751_);
return v___x_752_;
}
else
{
lean_object* v_a_753_; lean_object* v_a_754_; lean_object* v___x_756_; uint8_t v_isShared_757_; uint8_t v_isSharedCheck_761_; 
lean_dec_ref_known(v_key_737_, 2);
lean_dec_ref(v_a_733_);
v_a_753_ = lean_ctor_get(v___x_749_, 0);
v_a_754_ = lean_ctor_get(v___x_749_, 1);
v_isSharedCheck_761_ = !lean_is_exclusive(v___x_749_);
if (v_isSharedCheck_761_ == 0)
{
v___x_756_ = v___x_749_;
v_isShared_757_ = v_isSharedCheck_761_;
goto v_resetjp_755_;
}
else
{
lean_inc(v_a_754_);
lean_inc(v_a_753_);
lean_dec(v___x_749_);
v___x_756_ = lean_box(0);
v_isShared_757_ = v_isSharedCheck_761_;
goto v_resetjp_755_;
}
v_resetjp_755_:
{
lean_object* v___x_759_; 
if (v_isShared_757_ == 0)
{
v___x_759_ = v___x_756_;
goto v_reusejp_758_;
}
else
{
lean_object* v_reuseFailAlloc_760_; 
v_reuseFailAlloc_760_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_760_, 0, v_a_753_);
lean_ctor_set(v_reuseFailAlloc_760_, 1, v_a_754_);
v___x_759_ = v_reuseFailAlloc_760_;
goto v_reusejp_758_;
}
v_reusejp_758_:
{
return v___x_759_;
}
}
}
}
else
{
lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v_v_766_; lean_object* v___x_767_; lean_object* v___x_768_; 
v___x_762_ = lean_nat_sub(v_deBruijnIndex_743_, v_offset_732_);
lean_dec(v_deBruijnIndex_743_);
v___x_763_ = lean_nat_sub(v_n_729_, v___x_762_);
lean_dec(v___x_762_);
v___x_764_ = lean_unsigned_to_nat(1u);
v___x_765_ = lean_nat_sub(v___x_763_, v___x_764_);
lean_dec(v___x_763_);
v_v_766_ = lean_array_fget_borrowed(v_subst_730_, v___x_765_);
lean_dec(v___x_765_);
v___x_767_ = lean_unsigned_to_nat(0u);
lean_inc(v_v_766_);
v___x_768_ = l_Lean_Meta_Sym_liftLooseBVarsS_x27(v_v_766_, v___x_767_, v_offset_732_, v_a_734_, v_a_735_, v_a_736_);
lean_dec(v_offset_732_);
if (lean_ptr_tag(v___x_768_) == 0)
{
lean_object* v_a_769_; lean_object* v_a_770_; lean_object* v___x_771_; 
v_a_769_ = lean_ctor_get(v___x_768_, 0);
lean_inc(v_a_769_);
v_a_770_ = lean_ctor_get(v___x_768_, 1);
lean_inc(v_a_770_);
lean_dec_ref_known(v___x_768_, 2);
v___x_771_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_737_, v_a_769_, v_a_733_, v_a_734_, v_a_735_, v_a_770_);
return v___x_771_;
}
else
{
lean_object* v_a_772_; lean_object* v_a_773_; lean_object* v___x_775_; uint8_t v_isShared_776_; uint8_t v_isSharedCheck_780_; 
lean_dec_ref_known(v_key_737_, 2);
lean_dec_ref(v_a_733_);
v_a_772_ = lean_ctor_get(v___x_768_, 0);
v_a_773_ = lean_ctor_get(v___x_768_, 1);
v_isSharedCheck_780_ = !lean_is_exclusive(v___x_768_);
if (v_isSharedCheck_780_ == 0)
{
v___x_775_ = v___x_768_;
v_isShared_776_ = v_isSharedCheck_780_;
goto v_resetjp_774_;
}
else
{
lean_inc(v_a_773_);
lean_inc(v_a_772_);
lean_dec(v___x_768_);
v___x_775_ = lean_box(0);
v_isShared_776_ = v_isSharedCheck_780_;
goto v_resetjp_774_;
}
v_resetjp_774_:
{
lean_object* v___x_778_; 
if (v_isShared_776_ == 0)
{
v___x_778_ = v___x_775_;
goto v_reusejp_777_;
}
else
{
lean_object* v_reuseFailAlloc_779_; 
v_reuseFailAlloc_779_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_779_, 0, v_a_772_);
lean_ctor_set(v_reuseFailAlloc_779_, 1, v_a_773_);
v___x_778_ = v_reuseFailAlloc_779_;
goto v_reusejp_777_;
}
v_reusejp_777_:
{
return v___x_778_;
}
}
}
}
}
}
case 9:
{
lean_object* v___x_781_; 
lean_dec(v_s_u2081_742_);
lean_dec(v_offset_732_);
v___x_781_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_737_, v_e_731_, v_a_733_, v_a_734_, v_a_735_, v_a_736_);
return v___x_781_;
}
case 2:
{
lean_object* v___x_782_; 
lean_dec(v_s_u2081_742_);
lean_dec(v_offset_732_);
v___x_782_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_737_, v_e_731_, v_a_733_, v_a_734_, v_a_735_, v_a_736_);
return v___x_782_;
}
case 1:
{
lean_object* v___x_783_; 
lean_dec(v_s_u2081_742_);
lean_dec(v_offset_732_);
v___x_783_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_737_, v_e_731_, v_a_733_, v_a_734_, v_a_735_, v_a_736_);
return v___x_783_;
}
case 4:
{
lean_object* v___x_784_; 
lean_dec(v_s_u2081_742_);
lean_dec(v_offset_732_);
v___x_784_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_737_, v_e_731_, v_a_733_, v_a_734_, v_a_735_, v_a_736_);
return v___x_784_;
}
case 3:
{
lean_object* v___x_785_; 
lean_dec(v_s_u2081_742_);
lean_dec(v_offset_732_);
v___x_785_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_737_, v_e_731_, v_a_733_, v_a_734_, v_a_735_, v_a_736_);
return v___x_785_;
}
default: 
{
lean_object* v___x_786_; uint8_t v___x_787_; 
v___x_786_ = l_Lean_Expr_looseBVarRange(v_e_731_);
v___x_787_ = lean_nat_dec_le(v___x_786_, v_s_u2081_742_);
lean_dec(v_s_u2081_742_);
lean_dec(v___x_786_);
if (v___x_787_ == 0)
{
switch(lean_ptr_tag(v_e_731_))
{
case 9:
{
lean_object* v___x_788_; 
lean_dec(v_offset_732_);
v___x_788_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_737_, v_e_731_, v_a_733_, v_a_734_, v_a_735_, v_a_736_);
return v___x_788_;
}
case 2:
{
lean_object* v___x_789_; 
lean_dec(v_offset_732_);
v___x_789_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_737_, v_e_731_, v_a_733_, v_a_734_, v_a_735_, v_a_736_);
return v___x_789_;
}
case 0:
{
lean_object* v___x_790_; 
lean_dec(v_offset_732_);
v___x_790_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_737_, v_e_731_, v_a_733_, v_a_734_, v_a_735_, v_a_736_);
return v___x_790_;
}
case 1:
{
lean_object* v___x_791_; 
lean_dec(v_offset_732_);
v___x_791_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_737_, v_e_731_, v_a_733_, v_a_734_, v_a_735_, v_a_736_);
return v___x_791_;
}
case 4:
{
lean_object* v___x_792_; 
lean_dec(v_offset_732_);
v___x_792_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_737_, v_e_731_, v_a_733_, v_a_734_, v_a_735_, v_a_736_);
return v___x_792_;
}
case 3:
{
lean_object* v___x_793_; 
lean_dec(v_offset_732_);
v___x_793_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_737_, v_e_731_, v_a_733_, v_a_734_, v_a_735_, v_a_736_);
return v___x_793_;
}
default: 
{
lean_object* v___x_794_; 
v___x_794_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1(v_beginIdx_728_, v_n_729_, v_subst_730_, v_e_731_, v_offset_732_, v_a_733_, v_a_734_, v_a_735_, v_a_736_);
if (lean_ptr_tag(v___x_794_) == 0)
{
lean_object* v_a_795_; lean_object* v_a_796_; lean_object* v_fst_797_; lean_object* v_snd_798_; lean_object* v___x_799_; 
v_a_795_ = lean_ctor_get(v___x_794_, 0);
lean_inc(v_a_795_);
v_a_796_ = lean_ctor_get(v___x_794_, 1);
lean_inc(v_a_796_);
lean_dec_ref_known(v___x_794_, 2);
v_fst_797_ = lean_ctor_get(v_a_795_, 0);
lean_inc(v_fst_797_);
v_snd_798_ = lean_ctor_get(v_a_795_, 1);
lean_inc(v_snd_798_);
lean_dec(v_a_795_);
v___x_799_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_737_, v_fst_797_, v_snd_798_, v_a_734_, v_a_735_, v_a_796_);
return v___x_799_;
}
else
{
lean_dec_ref_known(v_key_737_, 2);
return v___x_794_;
}
}
}
}
else
{
lean_object* v___x_800_; 
lean_dec(v_offset_732_);
v___x_800_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_737_, v_e_731_, v_a_733_, v_a_734_, v_a_735_, v_a_736_);
return v___x_800_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1___boxed(lean_object* v_beginIdx_801_, lean_object* v_n_802_, lean_object* v_subst_803_, lean_object* v_e_804_, lean_object* v_offset_805_, lean_object* v_a_806_, lean_object* v_a_807_, lean_object* v_a_808_, lean_object* v_a_809_){
_start:
{
uint8_t v_a_boxed_810_; lean_object* v_res_811_; 
v_a_boxed_810_ = lean_unbox(v_a_807_);
v_res_811_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1(v_beginIdx_801_, v_n_802_, v_subst_803_, v_e_804_, v_offset_805_, v_a_806_, v_a_boxed_810_, v_a_808_, v_a_809_);
lean_dec_ref(v_a_808_);
lean_dec_ref(v_subst_803_);
lean_dec(v_n_802_);
lean_dec(v_beginIdx_801_);
return v_res_811_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1___boxed(lean_object* v_beginIdx_812_, lean_object* v_n_813_, lean_object* v_subst_814_, lean_object* v_e_815_, lean_object* v_offset_816_, lean_object* v_a_817_, lean_object* v_a_818_, lean_object* v_a_819_, lean_object* v_a_820_){
_start:
{
uint8_t v_a_boxed_821_; lean_object* v_res_822_; 
v_a_boxed_821_ = lean_unbox(v_a_818_);
v_res_822_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1(v_beginIdx_812_, v_n_813_, v_subst_814_, v_e_815_, v_offset_816_, v_a_817_, v_a_boxed_821_, v_a_819_, v_a_820_);
lean_dec_ref(v_a_819_);
lean_dec_ref(v_subst_814_);
lean_dec(v_n_813_);
lean_dec(v_beginIdx_812_);
return v_res_822_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_instantiateRevRangeS___lam__0___closed__0(void){
_start:
{
lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; 
v___x_823_ = lean_box(0);
v___x_824_ = lean_unsigned_to_nat(16u);
v___x_825_ = lean_mk_array(v___x_824_, v___x_823_);
return v___x_825_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_instantiateRevRangeS___lam__0___closed__1(void){
_start:
{
lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; 
v___x_826_ = lean_obj_once(&l_Lean_Meta_Sym_instantiateRevRangeS___lam__0___closed__0, &l_Lean_Meta_Sym_instantiateRevRangeS___lam__0___closed__0_once, _init_l_Lean_Meta_Sym_instantiateRevRangeS___lam__0___closed__0);
v___x_827_ = lean_unsigned_to_nat(0u);
v___x_828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_828_, 0, v___x_827_);
lean_ctor_set(v___x_828_, 1, v___x_826_);
return v___x_828_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instantiateRevRangeS___lam__0(lean_object* v_e_829_, lean_object* v_beginIdx_830_, lean_object* v_n_831_, lean_object* v_subst_832_, uint8_t v_debug_833_, lean_object* v___y_834_, lean_object* v___y_835_){
_start:
{
lean_object* v___x_836_; 
v___x_836_ = lean_unsigned_to_nat(0u);
switch(lean_ptr_tag(v_e_829_))
{
case 0:
{
lean_object* v_deBruijnIndex_837_; uint8_t v___x_838_; 
v_deBruijnIndex_837_ = lean_ctor_get(v_e_829_, 0);
v___x_838_ = lean_nat_dec_le(v_beginIdx_830_, v_deBruijnIndex_837_);
if (v___x_838_ == 0)
{
lean_object* v___x_839_; 
v___x_839_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_839_, 0, v_e_829_);
lean_ctor_set(v___x_839_, 1, v___y_835_);
return v___x_839_;
}
else
{
uint8_t v___x_840_; 
lean_inc(v_deBruijnIndex_837_);
lean_dec_ref_known(v_e_829_, 1);
v___x_840_ = lean_nat_dec_lt(v_deBruijnIndex_837_, v_n_831_);
if (v___x_840_ == 0)
{
lean_object* v___x_841_; lean_object* v___x_842_; 
v___x_841_ = lean_nat_sub(v_deBruijnIndex_837_, v_n_831_);
lean_dec(v_deBruijnIndex_837_);
v___x_842_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__0___redArg(v___x_841_, v___y_835_);
return v___x_842_;
}
else
{
lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v_v_846_; lean_object* v___x_847_; 
v___x_843_ = lean_nat_sub(v_n_831_, v_deBruijnIndex_837_);
lean_dec(v_deBruijnIndex_837_);
v___x_844_ = lean_unsigned_to_nat(1u);
v___x_845_ = lean_nat_sub(v___x_843_, v___x_844_);
lean_dec(v___x_843_);
v_v_846_ = lean_array_fget_borrowed(v_subst_832_, v___x_845_);
lean_dec(v___x_845_);
lean_inc(v_v_846_);
v___x_847_ = l_Lean_Meta_Sym_liftLooseBVarsS_x27(v_v_846_, v___x_836_, v___x_836_, v_debug_833_, v___y_834_, v___y_835_);
return v___x_847_;
}
}
}
case 9:
{
lean_object* v___x_848_; 
v___x_848_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_848_, 0, v_e_829_);
lean_ctor_set(v___x_848_, 1, v___y_835_);
return v___x_848_;
}
case 2:
{
lean_object* v___x_849_; 
v___x_849_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_849_, 0, v_e_829_);
lean_ctor_set(v___x_849_, 1, v___y_835_);
return v___x_849_;
}
case 1:
{
lean_object* v___x_850_; 
v___x_850_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_850_, 0, v_e_829_);
lean_ctor_set(v___x_850_, 1, v___y_835_);
return v___x_850_;
}
case 4:
{
lean_object* v___x_851_; 
v___x_851_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_851_, 0, v_e_829_);
lean_ctor_set(v___x_851_, 1, v___y_835_);
return v___x_851_;
}
case 3:
{
lean_object* v___x_852_; 
v___x_852_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_852_, 0, v_e_829_);
lean_ctor_set(v___x_852_, 1, v___y_835_);
return v___x_852_;
}
default: 
{
lean_object* v___x_853_; uint8_t v___x_854_; 
v___x_853_ = l_Lean_Expr_looseBVarRange(v_e_829_);
v___x_854_ = lean_nat_dec_le(v___x_853_, v_beginIdx_830_);
lean_dec(v___x_853_);
if (v___x_854_ == 0)
{
switch(lean_ptr_tag(v_e_829_))
{
case 9:
{
lean_object* v___x_855_; 
v___x_855_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_855_, 0, v_e_829_);
lean_ctor_set(v___x_855_, 1, v___y_835_);
return v___x_855_;
}
case 2:
{
lean_object* v___x_856_; 
v___x_856_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_856_, 0, v_e_829_);
lean_ctor_set(v___x_856_, 1, v___y_835_);
return v___x_856_;
}
case 0:
{
lean_object* v___x_857_; 
v___x_857_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_857_, 0, v_e_829_);
lean_ctor_set(v___x_857_, 1, v___y_835_);
return v___x_857_;
}
case 1:
{
lean_object* v___x_858_; 
v___x_858_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_858_, 0, v_e_829_);
lean_ctor_set(v___x_858_, 1, v___y_835_);
return v___x_858_;
}
case 4:
{
lean_object* v___x_859_; 
v___x_859_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_859_, 0, v_e_829_);
lean_ctor_set(v___x_859_, 1, v___y_835_);
return v___x_859_;
}
case 3:
{
lean_object* v___x_860_; 
v___x_860_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_860_, 0, v_e_829_);
lean_ctor_set(v___x_860_, 1, v___y_835_);
return v___x_860_;
}
default: 
{
lean_object* v___x_861_; lean_object* v___x_862_; 
v___x_861_ = lean_obj_once(&l_Lean_Meta_Sym_instantiateRevRangeS___lam__0___closed__1, &l_Lean_Meta_Sym_instantiateRevRangeS___lam__0___closed__1_once, _init_l_Lean_Meta_Sym_instantiateRevRangeS___lam__0___closed__1);
v___x_862_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1(v_beginIdx_830_, v_n_831_, v_subst_832_, v_e_829_, v___x_836_, v___x_861_, v_debug_833_, v___y_834_, v___y_835_);
if (lean_ptr_tag(v___x_862_) == 0)
{
lean_object* v_a_863_; lean_object* v_a_864_; lean_object* v___x_866_; uint8_t v_isShared_867_; uint8_t v_isSharedCheck_872_; 
v_a_863_ = lean_ctor_get(v___x_862_, 0);
v_a_864_ = lean_ctor_get(v___x_862_, 1);
v_isSharedCheck_872_ = !lean_is_exclusive(v___x_862_);
if (v_isSharedCheck_872_ == 0)
{
v___x_866_ = v___x_862_;
v_isShared_867_ = v_isSharedCheck_872_;
goto v_resetjp_865_;
}
else
{
lean_inc(v_a_864_);
lean_inc(v_a_863_);
lean_dec(v___x_862_);
v___x_866_ = lean_box(0);
v_isShared_867_ = v_isSharedCheck_872_;
goto v_resetjp_865_;
}
v_resetjp_865_:
{
lean_object* v_fst_868_; lean_object* v___x_870_; 
v_fst_868_ = lean_ctor_get(v_a_863_, 0);
lean_inc(v_fst_868_);
lean_dec(v_a_863_);
if (v_isShared_867_ == 0)
{
lean_ctor_set(v___x_866_, 0, v_fst_868_);
v___x_870_ = v___x_866_;
goto v_reusejp_869_;
}
else
{
lean_object* v_reuseFailAlloc_871_; 
v_reuseFailAlloc_871_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_871_, 0, v_fst_868_);
lean_ctor_set(v_reuseFailAlloc_871_, 1, v_a_864_);
v___x_870_ = v_reuseFailAlloc_871_;
goto v_reusejp_869_;
}
v_reusejp_869_:
{
return v___x_870_;
}
}
}
else
{
lean_object* v_a_873_; lean_object* v_a_874_; lean_object* v___x_876_; uint8_t v_isShared_877_; uint8_t v_isSharedCheck_881_; 
v_a_873_ = lean_ctor_get(v___x_862_, 0);
v_a_874_ = lean_ctor_get(v___x_862_, 1);
v_isSharedCheck_881_ = !lean_is_exclusive(v___x_862_);
if (v_isSharedCheck_881_ == 0)
{
v___x_876_ = v___x_862_;
v_isShared_877_ = v_isSharedCheck_881_;
goto v_resetjp_875_;
}
else
{
lean_inc(v_a_874_);
lean_inc(v_a_873_);
lean_dec(v___x_862_);
v___x_876_ = lean_box(0);
v_isShared_877_ = v_isSharedCheck_881_;
goto v_resetjp_875_;
}
v_resetjp_875_:
{
lean_object* v___x_879_; 
if (v_isShared_877_ == 0)
{
v___x_879_ = v___x_876_;
goto v_reusejp_878_;
}
else
{
lean_object* v_reuseFailAlloc_880_; 
v_reuseFailAlloc_880_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_880_, 0, v_a_873_);
lean_ctor_set(v_reuseFailAlloc_880_, 1, v_a_874_);
v___x_879_ = v_reuseFailAlloc_880_;
goto v_reusejp_878_;
}
v_reusejp_878_:
{
return v___x_879_;
}
}
}
}
}
}
else
{
lean_object* v___x_882_; 
v___x_882_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_882_, 0, v_e_829_);
lean_ctor_set(v___x_882_, 1, v___y_835_);
return v___x_882_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instantiateRevRangeS___lam__0___boxed(lean_object* v_e_883_, lean_object* v_beginIdx_884_, lean_object* v_n_885_, lean_object* v_subst_886_, lean_object* v_debug_887_, lean_object* v___y_888_, lean_object* v___y_889_){
_start:
{
uint8_t v_debug_boxed_890_; lean_object* v_res_891_; 
v_debug_boxed_890_ = lean_unbox(v_debug_887_);
v_res_891_ = l_Lean_Meta_Sym_instantiateRevRangeS___lam__0(v_e_883_, v_beginIdx_884_, v_n_885_, v_subst_886_, v_debug_boxed_890_, v___y_888_, v___y_889_);
lean_dec_ref(v___y_888_);
lean_dec_ref(v_subst_886_);
lean_dec(v_n_885_);
lean_dec(v_beginIdx_884_);
return v_res_891_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_instantiateRevRangeS___closed__2(void){
_start:
{
lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; 
v___x_894_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1___closed__2));
v___x_895_ = lean_unsigned_to_nat(16u);
v___x_896_ = lean_unsigned_to_nat(62u);
v___x_897_ = ((lean_object*)(l_Lean_Meta_Sym_instantiateRevRangeS___closed__1));
v___x_898_ = ((lean_object*)(l_Lean_Meta_Sym_instantiateRevRangeS___closed__0));
v___x_899_ = l_mkPanicMessageWithDecl(v___x_898_, v___x_897_, v___x_896_, v___x_895_, v___x_894_);
return v___x_899_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_instantiateRevRangeS___closed__5(void){
_start:
{
lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; 
v___x_902_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1___closed__2));
v___x_903_ = lean_unsigned_to_nat(34u);
v___x_904_ = lean_unsigned_to_nat(21u);
v___x_905_ = ((lean_object*)(l_Lean_Meta_Sym_instantiateRevRangeS___closed__4));
v___x_906_ = ((lean_object*)(l_Lean_Meta_Sym_instantiateRevRangeS___closed__3));
v___x_907_ = l_mkPanicMessageWithDecl(v___x_906_, v___x_905_, v___x_904_, v___x_903_, v___x_902_);
return v___x_907_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_instantiateRevRangeS___closed__6(void){
_start:
{
lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; 
v___x_908_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1___closed__2));
v___x_909_ = lean_unsigned_to_nat(32u);
v___x_910_ = lean_unsigned_to_nat(20u);
v___x_911_ = ((lean_object*)(l_Lean_Meta_Sym_instantiateRevRangeS___closed__4));
v___x_912_ = ((lean_object*)(l_Lean_Meta_Sym_instantiateRevRangeS___closed__3));
v___x_913_ = l_mkPanicMessageWithDecl(v___x_912_, v___x_911_, v___x_910_, v___x_909_, v___x_908_);
return v___x_913_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_instantiateRevRangeS(lean_object* v_e_914_, lean_object* v_beginIdx_915_, lean_object* v_endIdx_916_, lean_object* v_subst_917_, lean_object* v_a_918_, lean_object* v_a_919_, lean_object* v_a_920_, lean_object* v_a_921_, lean_object* v_a_922_, lean_object* v_a_923_){
_start:
{
uint8_t v___x_925_; 
v___x_925_ = l_Lean_Expr_hasLooseBVars(v_e_914_);
if (v___x_925_ == 0)
{
uint8_t v_tag_926_; 
lean_dec_ref(v_subst_917_);
lean_dec(v_beginIdx_915_);
v_tag_926_ = 0;
struct lean_results_1 _res = {v_e_914_, v_tag_926_};
return _res;
}
else
{
uint8_t v___x_927_; 
v___x_927_ = lean_nat_dec_lt(v_endIdx_916_, v_beginIdx_915_);
if (v___x_927_ == 0)
{
lean_object* v___x_928_; uint8_t v___x_929_; 
v___x_928_ = lean_array_get_size(v_subst_917_);
v___x_929_ = lean_nat_dec_lt(v___x_928_, v_endIdx_916_);
if (v___x_929_ == 0)
{
lean_object* v_n_930_; lean_object* v___x_931_; uint8_t v_debug_932_; lean_object* v___x_933_; lean_object* v___f_934_; lean_object* v___x_935_; lean_object* v_env_936_; lean_object* v___x_937_; lean_object* v___y_938_; uint8_t v___y_939_; 
v_n_930_ = lean_nat_sub(v_endIdx_916_, v_beginIdx_915_);
v___x_931_ = lean_st_ref_get(v_a_919_);
v_debug_932_ = lean_ctor_get_uint8(v___x_931_, sizeof(void*)*13);
lean_dec(v___x_931_);
v___x_933_ = lean_box(v_debug_932_);
v___f_934_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_instantiateRevRangeS___lam__0___boxed), 7, 5);
lean_closure_set(v___f_934_, 0, v_e_914_);
lean_closure_set(v___f_934_, 1, v_beginIdx_915_);
lean_closure_set(v___f_934_, 2, v_n_930_);
lean_closure_set(v___f_934_, 3, v_subst_917_);
lean_closure_set(v___f_934_, 4, v___x_933_);
v___x_935_ = lean_st_ref_get(v_a_923_);
v_env_936_ = lean_ctor_get(v___x_935_, 0);
lean_inc_ref(v_env_936_);
lean_dec(v___x_935_);
v___x_937_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_937_, 0, v_env_936_);
lean_ctor_set_uint8(v___x_937_, sizeof(void*)*1, v___x_929_);
lean_ctor_set_uint8(v___x_937_, sizeof(void*)*1 + 1, v___x_929_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_runShareCommonM___redArg(v___f_934_, v___x_937_, v_a_919_);
v___y_938_ = _res.v0;
v___y_939_ = _res.v1;
}
if (v___y_939_ == 0)
{
if (lean_obj_tag(v___y_938_) == 0)
{
lean_object* v___x_940_; 
lean_dec_ref_known(v___y_938_, 1);
v___x_940_ = lean_obj_once(&l_Lean_Meta_Sym_instantiateRevRangeS___closed__2, &l_Lean_Meta_Sym_instantiateRevRangeS___closed__2_once, _init_l_Lean_Meta_Sym_instantiateRevRangeS___closed__2);
return l_panic___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__2(v___x_940_, v_a_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
}
else
{
lean_object* v_a_943_; uint8_t v_tag_944_; 
v_a_943_ = lean_ctor_get(v___y_938_, 0);
lean_inc(v_a_943_);
lean_dec_ref_known(v___y_938_, 1);
v_tag_944_ = 0;
struct lean_results_1 _res = {v_a_943_, v_tag_944_};
return _res;
}
}
else
{
uint8_t v_tag_945_; 
v_tag_945_ = 1;
struct lean_results_1 _res = {v___y_938_, v_tag_945_};
return _res;
}
}
else
{
lean_object* v___x_946_; 
lean_dec_ref(v_subst_917_);
lean_dec(v_beginIdx_915_);
lean_dec_ref(v_e_914_);
v___x_946_ = lean_obj_once(&l_Lean_Meta_Sym_instantiateRevRangeS___closed__5, &l_Lean_Meta_Sym_instantiateRevRangeS___closed__5_once, _init_l_Lean_Meta_Sym_instantiateRevRangeS___closed__5);
return l_panic___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__2(v___x_946_, v_a_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
}
}
else
{
lean_object* v___x_949_; 
lean_dec_ref(v_subst_917_);
lean_dec(v_beginIdx_915_);
lean_dec_ref(v_e_914_);
v___x_949_ = lean_obj_once(&l_Lean_Meta_Sym_instantiateRevRangeS___closed__6, &l_Lean_Meta_Sym_instantiateRevRangeS___closed__6_once, _init_l_Lean_Meta_Sym_instantiateRevRangeS___closed__6);
return l_panic___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__2(v___x_949_, v_a_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instantiateRevRangeS___boxed(lean_object* v_e_952_, lean_object* v_beginIdx_953_, lean_object* v_endIdx_954_, lean_object* v_subst_955_, lean_object* v_a_956_, lean_object* v_a_957_, lean_object* v_a_958_, lean_object* v_a_959_, lean_object* v_a_960_, lean_object* v_a_961_, lean_object* v_a_962_){
_start:
{
lean_object* v_res_963_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateRevRangeS(v_e_952_, v_beginIdx_953_, v_endIdx_954_, v_subst_955_, v_a_956_, v_a_957_, v_a_958_, v_a_959_, v_a_960_, v_a_961_);
v_res_963_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_963_, 0, _res.v0);
}
lean_dec(v_a_961_);
lean_dec_ref(v_a_960_);
lean_dec(v_a_959_);
lean_dec_ref(v_a_958_);
lean_dec(v_a_957_);
lean_dec_ref(v_a_956_);
lean_dec(v_endIdx_954_);
return v_res_963_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1_spec__3(lean_object* v_00_u03b2_964_, lean_object* v_m_965_, lean_object* v_a_966_){
_start:
{
lean_object* v___x_967_; 
v___x_967_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1_spec__3___redArg(v_m_965_, v_a_966_);
return v___x_967_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1_spec__3___boxed(lean_object* v_00_u03b2_968_, lean_object* v_m_969_, lean_object* v_a_970_){
_start:
{
lean_object* v_res_971_; 
v_res_971_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1_spec__3(v_00_u03b2_968_, v_m_969_, v_a_970_);
lean_dec_ref(v_a_970_);
lean_dec_ref(v_m_969_);
return v_res_971_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1_spec__3_spec__11(lean_object* v_00_u03b2_972_, lean_object* v_a_973_, lean_object* v_x_974_){
_start:
{
lean_object* v___x_975_; 
v___x_975_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1_spec__3_spec__11___redArg(v_a_973_, v_x_974_);
return v___x_975_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1_spec__3_spec__11___boxed(lean_object* v_00_u03b2_976_, lean_object* v_a_977_, lean_object* v_x_978_){
_start:
{
lean_object* v_res_979_; 
v_res_979_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1_spec__3_spec__11(v_00_u03b2_976_, v_a_977_, v_x_978_);
lean_dec(v_x_978_);
lean_dec_ref(v_a_977_);
return v_res_979_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_instantiateRevS(lean_object* v_e_980_, lean_object* v_subst_981_, lean_object* v_a_982_, lean_object* v_a_983_, lean_object* v_a_984_, lean_object* v_a_985_, lean_object* v_a_986_, lean_object* v_a_987_){
_start:
{
lean_object* v___x_989_; lean_object* v___x_990_; 
v___x_989_ = lean_unsigned_to_nat(0u);
v___x_990_ = lean_array_get_size(v_subst_981_);
return l_Lean_Meta_Sym_instantiateRevRangeS(v_e_980_, v___x_989_, v___x_990_, v_subst_981_, v_a_982_, v_a_983_, v_a_984_, v_a_985_, v_a_986_, v_a_987_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instantiateRevS___boxed(lean_object* v_e_993_, lean_object* v_subst_994_, lean_object* v_a_995_, lean_object* v_a_996_, lean_object* v_a_997_, lean_object* v_a_998_, lean_object* v_a_999_, lean_object* v_a_1000_, lean_object* v_a_1001_){
_start:
{
lean_object* v_res_1002_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateRevS(v_e_993_, v_subst_994_, v_a_995_, v_a_996_, v_a_997_, v_a_998_, v_a_999_, v_a_1000_);
v_res_1002_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1002_, 0, _res.v0);
}
lean_dec(v_a_1000_);
lean_dec_ref(v_a_999_);
lean_dec(v_a_998_);
lean_dec_ref(v_a_997_);
lean_dec(v_a_996_);
lean_dec_ref(v_a_995_);
return v_res_1002_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__1___closed__0(void){
_start:
{
lean_object* v___x_1003_; 
v___x_1003_ = l_Std_HashMap_instInhabited___redArg();
return v___x_1003_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__1(lean_object* v_msg_1004_, uint8_t v___y_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_){
_start:
{
lean_object* v___x_1008_; lean_object* v___f_1009_; lean_object* v___f_1010_; lean_object* v___f_1011_; lean_object* v___x_1383__overap_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; 
v___x_1008_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__1___closed__0, &l_panic___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__1___closed__0);
v___f_1009_ = lean_alloc_closure((void*)(l_EStateM_instInhabited___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1009_, 0, v___x_1008_);
v___f_1010_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1010_, 0, v___f_1009_);
v___f_1011_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1011_, 0, v___f_1010_);
v___x_1383__overap_1012_ = lean_panic_fn_borrowed(v___f_1011_, v_msg_1004_);
lean_dec_ref(v___f_1011_);
v___x_1013_ = lean_box(v___y_1005_);
lean_inc_ref(v___y_1006_);
v___x_1014_ = lean_apply_3(v___x_1383__overap_1012_, v___x_1013_, v___y_1006_, v___y_1007_);
return v___x_1014_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__1___boxed(lean_object* v_msg_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_){
_start:
{
uint8_t v___y_1907__boxed_1019_; lean_object* v_res_1020_; 
v___y_1907__boxed_1019_ = lean_unbox(v___y_1016_);
v_res_1020_ = l_panic___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__1(v_msg_1015_, v___y_1907__boxed_1019_, v___y_1017_, v___y_1018_);
lean_dec_ref(v___y_1017_);
return v_res_1020_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__0(lean_object* v_n_1021_, lean_object* v_beginIdx_1022_, lean_object* v_subst_1023_, lean_object* v_e_1024_, lean_object* v_offset_1025_, lean_object* v_a_1026_, uint8_t v_a_1027_, lean_object* v_a_1028_, lean_object* v_a_1029_){
_start:
{
switch(lean_ptr_tag(v_e_1024_))
{
case 5:
{
lean_object* v_fn_1030_; lean_object* v_arg_1031_; lean_object* v___x_1032_; 
v_fn_1030_ = lean_ctor_get(v_e_1024_, 0);
v_arg_1031_ = lean_ctor_get(v_e_1024_, 1);
lean_inc(v_offset_1025_);
lean_inc_ref(v_fn_1030_);
v___x_1032_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__0_spec__0(v_n_1021_, v_beginIdx_1022_, v_subst_1023_, v_fn_1030_, v_offset_1025_, v_a_1026_, v_a_1027_, v_a_1028_, v_a_1029_);
if (lean_ptr_tag(v___x_1032_) == 0)
{
lean_object* v_a_1033_; lean_object* v_a_1034_; lean_object* v_fst_1035_; lean_object* v_snd_1036_; lean_object* v___x_1037_; 
v_a_1033_ = lean_ctor_get(v___x_1032_, 0);
lean_inc(v_a_1033_);
v_a_1034_ = lean_ctor_get(v___x_1032_, 1);
lean_inc(v_a_1034_);
lean_dec_ref_known(v___x_1032_, 2);
v_fst_1035_ = lean_ctor_get(v_a_1033_, 0);
lean_inc(v_fst_1035_);
v_snd_1036_ = lean_ctor_get(v_a_1033_, 1);
lean_inc(v_snd_1036_);
lean_dec(v_a_1033_);
lean_inc_ref(v_arg_1031_);
v___x_1037_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__0_spec__0(v_n_1021_, v_beginIdx_1022_, v_subst_1023_, v_arg_1031_, v_offset_1025_, v_snd_1036_, v_a_1027_, v_a_1028_, v_a_1034_);
if (lean_ptr_tag(v___x_1037_) == 0)
{
lean_object* v_a_1038_; lean_object* v_a_1039_; lean_object* v___x_1041_; uint8_t v_isShared_1042_; uint8_t v_isSharedCheck_1063_; 
v_a_1038_ = lean_ctor_get(v___x_1037_, 0);
v_a_1039_ = lean_ctor_get(v___x_1037_, 1);
v_isSharedCheck_1063_ = !lean_is_exclusive(v___x_1037_);
if (v_isSharedCheck_1063_ == 0)
{
v___x_1041_ = v___x_1037_;
v_isShared_1042_ = v_isSharedCheck_1063_;
goto v_resetjp_1040_;
}
else
{
lean_inc(v_a_1039_);
lean_inc(v_a_1038_);
lean_dec(v___x_1037_);
v___x_1041_ = lean_box(0);
v_isShared_1042_ = v_isSharedCheck_1063_;
goto v_resetjp_1040_;
}
v_resetjp_1040_:
{
lean_object* v_fst_1043_; lean_object* v_snd_1044_; lean_object* v___x_1046_; uint8_t v_isShared_1047_; uint8_t v_isSharedCheck_1062_; 
v_fst_1043_ = lean_ctor_get(v_a_1038_, 0);
v_snd_1044_ = lean_ctor_get(v_a_1038_, 1);
v_isSharedCheck_1062_ = !lean_is_exclusive(v_a_1038_);
if (v_isSharedCheck_1062_ == 0)
{
v___x_1046_ = v_a_1038_;
v_isShared_1047_ = v_isSharedCheck_1062_;
goto v_resetjp_1045_;
}
else
{
lean_inc(v_snd_1044_);
lean_inc(v_fst_1043_);
lean_dec(v_a_1038_);
v___x_1046_ = lean_box(0);
v_isShared_1047_ = v_isSharedCheck_1062_;
goto v_resetjp_1045_;
}
v_resetjp_1045_:
{
size_t v___x_1048_; size_t v___x_1049_; uint8_t v___x_1050_; 
v___x_1048_ = lean_ptr_addr(v_fn_1030_);
v___x_1049_ = lean_ptr_addr(v_fst_1035_);
v___x_1050_ = lean_usize_dec_eq(v___x_1048_, v___x_1049_);
if (v___x_1050_ == 0)
{
lean_object* v___x_1051_; 
lean_del_object(v___x_1046_);
lean_del_object(v___x_1041_);
lean_dec_ref_known(v_e_1024_, 2);
v___x_1051_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__2(v_fst_1035_, v_fst_1043_, v_snd_1044_, v_a_1027_, v_a_1028_, v_a_1039_);
return v___x_1051_;
}
else
{
size_t v___x_1052_; size_t v___x_1053_; uint8_t v___x_1054_; 
v___x_1052_ = lean_ptr_addr(v_arg_1031_);
v___x_1053_ = lean_ptr_addr(v_fst_1043_);
v___x_1054_ = lean_usize_dec_eq(v___x_1052_, v___x_1053_);
if (v___x_1054_ == 0)
{
lean_object* v___x_1055_; 
lean_del_object(v___x_1046_);
lean_del_object(v___x_1041_);
lean_dec_ref_known(v_e_1024_, 2);
v___x_1055_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__2(v_fst_1035_, v_fst_1043_, v_snd_1044_, v_a_1027_, v_a_1028_, v_a_1039_);
return v___x_1055_;
}
else
{
lean_object* v___x_1057_; 
lean_dec(v_fst_1043_);
lean_dec(v_fst_1035_);
if (v_isShared_1047_ == 0)
{
lean_ctor_set(v___x_1046_, 0, v_e_1024_);
v___x_1057_ = v___x_1046_;
goto v_reusejp_1056_;
}
else
{
lean_object* v_reuseFailAlloc_1061_; 
v_reuseFailAlloc_1061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1061_, 0, v_e_1024_);
lean_ctor_set(v_reuseFailAlloc_1061_, 1, v_snd_1044_);
v___x_1057_ = v_reuseFailAlloc_1061_;
goto v_reusejp_1056_;
}
v_reusejp_1056_:
{
lean_object* v___x_1059_; 
if (v_isShared_1042_ == 0)
{
lean_ctor_set(v___x_1041_, 0, v___x_1057_);
v___x_1059_ = v___x_1041_;
goto v_reusejp_1058_;
}
else
{
lean_object* v_reuseFailAlloc_1060_; 
v_reuseFailAlloc_1060_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1060_, 0, v___x_1057_);
lean_ctor_set(v_reuseFailAlloc_1060_, 1, v_a_1039_);
v___x_1059_ = v_reuseFailAlloc_1060_;
goto v_reusejp_1058_;
}
v_reusejp_1058_:
{
return v___x_1059_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_1035_);
lean_dec_ref_known(v_e_1024_, 2);
return v___x_1037_;
}
}
else
{
lean_dec_ref_known(v_e_1024_, 2);
lean_dec(v_offset_1025_);
return v___x_1032_;
}
}
case 6:
{
lean_object* v_binderName_1064_; lean_object* v_binderType_1065_; lean_object* v_body_1066_; uint8_t v_binderInfo_1067_; lean_object* v___x_1068_; 
v_binderName_1064_ = lean_ctor_get(v_e_1024_, 0);
v_binderType_1065_ = lean_ctor_get(v_e_1024_, 1);
v_body_1066_ = lean_ctor_get(v_e_1024_, 2);
v_binderInfo_1067_ = lean_ctor_get_uint8(v_e_1024_, sizeof(void*)*3 + 8);
lean_inc(v_offset_1025_);
lean_inc_ref(v_binderType_1065_);
v___x_1068_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__0_spec__0(v_n_1021_, v_beginIdx_1022_, v_subst_1023_, v_binderType_1065_, v_offset_1025_, v_a_1026_, v_a_1027_, v_a_1028_, v_a_1029_);
if (lean_ptr_tag(v___x_1068_) == 0)
{
lean_object* v_a_1069_; lean_object* v_a_1070_; lean_object* v_fst_1071_; lean_object* v_snd_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; 
v_a_1069_ = lean_ctor_get(v___x_1068_, 0);
lean_inc(v_a_1069_);
v_a_1070_ = lean_ctor_get(v___x_1068_, 1);
lean_inc(v_a_1070_);
lean_dec_ref_known(v___x_1068_, 2);
v_fst_1071_ = lean_ctor_get(v_a_1069_, 0);
lean_inc(v_fst_1071_);
v_snd_1072_ = lean_ctor_get(v_a_1069_, 1);
lean_inc(v_snd_1072_);
lean_dec(v_a_1069_);
v___x_1073_ = lean_unsigned_to_nat(1u);
v___x_1074_ = lean_nat_add(v_offset_1025_, v___x_1073_);
lean_dec(v_offset_1025_);
lean_inc_ref(v_body_1066_);
v___x_1075_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__0_spec__0(v_n_1021_, v_beginIdx_1022_, v_subst_1023_, v_body_1066_, v___x_1074_, v_snd_1072_, v_a_1027_, v_a_1028_, v_a_1070_);
if (lean_ptr_tag(v___x_1075_) == 0)
{
lean_object* v_a_1076_; lean_object* v_a_1077_; lean_object* v___x_1079_; uint8_t v_isShared_1080_; uint8_t v_isSharedCheck_1101_; 
v_a_1076_ = lean_ctor_get(v___x_1075_, 0);
v_a_1077_ = lean_ctor_get(v___x_1075_, 1);
v_isSharedCheck_1101_ = !lean_is_exclusive(v___x_1075_);
if (v_isSharedCheck_1101_ == 0)
{
v___x_1079_ = v___x_1075_;
v_isShared_1080_ = v_isSharedCheck_1101_;
goto v_resetjp_1078_;
}
else
{
lean_inc(v_a_1077_);
lean_inc(v_a_1076_);
lean_dec(v___x_1075_);
v___x_1079_ = lean_box(0);
v_isShared_1080_ = v_isSharedCheck_1101_;
goto v_resetjp_1078_;
}
v_resetjp_1078_:
{
lean_object* v_fst_1081_; lean_object* v_snd_1082_; lean_object* v___x_1084_; uint8_t v_isShared_1085_; uint8_t v_isSharedCheck_1100_; 
v_fst_1081_ = lean_ctor_get(v_a_1076_, 0);
v_snd_1082_ = lean_ctor_get(v_a_1076_, 1);
v_isSharedCheck_1100_ = !lean_is_exclusive(v_a_1076_);
if (v_isSharedCheck_1100_ == 0)
{
v___x_1084_ = v_a_1076_;
v_isShared_1085_ = v_isSharedCheck_1100_;
goto v_resetjp_1083_;
}
else
{
lean_inc(v_snd_1082_);
lean_inc(v_fst_1081_);
lean_dec(v_a_1076_);
v___x_1084_ = lean_box(0);
v_isShared_1085_ = v_isSharedCheck_1100_;
goto v_resetjp_1083_;
}
v_resetjp_1083_:
{
size_t v___x_1086_; size_t v___x_1087_; uint8_t v___x_1088_; 
v___x_1086_ = lean_ptr_addr(v_binderType_1065_);
v___x_1087_ = lean_ptr_addr(v_fst_1071_);
v___x_1088_ = lean_usize_dec_eq(v___x_1086_, v___x_1087_);
if (v___x_1088_ == 0)
{
lean_object* v___x_1089_; 
lean_inc(v_binderName_1064_);
lean_del_object(v___x_1084_);
lean_del_object(v___x_1079_);
lean_dec_ref_known(v_e_1024_, 3);
v___x_1089_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__3(v_binderName_1064_, v_binderInfo_1067_, v_fst_1071_, v_fst_1081_, v_snd_1082_, v_a_1027_, v_a_1028_, v_a_1077_);
return v___x_1089_;
}
else
{
size_t v___x_1090_; size_t v___x_1091_; uint8_t v___x_1092_; 
v___x_1090_ = lean_ptr_addr(v_body_1066_);
v___x_1091_ = lean_ptr_addr(v_fst_1081_);
v___x_1092_ = lean_usize_dec_eq(v___x_1090_, v___x_1091_);
if (v___x_1092_ == 0)
{
lean_object* v___x_1093_; 
lean_inc(v_binderName_1064_);
lean_del_object(v___x_1084_);
lean_del_object(v___x_1079_);
lean_dec_ref_known(v_e_1024_, 3);
v___x_1093_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__3(v_binderName_1064_, v_binderInfo_1067_, v_fst_1071_, v_fst_1081_, v_snd_1082_, v_a_1027_, v_a_1028_, v_a_1077_);
return v___x_1093_;
}
else
{
lean_object* v___x_1095_; 
lean_dec(v_fst_1081_);
lean_dec(v_fst_1071_);
if (v_isShared_1085_ == 0)
{
lean_ctor_set(v___x_1084_, 0, v_e_1024_);
v___x_1095_ = v___x_1084_;
goto v_reusejp_1094_;
}
else
{
lean_object* v_reuseFailAlloc_1099_; 
v_reuseFailAlloc_1099_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1099_, 0, v_e_1024_);
lean_ctor_set(v_reuseFailAlloc_1099_, 1, v_snd_1082_);
v___x_1095_ = v_reuseFailAlloc_1099_;
goto v_reusejp_1094_;
}
v_reusejp_1094_:
{
lean_object* v___x_1097_; 
if (v_isShared_1080_ == 0)
{
lean_ctor_set(v___x_1079_, 0, v___x_1095_);
v___x_1097_ = v___x_1079_;
goto v_reusejp_1096_;
}
else
{
lean_object* v_reuseFailAlloc_1098_; 
v_reuseFailAlloc_1098_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1098_, 0, v___x_1095_);
lean_ctor_set(v_reuseFailAlloc_1098_, 1, v_a_1077_);
v___x_1097_ = v_reuseFailAlloc_1098_;
goto v_reusejp_1096_;
}
v_reusejp_1096_:
{
return v___x_1097_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_1071_);
lean_dec_ref_known(v_e_1024_, 3);
return v___x_1075_;
}
}
else
{
lean_dec_ref_known(v_e_1024_, 3);
lean_dec(v_offset_1025_);
return v___x_1068_;
}
}
case 7:
{
lean_object* v_binderName_1102_; lean_object* v_binderType_1103_; lean_object* v_body_1104_; uint8_t v_binderInfo_1105_; lean_object* v___x_1106_; 
v_binderName_1102_ = lean_ctor_get(v_e_1024_, 0);
v_binderType_1103_ = lean_ctor_get(v_e_1024_, 1);
v_body_1104_ = lean_ctor_get(v_e_1024_, 2);
v_binderInfo_1105_ = lean_ctor_get_uint8(v_e_1024_, sizeof(void*)*3 + 8);
lean_inc(v_offset_1025_);
lean_inc_ref(v_binderType_1103_);
v___x_1106_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__0_spec__0(v_n_1021_, v_beginIdx_1022_, v_subst_1023_, v_binderType_1103_, v_offset_1025_, v_a_1026_, v_a_1027_, v_a_1028_, v_a_1029_);
if (lean_ptr_tag(v___x_1106_) == 0)
{
lean_object* v_a_1107_; lean_object* v_a_1108_; lean_object* v_fst_1109_; lean_object* v_snd_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; 
v_a_1107_ = lean_ctor_get(v___x_1106_, 0);
lean_inc(v_a_1107_);
v_a_1108_ = lean_ctor_get(v___x_1106_, 1);
lean_inc(v_a_1108_);
lean_dec_ref_known(v___x_1106_, 2);
v_fst_1109_ = lean_ctor_get(v_a_1107_, 0);
lean_inc(v_fst_1109_);
v_snd_1110_ = lean_ctor_get(v_a_1107_, 1);
lean_inc(v_snd_1110_);
lean_dec(v_a_1107_);
v___x_1111_ = lean_unsigned_to_nat(1u);
v___x_1112_ = lean_nat_add(v_offset_1025_, v___x_1111_);
lean_dec(v_offset_1025_);
lean_inc_ref(v_body_1104_);
v___x_1113_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__0_spec__0(v_n_1021_, v_beginIdx_1022_, v_subst_1023_, v_body_1104_, v___x_1112_, v_snd_1110_, v_a_1027_, v_a_1028_, v_a_1108_);
if (lean_ptr_tag(v___x_1113_) == 0)
{
lean_object* v_a_1114_; lean_object* v_a_1115_; lean_object* v___x_1117_; uint8_t v_isShared_1118_; uint8_t v_isSharedCheck_1139_; 
v_a_1114_ = lean_ctor_get(v___x_1113_, 0);
v_a_1115_ = lean_ctor_get(v___x_1113_, 1);
v_isSharedCheck_1139_ = !lean_is_exclusive(v___x_1113_);
if (v_isSharedCheck_1139_ == 0)
{
v___x_1117_ = v___x_1113_;
v_isShared_1118_ = v_isSharedCheck_1139_;
goto v_resetjp_1116_;
}
else
{
lean_inc(v_a_1115_);
lean_inc(v_a_1114_);
lean_dec(v___x_1113_);
v___x_1117_ = lean_box(0);
v_isShared_1118_ = v_isSharedCheck_1139_;
goto v_resetjp_1116_;
}
v_resetjp_1116_:
{
lean_object* v_fst_1119_; lean_object* v_snd_1120_; lean_object* v___x_1122_; uint8_t v_isShared_1123_; uint8_t v_isSharedCheck_1138_; 
v_fst_1119_ = lean_ctor_get(v_a_1114_, 0);
v_snd_1120_ = lean_ctor_get(v_a_1114_, 1);
v_isSharedCheck_1138_ = !lean_is_exclusive(v_a_1114_);
if (v_isSharedCheck_1138_ == 0)
{
v___x_1122_ = v_a_1114_;
v_isShared_1123_ = v_isSharedCheck_1138_;
goto v_resetjp_1121_;
}
else
{
lean_inc(v_snd_1120_);
lean_inc(v_fst_1119_);
lean_dec(v_a_1114_);
v___x_1122_ = lean_box(0);
v_isShared_1123_ = v_isSharedCheck_1138_;
goto v_resetjp_1121_;
}
v_resetjp_1121_:
{
size_t v___x_1124_; size_t v___x_1125_; uint8_t v___x_1126_; 
v___x_1124_ = lean_ptr_addr(v_binderType_1103_);
v___x_1125_ = lean_ptr_addr(v_fst_1109_);
v___x_1126_ = lean_usize_dec_eq(v___x_1124_, v___x_1125_);
if (v___x_1126_ == 0)
{
lean_object* v___x_1127_; 
lean_inc(v_binderName_1102_);
lean_del_object(v___x_1122_);
lean_del_object(v___x_1117_);
lean_dec_ref_known(v_e_1024_, 3);
v___x_1127_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__4(v_binderName_1102_, v_binderInfo_1105_, v_fst_1109_, v_fst_1119_, v_snd_1120_, v_a_1027_, v_a_1028_, v_a_1115_);
return v___x_1127_;
}
else
{
size_t v___x_1128_; size_t v___x_1129_; uint8_t v___x_1130_; 
v___x_1128_ = lean_ptr_addr(v_body_1104_);
v___x_1129_ = lean_ptr_addr(v_fst_1119_);
v___x_1130_ = lean_usize_dec_eq(v___x_1128_, v___x_1129_);
if (v___x_1130_ == 0)
{
lean_object* v___x_1131_; 
lean_inc(v_binderName_1102_);
lean_del_object(v___x_1122_);
lean_del_object(v___x_1117_);
lean_dec_ref_known(v_e_1024_, 3);
v___x_1131_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__4(v_binderName_1102_, v_binderInfo_1105_, v_fst_1109_, v_fst_1119_, v_snd_1120_, v_a_1027_, v_a_1028_, v_a_1115_);
return v___x_1131_;
}
else
{
lean_object* v___x_1133_; 
lean_dec(v_fst_1119_);
lean_dec(v_fst_1109_);
if (v_isShared_1123_ == 0)
{
lean_ctor_set(v___x_1122_, 0, v_e_1024_);
v___x_1133_ = v___x_1122_;
goto v_reusejp_1132_;
}
else
{
lean_object* v_reuseFailAlloc_1137_; 
v_reuseFailAlloc_1137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1137_, 0, v_e_1024_);
lean_ctor_set(v_reuseFailAlloc_1137_, 1, v_snd_1120_);
v___x_1133_ = v_reuseFailAlloc_1137_;
goto v_reusejp_1132_;
}
v_reusejp_1132_:
{
lean_object* v___x_1135_; 
if (v_isShared_1118_ == 0)
{
lean_ctor_set(v___x_1117_, 0, v___x_1133_);
v___x_1135_ = v___x_1117_;
goto v_reusejp_1134_;
}
else
{
lean_object* v_reuseFailAlloc_1136_; 
v_reuseFailAlloc_1136_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1136_, 0, v___x_1133_);
lean_ctor_set(v_reuseFailAlloc_1136_, 1, v_a_1115_);
v___x_1135_ = v_reuseFailAlloc_1136_;
goto v_reusejp_1134_;
}
v_reusejp_1134_:
{
return v___x_1135_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_1109_);
lean_dec_ref_known(v_e_1024_, 3);
return v___x_1113_;
}
}
else
{
lean_dec_ref_known(v_e_1024_, 3);
lean_dec(v_offset_1025_);
return v___x_1106_;
}
}
case 8:
{
lean_object* v_declName_1140_; lean_object* v_type_1141_; lean_object* v_value_1142_; lean_object* v_body_1143_; uint8_t v_nondep_1144_; lean_object* v___x_1145_; 
v_declName_1140_ = lean_ctor_get(v_e_1024_, 0);
v_type_1141_ = lean_ctor_get(v_e_1024_, 1);
v_value_1142_ = lean_ctor_get(v_e_1024_, 2);
v_body_1143_ = lean_ctor_get(v_e_1024_, 3);
v_nondep_1144_ = lean_ctor_get_uint8(v_e_1024_, sizeof(void*)*4 + 8);
lean_inc(v_offset_1025_);
lean_inc_ref(v_type_1141_);
v___x_1145_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__0_spec__0(v_n_1021_, v_beginIdx_1022_, v_subst_1023_, v_type_1141_, v_offset_1025_, v_a_1026_, v_a_1027_, v_a_1028_, v_a_1029_);
if (lean_ptr_tag(v___x_1145_) == 0)
{
lean_object* v_a_1146_; lean_object* v_a_1147_; lean_object* v_fst_1148_; lean_object* v_snd_1149_; lean_object* v___x_1150_; 
v_a_1146_ = lean_ctor_get(v___x_1145_, 0);
lean_inc(v_a_1146_);
v_a_1147_ = lean_ctor_get(v___x_1145_, 1);
lean_inc(v_a_1147_);
lean_dec_ref_known(v___x_1145_, 2);
v_fst_1148_ = lean_ctor_get(v_a_1146_, 0);
lean_inc(v_fst_1148_);
v_snd_1149_ = lean_ctor_get(v_a_1146_, 1);
lean_inc(v_snd_1149_);
lean_dec(v_a_1146_);
lean_inc(v_offset_1025_);
lean_inc_ref(v_value_1142_);
v___x_1150_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__0_spec__0(v_n_1021_, v_beginIdx_1022_, v_subst_1023_, v_value_1142_, v_offset_1025_, v_snd_1149_, v_a_1027_, v_a_1028_, v_a_1147_);
if (lean_ptr_tag(v___x_1150_) == 0)
{
lean_object* v_a_1151_; lean_object* v_a_1152_; lean_object* v_fst_1153_; lean_object* v_snd_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; 
v_a_1151_ = lean_ctor_get(v___x_1150_, 0);
lean_inc(v_a_1151_);
v_a_1152_ = lean_ctor_get(v___x_1150_, 1);
lean_inc(v_a_1152_);
lean_dec_ref_known(v___x_1150_, 2);
v_fst_1153_ = lean_ctor_get(v_a_1151_, 0);
lean_inc(v_fst_1153_);
v_snd_1154_ = lean_ctor_get(v_a_1151_, 1);
lean_inc(v_snd_1154_);
lean_dec(v_a_1151_);
v___x_1155_ = lean_unsigned_to_nat(1u);
v___x_1156_ = lean_nat_add(v_offset_1025_, v___x_1155_);
lean_dec(v_offset_1025_);
lean_inc_ref(v_body_1143_);
v___x_1157_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__0_spec__0(v_n_1021_, v_beginIdx_1022_, v_subst_1023_, v_body_1143_, v___x_1156_, v_snd_1154_, v_a_1027_, v_a_1028_, v_a_1152_);
if (lean_ptr_tag(v___x_1157_) == 0)
{
lean_object* v_a_1158_; lean_object* v_a_1159_; lean_object* v___x_1161_; uint8_t v_isShared_1162_; uint8_t v_isSharedCheck_1187_; 
v_a_1158_ = lean_ctor_get(v___x_1157_, 0);
v_a_1159_ = lean_ctor_get(v___x_1157_, 1);
v_isSharedCheck_1187_ = !lean_is_exclusive(v___x_1157_);
if (v_isSharedCheck_1187_ == 0)
{
v___x_1161_ = v___x_1157_;
v_isShared_1162_ = v_isSharedCheck_1187_;
goto v_resetjp_1160_;
}
else
{
lean_inc(v_a_1159_);
lean_inc(v_a_1158_);
lean_dec(v___x_1157_);
v___x_1161_ = lean_box(0);
v_isShared_1162_ = v_isSharedCheck_1187_;
goto v_resetjp_1160_;
}
v_resetjp_1160_:
{
lean_object* v_fst_1163_; lean_object* v_snd_1164_; lean_object* v___x_1166_; uint8_t v_isShared_1167_; uint8_t v_isSharedCheck_1186_; 
v_fst_1163_ = lean_ctor_get(v_a_1158_, 0);
v_snd_1164_ = lean_ctor_get(v_a_1158_, 1);
v_isSharedCheck_1186_ = !lean_is_exclusive(v_a_1158_);
if (v_isSharedCheck_1186_ == 0)
{
v___x_1166_ = v_a_1158_;
v_isShared_1167_ = v_isSharedCheck_1186_;
goto v_resetjp_1165_;
}
else
{
lean_inc(v_snd_1164_);
lean_inc(v_fst_1163_);
lean_dec(v_a_1158_);
v___x_1166_ = lean_box(0);
v_isShared_1167_ = v_isSharedCheck_1186_;
goto v_resetjp_1165_;
}
v_resetjp_1165_:
{
size_t v___x_1168_; size_t v___x_1169_; uint8_t v___x_1170_; 
v___x_1168_ = lean_ptr_addr(v_type_1141_);
v___x_1169_ = lean_ptr_addr(v_fst_1148_);
v___x_1170_ = lean_usize_dec_eq(v___x_1168_, v___x_1169_);
if (v___x_1170_ == 0)
{
lean_object* v___x_1171_; 
lean_inc(v_declName_1140_);
lean_del_object(v___x_1166_);
lean_del_object(v___x_1161_);
lean_dec_ref_known(v_e_1024_, 4);
v___x_1171_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__5(v_declName_1140_, v_fst_1148_, v_fst_1153_, v_fst_1163_, v_nondep_1144_, v_snd_1164_, v_a_1027_, v_a_1028_, v_a_1159_);
return v___x_1171_;
}
else
{
size_t v___x_1172_; size_t v___x_1173_; uint8_t v___x_1174_; 
v___x_1172_ = lean_ptr_addr(v_value_1142_);
v___x_1173_ = lean_ptr_addr(v_fst_1153_);
v___x_1174_ = lean_usize_dec_eq(v___x_1172_, v___x_1173_);
if (v___x_1174_ == 0)
{
lean_object* v___x_1175_; 
lean_inc(v_declName_1140_);
lean_del_object(v___x_1166_);
lean_del_object(v___x_1161_);
lean_dec_ref_known(v_e_1024_, 4);
v___x_1175_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__5(v_declName_1140_, v_fst_1148_, v_fst_1153_, v_fst_1163_, v_nondep_1144_, v_snd_1164_, v_a_1027_, v_a_1028_, v_a_1159_);
return v___x_1175_;
}
else
{
size_t v___x_1176_; size_t v___x_1177_; uint8_t v___x_1178_; 
v___x_1176_ = lean_ptr_addr(v_body_1143_);
v___x_1177_ = lean_ptr_addr(v_fst_1163_);
v___x_1178_ = lean_usize_dec_eq(v___x_1176_, v___x_1177_);
if (v___x_1178_ == 0)
{
lean_object* v___x_1179_; 
lean_inc(v_declName_1140_);
lean_del_object(v___x_1166_);
lean_del_object(v___x_1161_);
lean_dec_ref_known(v_e_1024_, 4);
v___x_1179_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__5(v_declName_1140_, v_fst_1148_, v_fst_1153_, v_fst_1163_, v_nondep_1144_, v_snd_1164_, v_a_1027_, v_a_1028_, v_a_1159_);
return v___x_1179_;
}
else
{
lean_object* v___x_1181_; 
lean_dec(v_fst_1163_);
lean_dec(v_fst_1153_);
lean_dec(v_fst_1148_);
if (v_isShared_1167_ == 0)
{
lean_ctor_set(v___x_1166_, 0, v_e_1024_);
v___x_1181_ = v___x_1166_;
goto v_reusejp_1180_;
}
else
{
lean_object* v_reuseFailAlloc_1185_; 
v_reuseFailAlloc_1185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1185_, 0, v_e_1024_);
lean_ctor_set(v_reuseFailAlloc_1185_, 1, v_snd_1164_);
v___x_1181_ = v_reuseFailAlloc_1185_;
goto v_reusejp_1180_;
}
v_reusejp_1180_:
{
lean_object* v___x_1183_; 
if (v_isShared_1162_ == 0)
{
lean_ctor_set(v___x_1161_, 0, v___x_1181_);
v___x_1183_ = v___x_1161_;
goto v_reusejp_1182_;
}
else
{
lean_object* v_reuseFailAlloc_1184_; 
v_reuseFailAlloc_1184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1184_, 0, v___x_1181_);
lean_ctor_set(v_reuseFailAlloc_1184_, 1, v_a_1159_);
v___x_1183_ = v_reuseFailAlloc_1184_;
goto v_reusejp_1182_;
}
v_reusejp_1182_:
{
return v___x_1183_;
}
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_1153_);
lean_dec(v_fst_1148_);
lean_dec_ref_known(v_e_1024_, 4);
return v___x_1157_;
}
}
else
{
lean_dec(v_fst_1148_);
lean_dec_ref_known(v_e_1024_, 4);
lean_dec(v_offset_1025_);
return v___x_1150_;
}
}
else
{
lean_dec_ref_known(v_e_1024_, 4);
lean_dec(v_offset_1025_);
return v___x_1145_;
}
}
case 10:
{
lean_object* v_data_1188_; lean_object* v_expr_1189_; lean_object* v___x_1190_; 
v_data_1188_ = lean_ctor_get(v_e_1024_, 0);
v_expr_1189_ = lean_ctor_get(v_e_1024_, 1);
lean_inc_ref(v_expr_1189_);
v___x_1190_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__0_spec__0(v_n_1021_, v_beginIdx_1022_, v_subst_1023_, v_expr_1189_, v_offset_1025_, v_a_1026_, v_a_1027_, v_a_1028_, v_a_1029_);
if (lean_ptr_tag(v___x_1190_) == 0)
{
lean_object* v_a_1191_; lean_object* v_a_1192_; lean_object* v___x_1194_; uint8_t v_isShared_1195_; uint8_t v_isSharedCheck_1212_; 
v_a_1191_ = lean_ctor_get(v___x_1190_, 0);
v_a_1192_ = lean_ctor_get(v___x_1190_, 1);
v_isSharedCheck_1212_ = !lean_is_exclusive(v___x_1190_);
if (v_isSharedCheck_1212_ == 0)
{
v___x_1194_ = v___x_1190_;
v_isShared_1195_ = v_isSharedCheck_1212_;
goto v_resetjp_1193_;
}
else
{
lean_inc(v_a_1192_);
lean_inc(v_a_1191_);
lean_dec(v___x_1190_);
v___x_1194_ = lean_box(0);
v_isShared_1195_ = v_isSharedCheck_1212_;
goto v_resetjp_1193_;
}
v_resetjp_1193_:
{
lean_object* v_fst_1196_; lean_object* v_snd_1197_; lean_object* v___x_1199_; uint8_t v_isShared_1200_; uint8_t v_isSharedCheck_1211_; 
v_fst_1196_ = lean_ctor_get(v_a_1191_, 0);
v_snd_1197_ = lean_ctor_get(v_a_1191_, 1);
v_isSharedCheck_1211_ = !lean_is_exclusive(v_a_1191_);
if (v_isSharedCheck_1211_ == 0)
{
v___x_1199_ = v_a_1191_;
v_isShared_1200_ = v_isSharedCheck_1211_;
goto v_resetjp_1198_;
}
else
{
lean_inc(v_snd_1197_);
lean_inc(v_fst_1196_);
lean_dec(v_a_1191_);
v___x_1199_ = lean_box(0);
v_isShared_1200_ = v_isSharedCheck_1211_;
goto v_resetjp_1198_;
}
v_resetjp_1198_:
{
size_t v___x_1201_; size_t v___x_1202_; uint8_t v___x_1203_; 
v___x_1201_ = lean_ptr_addr(v_expr_1189_);
v___x_1202_ = lean_ptr_addr(v_fst_1196_);
v___x_1203_ = lean_usize_dec_eq(v___x_1201_, v___x_1202_);
if (v___x_1203_ == 0)
{
lean_object* v___x_1204_; 
lean_inc(v_data_1188_);
lean_del_object(v___x_1199_);
lean_del_object(v___x_1194_);
lean_dec_ref_known(v_e_1024_, 2);
v___x_1204_ = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__6(v_data_1188_, v_fst_1196_, v_snd_1197_, v_a_1027_, v_a_1028_, v_a_1192_);
return v___x_1204_;
}
else
{
lean_object* v___x_1206_; 
lean_dec(v_fst_1196_);
if (v_isShared_1200_ == 0)
{
lean_ctor_set(v___x_1199_, 0, v_e_1024_);
v___x_1206_ = v___x_1199_;
goto v_reusejp_1205_;
}
else
{
lean_object* v_reuseFailAlloc_1210_; 
v_reuseFailAlloc_1210_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1210_, 0, v_e_1024_);
lean_ctor_set(v_reuseFailAlloc_1210_, 1, v_snd_1197_);
v___x_1206_ = v_reuseFailAlloc_1210_;
goto v_reusejp_1205_;
}
v_reusejp_1205_:
{
lean_object* v___x_1208_; 
if (v_isShared_1195_ == 0)
{
lean_ctor_set(v___x_1194_, 0, v___x_1206_);
v___x_1208_ = v___x_1194_;
goto v_reusejp_1207_;
}
else
{
lean_object* v_reuseFailAlloc_1209_; 
v_reuseFailAlloc_1209_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1209_, 0, v___x_1206_);
lean_ctor_set(v_reuseFailAlloc_1209_, 1, v_a_1192_);
v___x_1208_ = v_reuseFailAlloc_1209_;
goto v_reusejp_1207_;
}
v_reusejp_1207_:
{
return v___x_1208_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_1024_, 2);
return v___x_1190_;
}
}
case 11:
{
lean_object* v_typeName_1213_; lean_object* v_idx_1214_; lean_object* v_struct_1215_; lean_object* v___x_1216_; 
v_typeName_1213_ = lean_ctor_get(v_e_1024_, 0);
v_idx_1214_ = lean_ctor_get(v_e_1024_, 1);
v_struct_1215_ = lean_ctor_get(v_e_1024_, 2);
lean_inc_ref(v_struct_1215_);
v___x_1216_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__0_spec__0(v_n_1021_, v_beginIdx_1022_, v_subst_1023_, v_struct_1215_, v_offset_1025_, v_a_1026_, v_a_1027_, v_a_1028_, v_a_1029_);
if (lean_ptr_tag(v___x_1216_) == 0)
{
lean_object* v_a_1217_; lean_object* v_a_1218_; lean_object* v___x_1220_; uint8_t v_isShared_1221_; uint8_t v_isSharedCheck_1238_; 
v_a_1217_ = lean_ctor_get(v___x_1216_, 0);
v_a_1218_ = lean_ctor_get(v___x_1216_, 1);
v_isSharedCheck_1238_ = !lean_is_exclusive(v___x_1216_);
if (v_isSharedCheck_1238_ == 0)
{
v___x_1220_ = v___x_1216_;
v_isShared_1221_ = v_isSharedCheck_1238_;
goto v_resetjp_1219_;
}
else
{
lean_inc(v_a_1218_);
lean_inc(v_a_1217_);
lean_dec(v___x_1216_);
v___x_1220_ = lean_box(0);
v_isShared_1221_ = v_isSharedCheck_1238_;
goto v_resetjp_1219_;
}
v_resetjp_1219_:
{
lean_object* v_fst_1222_; lean_object* v_snd_1223_; lean_object* v___x_1225_; uint8_t v_isShared_1226_; uint8_t v_isSharedCheck_1237_; 
v_fst_1222_ = lean_ctor_get(v_a_1217_, 0);
v_snd_1223_ = lean_ctor_get(v_a_1217_, 1);
v_isSharedCheck_1237_ = !lean_is_exclusive(v_a_1217_);
if (v_isSharedCheck_1237_ == 0)
{
v___x_1225_ = v_a_1217_;
v_isShared_1226_ = v_isSharedCheck_1237_;
goto v_resetjp_1224_;
}
else
{
lean_inc(v_snd_1223_);
lean_inc(v_fst_1222_);
lean_dec(v_a_1217_);
v___x_1225_ = lean_box(0);
v_isShared_1226_ = v_isSharedCheck_1237_;
goto v_resetjp_1224_;
}
v_resetjp_1224_:
{
size_t v___x_1227_; size_t v___x_1228_; uint8_t v___x_1229_; 
v___x_1227_ = lean_ptr_addr(v_struct_1215_);
v___x_1228_ = lean_ptr_addr(v_fst_1222_);
v___x_1229_ = lean_usize_dec_eq(v___x_1227_, v___x_1228_);
if (v___x_1229_ == 0)
{
lean_object* v___x_1230_; 
lean_inc(v_idx_1214_);
lean_inc(v_typeName_1213_);
lean_del_object(v___x_1225_);
lean_del_object(v___x_1220_);
lean_dec_ref_known(v_e_1024_, 3);
v___x_1230_ = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__7(v_typeName_1213_, v_idx_1214_, v_fst_1222_, v_snd_1223_, v_a_1027_, v_a_1028_, v_a_1218_);
return v___x_1230_;
}
else
{
lean_object* v___x_1232_; 
lean_dec(v_fst_1222_);
if (v_isShared_1226_ == 0)
{
lean_ctor_set(v___x_1225_, 0, v_e_1024_);
v___x_1232_ = v___x_1225_;
goto v_reusejp_1231_;
}
else
{
lean_object* v_reuseFailAlloc_1236_; 
v_reuseFailAlloc_1236_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1236_, 0, v_e_1024_);
lean_ctor_set(v_reuseFailAlloc_1236_, 1, v_snd_1223_);
v___x_1232_ = v_reuseFailAlloc_1236_;
goto v_reusejp_1231_;
}
v_reusejp_1231_:
{
lean_object* v___x_1234_; 
if (v_isShared_1221_ == 0)
{
lean_ctor_set(v___x_1220_, 0, v___x_1232_);
v___x_1234_ = v___x_1220_;
goto v_reusejp_1233_;
}
else
{
lean_object* v_reuseFailAlloc_1235_; 
v_reuseFailAlloc_1235_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1235_, 0, v___x_1232_);
lean_ctor_set(v_reuseFailAlloc_1235_, 1, v_a_1218_);
v___x_1234_ = v_reuseFailAlloc_1235_;
goto v_reusejp_1233_;
}
v_reusejp_1233_:
{
return v___x_1234_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_1024_, 3);
return v___x_1216_;
}
}
default: 
{
lean_object* v___x_1239_; lean_object* v___x_1240_; 
lean_dec(v_offset_1025_);
lean_dec_ref(v_e_1024_);
v___x_1239_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1___closed__3, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1___closed__3_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1___closed__3);
v___x_1240_ = l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8(v___x_1239_, v_a_1026_, v_a_1027_, v_a_1028_, v_a_1029_);
return v___x_1240_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__0_spec__0(lean_object* v_n_1241_, lean_object* v_beginIdx_1242_, lean_object* v_subst_1243_, lean_object* v_e_1244_, lean_object* v_offset_1245_, lean_object* v_a_1246_, uint8_t v_a_1247_, lean_object* v_a_1248_, lean_object* v_a_1249_){
_start:
{
lean_object* v_key_1250_; lean_object* v___x_1251_; 
lean_inc(v_offset_1245_);
lean_inc_ref(v_e_1244_);
v_key_1250_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_key_1250_, 0, v_e_1244_);
lean_ctor_set(v_key_1250_, 1, v_offset_1245_);
v___x_1251_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1_spec__3___redArg(v_a_1246_, v_key_1250_);
if (lean_obj_tag(v___x_1251_) == 1)
{
lean_object* v_val_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; 
lean_dec_ref_known(v_key_1250_, 2);
lean_dec(v_offset_1245_);
lean_dec_ref(v_e_1244_);
v_val_1252_ = lean_ctor_get(v___x_1251_, 0);
lean_inc(v_val_1252_);
lean_dec_ref_known(v___x_1251_, 1);
v___x_1253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1253_, 0, v_val_1252_);
lean_ctor_set(v___x_1253_, 1, v_a_1246_);
v___x_1254_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1254_, 0, v___x_1253_);
lean_ctor_set(v___x_1254_, 1, v_a_1249_);
return v___x_1254_;
}
else
{
lean_dec(v___x_1251_);
switch(lean_ptr_tag(v_e_1244_))
{
case 0:
{
lean_object* v_deBruijnIndex_1255_; uint8_t v___x_1256_; 
v_deBruijnIndex_1255_ = lean_ctor_get(v_e_1244_, 0);
v___x_1256_ = lean_nat_dec_le(v_offset_1245_, v_deBruijnIndex_1255_);
if (v___x_1256_ == 0)
{
lean_object* v___x_1257_; 
lean_dec(v_offset_1245_);
v___x_1257_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1250_, v_e_1244_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
return v___x_1257_;
}
else
{
lean_object* v___x_1258_; uint8_t v___x_1259_; 
lean_inc(v_deBruijnIndex_1255_);
lean_dec_ref_known(v_e_1244_, 1);
v___x_1258_ = lean_nat_add(v_offset_1245_, v_n_1241_);
v___x_1259_ = lean_nat_dec_lt(v_deBruijnIndex_1255_, v___x_1258_);
lean_dec(v___x_1258_);
if (v___x_1259_ == 0)
{
lean_object* v___x_1260_; lean_object* v___x_1261_; 
lean_dec(v_offset_1245_);
v___x_1260_ = lean_nat_sub(v_deBruijnIndex_1255_, v_n_1241_);
lean_dec(v_deBruijnIndex_1255_);
v___x_1261_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__0___redArg(v___x_1260_, v_a_1249_);
if (lean_ptr_tag(v___x_1261_) == 0)
{
lean_object* v_a_1262_; lean_object* v_a_1263_; lean_object* v___x_1264_; 
v_a_1262_ = lean_ctor_get(v___x_1261_, 0);
lean_inc(v_a_1262_);
v_a_1263_ = lean_ctor_get(v___x_1261_, 1);
lean_inc(v_a_1263_);
lean_dec_ref_known(v___x_1261_, 2);
v___x_1264_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1250_, v_a_1262_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1263_);
return v___x_1264_;
}
else
{
lean_object* v_a_1265_; lean_object* v_a_1266_; lean_object* v___x_1268_; uint8_t v_isShared_1269_; uint8_t v_isSharedCheck_1273_; 
lean_dec_ref_known(v_key_1250_, 2);
lean_dec_ref(v_a_1246_);
v_a_1265_ = lean_ctor_get(v___x_1261_, 0);
v_a_1266_ = lean_ctor_get(v___x_1261_, 1);
v_isSharedCheck_1273_ = !lean_is_exclusive(v___x_1261_);
if (v_isSharedCheck_1273_ == 0)
{
v___x_1268_ = v___x_1261_;
v_isShared_1269_ = v_isSharedCheck_1273_;
goto v_resetjp_1267_;
}
else
{
lean_inc(v_a_1266_);
lean_inc(v_a_1265_);
lean_dec(v___x_1261_);
v___x_1268_ = lean_box(0);
v_isShared_1269_ = v_isSharedCheck_1273_;
goto v_resetjp_1267_;
}
v_resetjp_1267_:
{
lean_object* v___x_1271_; 
if (v_isShared_1269_ == 0)
{
v___x_1271_ = v___x_1268_;
goto v_reusejp_1270_;
}
else
{
lean_object* v_reuseFailAlloc_1272_; 
v_reuseFailAlloc_1272_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1272_, 0, v_a_1265_);
lean_ctor_set(v_reuseFailAlloc_1272_, 1, v_a_1266_);
v___x_1271_ = v_reuseFailAlloc_1272_;
goto v_reusejp_1270_;
}
v_reusejp_1270_:
{
return v___x_1271_;
}
}
}
}
else
{
lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v_v_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; 
v___x_1274_ = lean_nat_add(v_beginIdx_1242_, v_deBruijnIndex_1255_);
lean_dec(v_deBruijnIndex_1255_);
v___x_1275_ = lean_nat_sub(v___x_1274_, v_offset_1245_);
lean_dec(v___x_1274_);
v_v_1276_ = lean_array_fget_borrowed(v_subst_1243_, v___x_1275_);
lean_dec(v___x_1275_);
v___x_1277_ = lean_unsigned_to_nat(0u);
lean_inc(v_v_1276_);
v___x_1278_ = l_Lean_Meta_Sym_liftLooseBVarsS_x27(v_v_1276_, v___x_1277_, v_offset_1245_, v_a_1247_, v_a_1248_, v_a_1249_);
lean_dec(v_offset_1245_);
if (lean_ptr_tag(v___x_1278_) == 0)
{
lean_object* v_a_1279_; lean_object* v_a_1280_; lean_object* v___x_1281_; 
v_a_1279_ = lean_ctor_get(v___x_1278_, 0);
lean_inc(v_a_1279_);
v_a_1280_ = lean_ctor_get(v___x_1278_, 1);
lean_inc(v_a_1280_);
lean_dec_ref_known(v___x_1278_, 2);
v___x_1281_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1250_, v_a_1279_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1280_);
return v___x_1281_;
}
else
{
lean_object* v_a_1282_; lean_object* v_a_1283_; lean_object* v___x_1285_; uint8_t v_isShared_1286_; uint8_t v_isSharedCheck_1290_; 
lean_dec_ref_known(v_key_1250_, 2);
lean_dec_ref(v_a_1246_);
v_a_1282_ = lean_ctor_get(v___x_1278_, 0);
v_a_1283_ = lean_ctor_get(v___x_1278_, 1);
v_isSharedCheck_1290_ = !lean_is_exclusive(v___x_1278_);
if (v_isSharedCheck_1290_ == 0)
{
v___x_1285_ = v___x_1278_;
v_isShared_1286_ = v_isSharedCheck_1290_;
goto v_resetjp_1284_;
}
else
{
lean_inc(v_a_1283_);
lean_inc(v_a_1282_);
lean_dec(v___x_1278_);
v___x_1285_ = lean_box(0);
v_isShared_1286_ = v_isSharedCheck_1290_;
goto v_resetjp_1284_;
}
v_resetjp_1284_:
{
lean_object* v___x_1288_; 
if (v_isShared_1286_ == 0)
{
v___x_1288_ = v___x_1285_;
goto v_reusejp_1287_;
}
else
{
lean_object* v_reuseFailAlloc_1289_; 
v_reuseFailAlloc_1289_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1289_, 0, v_a_1282_);
lean_ctor_set(v_reuseFailAlloc_1289_, 1, v_a_1283_);
v___x_1288_ = v_reuseFailAlloc_1289_;
goto v_reusejp_1287_;
}
v_reusejp_1287_:
{
return v___x_1288_;
}
}
}
}
}
}
case 9:
{
lean_object* v___x_1291_; 
lean_dec(v_offset_1245_);
v___x_1291_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1250_, v_e_1244_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
return v___x_1291_;
}
case 2:
{
lean_object* v___x_1292_; 
lean_dec(v_offset_1245_);
v___x_1292_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1250_, v_e_1244_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
return v___x_1292_;
}
case 1:
{
lean_object* v___x_1293_; 
lean_dec(v_offset_1245_);
v___x_1293_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1250_, v_e_1244_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
return v___x_1293_;
}
case 4:
{
lean_object* v___x_1294_; 
lean_dec(v_offset_1245_);
v___x_1294_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1250_, v_e_1244_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
return v___x_1294_;
}
case 3:
{
lean_object* v___x_1295_; 
lean_dec(v_offset_1245_);
v___x_1295_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1250_, v_e_1244_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
return v___x_1295_;
}
default: 
{
lean_object* v___x_1296_; uint8_t v___x_1297_; 
v___x_1296_ = l_Lean_Expr_looseBVarRange(v_e_1244_);
v___x_1297_ = lean_nat_dec_le(v___x_1296_, v_offset_1245_);
lean_dec(v___x_1296_);
if (v___x_1297_ == 0)
{
switch(lean_ptr_tag(v_e_1244_))
{
case 9:
{
lean_object* v___x_1298_; 
lean_dec(v_offset_1245_);
v___x_1298_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1250_, v_e_1244_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
return v___x_1298_;
}
case 2:
{
lean_object* v___x_1299_; 
lean_dec(v_offset_1245_);
v___x_1299_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1250_, v_e_1244_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
return v___x_1299_;
}
case 0:
{
lean_object* v___x_1300_; 
lean_dec(v_offset_1245_);
v___x_1300_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1250_, v_e_1244_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
return v___x_1300_;
}
case 1:
{
lean_object* v___x_1301_; 
lean_dec(v_offset_1245_);
v___x_1301_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1250_, v_e_1244_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
return v___x_1301_;
}
case 4:
{
lean_object* v___x_1302_; 
lean_dec(v_offset_1245_);
v___x_1302_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1250_, v_e_1244_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
return v___x_1302_;
}
case 3:
{
lean_object* v___x_1303_; 
lean_dec(v_offset_1245_);
v___x_1303_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1250_, v_e_1244_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
return v___x_1303_;
}
default: 
{
lean_object* v___x_1304_; 
v___x_1304_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__0(v_n_1241_, v_beginIdx_1242_, v_subst_1243_, v_e_1244_, v_offset_1245_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
if (lean_ptr_tag(v___x_1304_) == 0)
{
lean_object* v_a_1305_; lean_object* v_a_1306_; lean_object* v_fst_1307_; lean_object* v_snd_1308_; lean_object* v___x_1309_; 
v_a_1305_ = lean_ctor_get(v___x_1304_, 0);
lean_inc(v_a_1305_);
v_a_1306_ = lean_ctor_get(v___x_1304_, 1);
lean_inc(v_a_1306_);
lean_dec_ref_known(v___x_1304_, 2);
v_fst_1307_ = lean_ctor_get(v_a_1305_, 0);
lean_inc(v_fst_1307_);
v_snd_1308_ = lean_ctor_get(v_a_1305_, 1);
lean_inc(v_snd_1308_);
lean_dec(v_a_1305_);
v___x_1309_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1250_, v_fst_1307_, v_snd_1308_, v_a_1247_, v_a_1248_, v_a_1306_);
return v___x_1309_;
}
else
{
lean_dec_ref_known(v_key_1250_, 2);
return v___x_1304_;
}
}
}
}
else
{
lean_object* v___x_1310_; 
lean_dec(v_offset_1245_);
v___x_1310_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1250_, v_e_1244_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
return v___x_1310_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__0_spec__0___boxed(lean_object* v_n_1311_, lean_object* v_beginIdx_1312_, lean_object* v_subst_1313_, lean_object* v_e_1314_, lean_object* v_offset_1315_, lean_object* v_a_1316_, lean_object* v_a_1317_, lean_object* v_a_1318_, lean_object* v_a_1319_){
_start:
{
uint8_t v_a_boxed_1320_; lean_object* v_res_1321_; 
v_a_boxed_1320_ = lean_unbox(v_a_1317_);
v_res_1321_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__0_spec__0(v_n_1311_, v_beginIdx_1312_, v_subst_1313_, v_e_1314_, v_offset_1315_, v_a_1316_, v_a_boxed_1320_, v_a_1318_, v_a_1319_);
lean_dec_ref(v_a_1318_);
lean_dec_ref(v_subst_1313_);
lean_dec(v_beginIdx_1312_);
lean_dec(v_n_1311_);
return v_res_1321_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__0___boxed(lean_object* v_n_1322_, lean_object* v_beginIdx_1323_, lean_object* v_subst_1324_, lean_object* v_e_1325_, lean_object* v_offset_1326_, lean_object* v_a_1327_, lean_object* v_a_1328_, lean_object* v_a_1329_, lean_object* v_a_1330_){
_start:
{
uint8_t v_a_boxed_1331_; lean_object* v_res_1332_; 
v_a_boxed_1331_ = lean_unbox(v_a_1328_);
v_res_1332_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__0(v_n_1322_, v_beginIdx_1323_, v_subst_1324_, v_e_1325_, v_offset_1326_, v_a_1327_, v_a_boxed_1331_, v_a_1329_, v_a_1330_);
lean_dec_ref(v_a_1329_);
lean_dec_ref(v_subst_1324_);
lean_dec(v_beginIdx_1323_);
lean_dec(v_n_1322_);
return v_res_1332_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27___closed__1(void){
_start:
{
lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; 
v___x_1334_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1___closed__2));
v___x_1335_ = lean_unsigned_to_nat(34u);
v___x_1336_ = lean_unsigned_to_nat(58u);
v___x_1337_ = ((lean_object*)(l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27___closed__0));
v___x_1338_ = ((lean_object*)(l_Lean_Meta_Sym_instantiateRevRangeS___closed__3));
v___x_1339_ = l_mkPanicMessageWithDecl(v___x_1338_, v___x_1337_, v___x_1336_, v___x_1335_, v___x_1334_);
return v___x_1339_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27___closed__2(void){
_start:
{
lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; 
v___x_1340_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1___closed__2));
v___x_1341_ = lean_unsigned_to_nat(32u);
v___x_1342_ = lean_unsigned_to_nat(57u);
v___x_1343_ = ((lean_object*)(l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27___closed__0));
v___x_1344_ = ((lean_object*)(l_Lean_Meta_Sym_instantiateRevRangeS___closed__3));
v___x_1345_ = l_mkPanicMessageWithDecl(v___x_1344_, v___x_1343_, v___x_1342_, v___x_1341_, v___x_1340_);
return v___x_1345_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27(lean_object* v_e_1346_, lean_object* v_beginIdx_1347_, lean_object* v_endIdx_1348_, lean_object* v_subst_1349_, uint8_t v_a_1350_, lean_object* v_a_1351_, lean_object* v_a_1352_){
_start:
{
uint8_t v___x_1353_; 
v___x_1353_ = lean_nat_dec_lt(v_endIdx_1348_, v_beginIdx_1347_);
if (v___x_1353_ == 0)
{
lean_object* v___x_1354_; uint8_t v___x_1355_; 
v___x_1354_ = lean_array_get_size(v_subst_1349_);
v___x_1355_ = lean_nat_dec_lt(v___x_1354_, v_endIdx_1348_);
if (v___x_1355_ == 0)
{
lean_object* v_n_1356_; lean_object* v___x_1357_; 
v_n_1356_ = lean_nat_sub(v_endIdx_1348_, v_beginIdx_1347_);
v___x_1357_ = lean_unsigned_to_nat(0u);
switch(lean_ptr_tag(v_e_1346_))
{
case 0:
{
lean_object* v_deBruijnIndex_1358_; uint8_t v___x_1359_; 
v_deBruijnIndex_1358_ = lean_ctor_get(v_e_1346_, 0);
v___x_1359_ = lean_nat_dec_le(v___x_1357_, v_deBruijnIndex_1358_);
if (v___x_1359_ == 0)
{
lean_object* v___x_1360_; 
lean_dec(v_n_1356_);
v___x_1360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1360_, 0, v_e_1346_);
lean_ctor_set(v___x_1360_, 1, v_a_1352_);
return v___x_1360_;
}
else
{
uint8_t v___x_1361_; 
lean_inc(v_deBruijnIndex_1358_);
lean_dec_ref_known(v_e_1346_, 1);
v___x_1361_ = lean_nat_dec_lt(v_deBruijnIndex_1358_, v_n_1356_);
if (v___x_1361_ == 0)
{
lean_object* v___x_1362_; lean_object* v___x_1363_; 
v___x_1362_ = lean_nat_sub(v_deBruijnIndex_1358_, v_n_1356_);
lean_dec(v_n_1356_);
lean_dec(v_deBruijnIndex_1358_);
v___x_1363_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__0___redArg(v___x_1362_, v_a_1352_);
return v___x_1363_;
}
else
{
lean_object* v___x_1364_; lean_object* v_v_1365_; lean_object* v___x_1366_; 
lean_dec(v_n_1356_);
v___x_1364_ = lean_nat_add(v_beginIdx_1347_, v_deBruijnIndex_1358_);
lean_dec(v_deBruijnIndex_1358_);
v_v_1365_ = lean_array_fget_borrowed(v_subst_1349_, v___x_1364_);
lean_dec(v___x_1364_);
lean_inc(v_v_1365_);
v___x_1366_ = l_Lean_Meta_Sym_liftLooseBVarsS_x27(v_v_1365_, v___x_1357_, v___x_1357_, v_a_1350_, v_a_1351_, v_a_1352_);
return v___x_1366_;
}
}
}
case 9:
{
lean_object* v___x_1367_; 
lean_dec(v_n_1356_);
v___x_1367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1367_, 0, v_e_1346_);
lean_ctor_set(v___x_1367_, 1, v_a_1352_);
return v___x_1367_;
}
case 2:
{
lean_object* v___x_1368_; 
lean_dec(v_n_1356_);
v___x_1368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1368_, 0, v_e_1346_);
lean_ctor_set(v___x_1368_, 1, v_a_1352_);
return v___x_1368_;
}
case 1:
{
lean_object* v___x_1369_; 
lean_dec(v_n_1356_);
v___x_1369_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1369_, 0, v_e_1346_);
lean_ctor_set(v___x_1369_, 1, v_a_1352_);
return v___x_1369_;
}
case 4:
{
lean_object* v___x_1370_; 
lean_dec(v_n_1356_);
v___x_1370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1370_, 0, v_e_1346_);
lean_ctor_set(v___x_1370_, 1, v_a_1352_);
return v___x_1370_;
}
case 3:
{
lean_object* v___x_1371_; 
lean_dec(v_n_1356_);
v___x_1371_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1371_, 0, v_e_1346_);
lean_ctor_set(v___x_1371_, 1, v_a_1352_);
return v___x_1371_;
}
default: 
{
lean_object* v___x_1372_; uint8_t v___x_1373_; 
v___x_1372_ = l_Lean_Expr_looseBVarRange(v_e_1346_);
v___x_1373_ = lean_nat_dec_le(v___x_1372_, v___x_1357_);
lean_dec(v___x_1372_);
if (v___x_1373_ == 0)
{
switch(lean_ptr_tag(v_e_1346_))
{
case 9:
{
lean_object* v___x_1374_; 
lean_dec(v_n_1356_);
v___x_1374_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1374_, 0, v_e_1346_);
lean_ctor_set(v___x_1374_, 1, v_a_1352_);
return v___x_1374_;
}
case 2:
{
lean_object* v___x_1375_; 
lean_dec(v_n_1356_);
v___x_1375_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1375_, 0, v_e_1346_);
lean_ctor_set(v___x_1375_, 1, v_a_1352_);
return v___x_1375_;
}
case 0:
{
lean_object* v___x_1376_; 
lean_dec(v_n_1356_);
v___x_1376_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1376_, 0, v_e_1346_);
lean_ctor_set(v___x_1376_, 1, v_a_1352_);
return v___x_1376_;
}
case 1:
{
lean_object* v___x_1377_; 
lean_dec(v_n_1356_);
v___x_1377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1377_, 0, v_e_1346_);
lean_ctor_set(v___x_1377_, 1, v_a_1352_);
return v___x_1377_;
}
case 4:
{
lean_object* v___x_1378_; 
lean_dec(v_n_1356_);
v___x_1378_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1378_, 0, v_e_1346_);
lean_ctor_set(v___x_1378_, 1, v_a_1352_);
return v___x_1378_;
}
case 3:
{
lean_object* v___x_1379_; 
lean_dec(v_n_1356_);
v___x_1379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1379_, 0, v_e_1346_);
lean_ctor_set(v___x_1379_, 1, v_a_1352_);
return v___x_1379_;
}
default: 
{
lean_object* v___x_1380_; lean_object* v___x_1381_; 
v___x_1380_ = lean_obj_once(&l_Lean_Meta_Sym_instantiateRevRangeS___lam__0___closed__1, &l_Lean_Meta_Sym_instantiateRevRangeS___lam__0___closed__1_once, _init_l_Lean_Meta_Sym_instantiateRevRangeS___lam__0___closed__1);
v___x_1381_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__0(v_n_1356_, v_beginIdx_1347_, v_subst_1349_, v_e_1346_, v___x_1357_, v___x_1380_, v_a_1350_, v_a_1351_, v_a_1352_);
lean_dec(v_n_1356_);
if (lean_ptr_tag(v___x_1381_) == 0)
{
lean_object* v_a_1382_; lean_object* v_a_1383_; lean_object* v___x_1385_; uint8_t v_isShared_1386_; uint8_t v_isSharedCheck_1391_; 
v_a_1382_ = lean_ctor_get(v___x_1381_, 0);
v_a_1383_ = lean_ctor_get(v___x_1381_, 1);
v_isSharedCheck_1391_ = !lean_is_exclusive(v___x_1381_);
if (v_isSharedCheck_1391_ == 0)
{
v___x_1385_ = v___x_1381_;
v_isShared_1386_ = v_isSharedCheck_1391_;
goto v_resetjp_1384_;
}
else
{
lean_inc(v_a_1383_);
lean_inc(v_a_1382_);
lean_dec(v___x_1381_);
v___x_1385_ = lean_box(0);
v_isShared_1386_ = v_isSharedCheck_1391_;
goto v_resetjp_1384_;
}
v_resetjp_1384_:
{
lean_object* v_fst_1387_; lean_object* v___x_1389_; 
v_fst_1387_ = lean_ctor_get(v_a_1382_, 0);
lean_inc(v_fst_1387_);
lean_dec(v_a_1382_);
if (v_isShared_1386_ == 0)
{
lean_ctor_set(v___x_1385_, 0, v_fst_1387_);
v___x_1389_ = v___x_1385_;
goto v_reusejp_1388_;
}
else
{
lean_object* v_reuseFailAlloc_1390_; 
v_reuseFailAlloc_1390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1390_, 0, v_fst_1387_);
lean_ctor_set(v_reuseFailAlloc_1390_, 1, v_a_1383_);
v___x_1389_ = v_reuseFailAlloc_1390_;
goto v_reusejp_1388_;
}
v_reusejp_1388_:
{
return v___x_1389_;
}
}
}
else
{
lean_object* v_a_1392_; lean_object* v_a_1393_; lean_object* v___x_1395_; uint8_t v_isShared_1396_; uint8_t v_isSharedCheck_1400_; 
v_a_1392_ = lean_ctor_get(v___x_1381_, 0);
v_a_1393_ = lean_ctor_get(v___x_1381_, 1);
v_isSharedCheck_1400_ = !lean_is_exclusive(v___x_1381_);
if (v_isSharedCheck_1400_ == 0)
{
v___x_1395_ = v___x_1381_;
v_isShared_1396_ = v_isSharedCheck_1400_;
goto v_resetjp_1394_;
}
else
{
lean_inc(v_a_1393_);
lean_inc(v_a_1392_);
lean_dec(v___x_1381_);
v___x_1395_ = lean_box(0);
v_isShared_1396_ = v_isSharedCheck_1400_;
goto v_resetjp_1394_;
}
v_resetjp_1394_:
{
lean_object* v___x_1398_; 
if (v_isShared_1396_ == 0)
{
v___x_1398_ = v___x_1395_;
goto v_reusejp_1397_;
}
else
{
lean_object* v_reuseFailAlloc_1399_; 
v_reuseFailAlloc_1399_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1399_, 0, v_a_1392_);
lean_ctor_set(v_reuseFailAlloc_1399_, 1, v_a_1393_);
v___x_1398_ = v_reuseFailAlloc_1399_;
goto v_reusejp_1397_;
}
v_reusejp_1397_:
{
return v___x_1398_;
}
}
}
}
}
}
else
{
lean_object* v___x_1401_; 
lean_dec(v_n_1356_);
v___x_1401_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1401_, 0, v_e_1346_);
lean_ctor_set(v___x_1401_, 1, v_a_1352_);
return v___x_1401_;
}
}
}
}
else
{
lean_object* v___x_1402_; lean_object* v___x_1403_; 
lean_dec_ref(v_e_1346_);
v___x_1402_ = lean_obj_once(&l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27___closed__1, &l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27___closed__1_once, _init_l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27___closed__1);
v___x_1403_ = l_panic___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__1(v___x_1402_, v_a_1350_, v_a_1351_, v_a_1352_);
return v___x_1403_;
}
}
else
{
lean_object* v___x_1404_; lean_object* v___x_1405_; 
lean_dec_ref(v_e_1346_);
v___x_1404_ = lean_obj_once(&l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27___closed__2, &l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27___closed__2_once, _init_l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27___closed__2);
v___x_1405_ = l_panic___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27_spec__1(v___x_1404_, v_a_1350_, v_a_1351_, v_a_1352_);
return v___x_1405_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27___boxed(lean_object* v_e_1406_, lean_object* v_beginIdx_1407_, lean_object* v_endIdx_1408_, lean_object* v_subst_1409_, lean_object* v_a_1410_, lean_object* v_a_1411_, lean_object* v_a_1412_){
_start:
{
uint8_t v_a_boxed_1413_; lean_object* v_res_1414_; 
v_a_boxed_1413_ = lean_unbox(v_a_1410_);
v_res_1414_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27(v_e_1406_, v_beginIdx_1407_, v_endIdx_1408_, v_subst_1409_, v_a_boxed_1413_, v_a_1411_, v_a_1412_);
lean_dec_ref(v_a_1411_);
lean_dec_ref(v_subst_1409_);
lean_dec(v_endIdx_1408_);
lean_dec(v_beginIdx_1407_);
return v_res_1414_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateS_x27(lean_object* v_e_1415_, lean_object* v_subst_1416_, uint8_t v_a_1417_, lean_object* v_a_1418_, lean_object* v_a_1419_){
_start:
{
lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; 
v___x_1420_ = lean_unsigned_to_nat(0u);
v___x_1421_ = lean_array_get_size(v_subst_1416_);
v___x_1422_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27(v_e_1415_, v___x_1420_, v___x_1421_, v_subst_1416_, v_a_1417_, v_a_1418_, v_a_1419_);
return v___x_1422_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateS_x27___boxed(lean_object* v_e_1423_, lean_object* v_subst_1424_, lean_object* v_a_1425_, lean_object* v_a_1426_, lean_object* v_a_1427_){
_start:
{
uint8_t v_a_boxed_1428_; lean_object* v_res_1429_; 
v_a_boxed_1428_ = lean_unbox(v_a_1425_);
v_res_1429_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateS_x27(v_e_1423_, v_subst_1424_, v_a_boxed_1428_, v_a_1426_, v_a_1427_);
lean_dec_ref(v_a_1426_);
lean_dec_ref(v_subst_1424_);
return v_res_1429_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_instantiateS(lean_object* v_e_1430_, lean_object* v_subst_1431_, lean_object* v_a_1432_, lean_object* v_a_1433_, lean_object* v_a_1434_, lean_object* v_a_1435_, lean_object* v_a_1436_, lean_object* v_a_1437_){
_start:
{
lean_object* v___x_1439_; uint8_t v_debug_1440_; lean_object* v___x_1441_; lean_object* v_env_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; uint8_t v___x_1445_; lean_object* v___x_1446_; lean_object* v___y_1447_; uint8_t v___y_1448_; 
v___x_1439_ = lean_st_ref_get(v_a_1433_);
v_debug_1440_ = lean_ctor_get_uint8(v___x_1439_, sizeof(void*)*13);
lean_dec(v___x_1439_);
v___x_1441_ = lean_st_ref_get(v_a_1437_);
v_env_1442_ = lean_ctor_get(v___x_1441_, 0);
lean_inc_ref(v_env_1442_);
lean_dec(v___x_1441_);
v___x_1443_ = lean_box(v_debug_1440_);
v___x_1444_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateS_x27___boxed), 5, 3);
lean_closure_set(v___x_1444_, 0, v_e_1430_);
lean_closure_set(v___x_1444_, 1, v_subst_1431_);
lean_closure_set(v___x_1444_, 2, v___x_1443_);
v___x_1445_ = 0;
v___x_1446_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_1446_, 0, v_env_1442_);
lean_ctor_set_uint8(v___x_1446_, sizeof(void*)*1, v___x_1445_);
lean_ctor_set_uint8(v___x_1446_, sizeof(void*)*1 + 1, v___x_1445_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_runShareCommonM___redArg(v___x_1444_, v___x_1446_, v_a_1433_);
v___y_1447_ = _res.v0;
v___y_1448_ = _res.v1;
}
if (v___y_1448_ == 0)
{
if (lean_obj_tag(v___y_1447_) == 0)
{
lean_object* v___x_1449_; 
lean_dec_ref_known(v___y_1447_, 1);
v___x_1449_ = lean_obj_once(&l_Lean_Meta_Sym_instantiateRevRangeS___closed__2, &l_Lean_Meta_Sym_instantiateRevRangeS___closed__2_once, _init_l_Lean_Meta_Sym_instantiateRevRangeS___closed__2);
return l_panic___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__2(v___x_1449_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_, v_a_1436_, v_a_1437_);
}
else
{
lean_object* v_a_1452_; uint8_t v_tag_1453_; 
v_a_1452_ = lean_ctor_get(v___y_1447_, 0);
lean_inc(v_a_1452_);
lean_dec_ref_known(v___y_1447_, 1);
v_tag_1453_ = 0;
struct lean_results_1 _res = {v_a_1452_, v_tag_1453_};
return _res;
}
}
else
{
uint8_t v_tag_1454_; 
v_tag_1454_ = 1;
struct lean_results_1 _res = {v___y_1447_, v_tag_1454_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instantiateS___boxed(lean_object* v_e_1455_, lean_object* v_subst_1456_, lean_object* v_a_1457_, lean_object* v_a_1458_, lean_object* v_a_1459_, lean_object* v_a_1460_, lean_object* v_a_1461_, lean_object* v_a_1462_, lean_object* v_a_1463_){
_start:
{
lean_object* v_res_1464_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateS(v_e_1455_, v_subst_1456_, v_a_1457_, v_a_1458_, v_a_1459_, v_a_1460_, v_a_1461_, v_a_1462_);
v_res_1464_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1464_, 0, _res.v0);
}
lean_dec(v_a_1462_);
lean_dec_ref(v_a_1461_);
lean_dec(v_a_1460_);
lean_dec_ref(v_a_1459_);
lean_dec(v_a_1458_);
lean_dec_ref(v_a_1457_);
return v_res_1464_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_betaRevS_x27_go_spec__0_spec__0(lean_object* v_f_1465_, lean_object* v_a_1466_, uint8_t v___y_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_){
_start:
{
lean_object* v___y_1471_; 
if (v___y_1467_ == 0)
{
v___y_1471_ = v___y_1469_;
goto v___jp_1470_;
}
else
{
lean_object* v___x_1474_; 
v___x_1474_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_f_1465_, v___y_1467_, v___y_1468_, v___y_1469_);
if (lean_ptr_tag(v___x_1474_) == 0)
{
lean_object* v_a_1475_; lean_object* v___x_1476_; 
v_a_1475_ = lean_ctor_get(v___x_1474_, 1);
lean_inc(v_a_1475_);
lean_dec_ref_known(v___x_1474_, 2);
v___x_1476_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_a_1466_, v___y_1467_, v___y_1468_, v_a_1475_);
if (lean_ptr_tag(v___x_1476_) == 0)
{
lean_object* v_a_1477_; 
v_a_1477_ = lean_ctor_get(v___x_1476_, 1);
lean_inc(v_a_1477_);
lean_dec_ref_known(v___x_1476_, 2);
v___y_1471_ = v_a_1477_;
goto v___jp_1470_;
}
else
{
lean_object* v_a_1478_; lean_object* v_a_1479_; lean_object* v___x_1481_; uint8_t v_isShared_1482_; uint8_t v_isSharedCheck_1486_; 
lean_dec_ref(v_a_1466_);
lean_dec_ref(v_f_1465_);
v_a_1478_ = lean_ctor_get(v___x_1476_, 0);
v_a_1479_ = lean_ctor_get(v___x_1476_, 1);
v_isSharedCheck_1486_ = !lean_is_exclusive(v___x_1476_);
if (v_isSharedCheck_1486_ == 0)
{
v___x_1481_ = v___x_1476_;
v_isShared_1482_ = v_isSharedCheck_1486_;
goto v_resetjp_1480_;
}
else
{
lean_inc(v_a_1479_);
lean_inc(v_a_1478_);
lean_dec(v___x_1476_);
v___x_1481_ = lean_box(0);
v_isShared_1482_ = v_isSharedCheck_1486_;
goto v_resetjp_1480_;
}
v_resetjp_1480_:
{
lean_object* v___x_1484_; 
if (v_isShared_1482_ == 0)
{
v___x_1484_ = v___x_1481_;
goto v_reusejp_1483_;
}
else
{
lean_object* v_reuseFailAlloc_1485_; 
v_reuseFailAlloc_1485_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1485_, 0, v_a_1478_);
lean_ctor_set(v_reuseFailAlloc_1485_, 1, v_a_1479_);
v___x_1484_ = v_reuseFailAlloc_1485_;
goto v_reusejp_1483_;
}
v_reusejp_1483_:
{
return v___x_1484_;
}
}
}
}
else
{
lean_object* v_a_1487_; lean_object* v_a_1488_; lean_object* v___x_1490_; uint8_t v_isShared_1491_; uint8_t v_isSharedCheck_1495_; 
lean_dec_ref(v_a_1466_);
lean_dec_ref(v_f_1465_);
v_a_1487_ = lean_ctor_get(v___x_1474_, 0);
v_a_1488_ = lean_ctor_get(v___x_1474_, 1);
v_isSharedCheck_1495_ = !lean_is_exclusive(v___x_1474_);
if (v_isSharedCheck_1495_ == 0)
{
v___x_1490_ = v___x_1474_;
v_isShared_1491_ = v_isSharedCheck_1495_;
goto v_resetjp_1489_;
}
else
{
lean_inc(v_a_1488_);
lean_inc(v_a_1487_);
lean_dec(v___x_1474_);
v___x_1490_ = lean_box(0);
v_isShared_1491_ = v_isSharedCheck_1495_;
goto v_resetjp_1489_;
}
v_resetjp_1489_:
{
lean_object* v___x_1493_; 
if (v_isShared_1491_ == 0)
{
v___x_1493_ = v___x_1490_;
goto v_reusejp_1492_;
}
else
{
lean_object* v_reuseFailAlloc_1494_; 
v_reuseFailAlloc_1494_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1494_, 0, v_a_1487_);
lean_ctor_set(v_reuseFailAlloc_1494_, 1, v_a_1488_);
v___x_1493_ = v_reuseFailAlloc_1494_;
goto v_reusejp_1492_;
}
v_reusejp_1492_:
{
return v___x_1493_;
}
}
}
}
v___jp_1470_:
{
lean_object* v___x_1472_; lean_object* v___x_1473_; 
v___x_1472_ = l_Lean_Expr_app___override(v_f_1465_, v_a_1466_);
v___x_1473_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_1472_, v___y_1471_);
return v___x_1473_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_betaRevS_x27_go_spec__0_spec__0___boxed(lean_object* v_f_1496_, lean_object* v_a_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_){
_start:
{
uint8_t v___y_773__boxed_1501_; lean_object* v_res_1502_; 
v___y_773__boxed_1501_ = lean_unbox(v___y_1498_);
v_res_1502_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_betaRevS_x27_go_spec__0_spec__0(v_f_1496_, v_a_1497_, v___y_773__boxed_1501_, v___y_1499_, v___y_1500_);
lean_dec_ref(v___y_1499_);
return v_res_1502_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_betaRevS_x27_go_spec__0(lean_object* v_revArgs_1503_, lean_object* v_start_1504_, lean_object* v_b_1505_, lean_object* v_i_1506_, uint8_t v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_){
_start:
{
uint8_t v___x_1510_; 
v___x_1510_ = lean_nat_dec_le(v_i_1506_, v_start_1504_);
if (v___x_1510_ == 0)
{
lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v_i_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; 
v___x_1511_ = l_Lean_instInhabitedExpr;
v___x_1512_ = lean_unsigned_to_nat(1u);
v_i_1513_ = lean_nat_sub(v_i_1506_, v___x_1512_);
lean_dec(v_i_1506_);
v___x_1514_ = lean_array_get_borrowed(v___x_1511_, v_revArgs_1503_, v_i_1513_);
lean_inc(v___x_1514_);
v___x_1515_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_betaRevS_x27_go_spec__0_spec__0(v_b_1505_, v___x_1514_, v___y_1507_, v___y_1508_, v___y_1509_);
if (lean_ptr_tag(v___x_1515_) == 0)
{
lean_object* v_a_1516_; lean_object* v_a_1517_; 
v_a_1516_ = lean_ctor_get(v___x_1515_, 0);
lean_inc(v_a_1516_);
v_a_1517_ = lean_ctor_get(v___x_1515_, 1);
lean_inc(v_a_1517_);
lean_dec_ref_known(v___x_1515_, 2);
v_b_1505_ = v_a_1516_;
v_i_1506_ = v_i_1513_;
v___y_1509_ = v_a_1517_;
goto _start;
}
else
{
lean_dec(v_i_1513_);
return v___x_1515_;
}
}
else
{
lean_object* v___x_1519_; 
lean_dec(v_i_1506_);
v___x_1519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1519_, 0, v_b_1505_);
lean_ctor_set(v___x_1519_, 1, v___y_1509_);
return v___x_1519_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_betaRevS_x27_go_spec__0___boxed(lean_object* v_revArgs_1520_, lean_object* v_start_1521_, lean_object* v_b_1522_, lean_object* v_i_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_){
_start:
{
uint8_t v___y_836__boxed_1527_; lean_object* v_res_1528_; 
v___y_836__boxed_1527_ = lean_unbox(v___y_1524_);
v_res_1528_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_betaRevS_x27_go_spec__0(v_revArgs_1520_, v_start_1521_, v_b_1522_, v_i_1523_, v___y_836__boxed_1527_, v___y_1525_, v___y_1526_);
lean_dec_ref(v___y_1525_);
lean_dec(v_start_1521_);
lean_dec_ref(v_revArgs_1520_);
return v_res_1528_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_betaRevS_x27_go(lean_object* v_revArgs_1529_, lean_object* v_sz_1530_, lean_object* v_e_1531_, lean_object* v_i_1532_, uint8_t v_a_1533_, lean_object* v_a_1534_, lean_object* v_a_1535_){
_start:
{
switch(lean_ptr_tag(v_e_1531_))
{
case 6:
{
lean_object* v_body_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; uint8_t v___x_1539_; 
v_body_1536_ = lean_ctor_get(v_e_1531_, 2);
lean_inc_ref(v_body_1536_);
lean_dec_ref_known(v_e_1531_, 3);
v___x_1537_ = lean_unsigned_to_nat(1u);
v___x_1538_ = lean_nat_add(v_i_1532_, v___x_1537_);
lean_dec(v_i_1532_);
v___x_1539_ = lean_nat_dec_lt(v___x_1538_, v_sz_1530_);
if (v___x_1539_ == 0)
{
lean_object* v___x_1540_; 
lean_dec(v___x_1538_);
v___x_1540_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateS_x27(v_body_1536_, v_revArgs_1529_, v_a_1533_, v_a_1534_, v_a_1535_);
return v___x_1540_;
}
else
{
v_e_1531_ = v_body_1536_;
v_i_1532_ = v___x_1538_;
goto _start;
}
}
case 10:
{
lean_object* v_expr_1542_; 
v_expr_1542_ = lean_ctor_get(v_e_1531_, 1);
lean_inc_ref(v_expr_1542_);
lean_dec_ref_known(v_e_1531_, 2);
v_e_1531_ = v_expr_1542_;
goto _start;
}
default: 
{
lean_object* v_n_1544_; lean_object* v___x_1545_; 
v_n_1544_ = lean_nat_sub(v_sz_1530_, v_i_1532_);
lean_dec(v_i_1532_);
v___x_1545_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRangeS_x27(v_e_1531_, v_n_1544_, v_sz_1530_, v_revArgs_1529_, v_a_1533_, v_a_1534_, v_a_1535_);
if (lean_ptr_tag(v___x_1545_) == 0)
{
lean_object* v_a_1546_; lean_object* v_a_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; 
v_a_1546_ = lean_ctor_get(v___x_1545_, 0);
lean_inc(v_a_1546_);
v_a_1547_ = lean_ctor_get(v___x_1545_, 1);
lean_inc(v_a_1547_);
lean_dec_ref_known(v___x_1545_, 2);
v___x_1548_ = lean_unsigned_to_nat(0u);
v___x_1549_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_betaRevS_x27_go_spec__0(v_revArgs_1529_, v___x_1548_, v_a_1546_, v_n_1544_, v_a_1533_, v_a_1534_, v_a_1547_);
return v___x_1549_;
}
else
{
lean_dec(v_n_1544_);
return v___x_1545_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_betaRevS_x27_go___boxed(lean_object* v_revArgs_1550_, lean_object* v_sz_1551_, lean_object* v_e_1552_, lean_object* v_i_1553_, lean_object* v_a_1554_, lean_object* v_a_1555_, lean_object* v_a_1556_){
_start:
{
uint8_t v_a_boxed_1557_; lean_object* v_res_1558_; 
v_a_boxed_1557_ = lean_unbox(v_a_1554_);
v_res_1558_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_betaRevS_x27_go(v_revArgs_1550_, v_sz_1551_, v_e_1552_, v_i_1553_, v_a_boxed_1557_, v_a_1555_, v_a_1556_);
lean_dec_ref(v_a_1555_);
lean_dec(v_sz_1551_);
lean_dec_ref(v_revArgs_1550_);
return v_res_1558_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_betaRevS_x27(lean_object* v_f_1559_, lean_object* v_revArgs_1560_, uint8_t v_a_1561_, lean_object* v_a_1562_, lean_object* v_a_1563_){
_start:
{
lean_object* v_sz_1564_; lean_object* v___x_1565_; uint8_t v___x_1566_; 
v_sz_1564_ = lean_array_get_size(v_revArgs_1560_);
v___x_1565_ = lean_unsigned_to_nat(0u);
v___x_1566_ = lean_nat_dec_eq(v_sz_1564_, v___x_1565_);
if (v___x_1566_ == 0)
{
lean_object* v___x_1567_; 
v___x_1567_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_betaRevS_x27_go(v_revArgs_1560_, v_sz_1564_, v_f_1559_, v___x_1565_, v_a_1561_, v_a_1562_, v_a_1563_);
return v___x_1567_;
}
else
{
lean_object* v___x_1568_; 
v___x_1568_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1568_, 0, v_f_1559_);
lean_ctor_set(v___x_1568_, 1, v_a_1563_);
return v___x_1568_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_betaRevS_x27___boxed(lean_object* v_f_1569_, lean_object* v_revArgs_1570_, lean_object* v_a_1571_, lean_object* v_a_1572_, lean_object* v_a_1573_){
_start:
{
uint8_t v_a_boxed_1574_; lean_object* v_res_1575_; 
v_a_boxed_1574_ = lean_unbox(v_a_1571_);
v_res_1575_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_betaRevS_x27(v_f_1569_, v_revArgs_1570_, v_a_boxed_1574_, v_a_1572_, v_a_1573_);
lean_dec_ref(v_a_1572_);
lean_dec_ref(v_revArgs_1570_);
return v_res_1575_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_1576_, lean_object* v_x_1577_){
_start:
{
if (!lean_is_scalar(v_x_1577_))
{
lean_object* v_key_1578_; lean_object* v_value_1579_; lean_object* v_tail_1580_; lean_object* v___x_1582_; uint8_t v_isShared_1583_; uint8_t v_isSharedCheck_1610_; 
v_key_1578_ = lean_ctor_get(v_x_1577_, 0);
v_value_1579_ = lean_ctor_get(v_x_1577_, 1);
v_tail_1580_ = lean_ctor_get(v_x_1577_, 2);
v_isSharedCheck_1610_ = !lean_is_exclusive(v_x_1577_);
if (v_isSharedCheck_1610_ == 0)
{
v___x_1582_ = v_x_1577_;
v_isShared_1583_ = v_isSharedCheck_1610_;
goto v_resetjp_1581_;
}
else
{
lean_inc(v_tail_1580_);
lean_inc(v_value_1579_);
lean_inc(v_key_1578_);
lean_dec(v_x_1577_);
v___x_1582_ = lean_box(0);
v_isShared_1583_ = v_isSharedCheck_1610_;
goto v_resetjp_1581_;
}
v_resetjp_1581_:
{
lean_object* v_fst_1584_; lean_object* v_snd_1585_; lean_object* v___x_1586_; size_t v___x_1587_; size_t v___x_1588_; size_t v___x_1589_; uint64_t v___x_1590_; uint64_t v___x_1591_; uint64_t v___x_1592_; uint64_t v___x_1593_; uint64_t v___x_1594_; uint64_t v_fold_1595_; uint64_t v___x_1596_; uint64_t v___x_1597_; uint64_t v___x_1598_; size_t v___x_1599_; size_t v___x_1600_; size_t v___x_1601_; size_t v___x_1602_; size_t v___x_1603_; lean_object* v___x_1604_; lean_object* v___x_1606_; 
v_fst_1584_ = lean_ctor_get(v_key_1578_, 0);
v_snd_1585_ = lean_ctor_get(v_key_1578_, 1);
v___x_1586_ = lean_array_get_size(v_x_1576_);
v___x_1587_ = lean_ptr_addr(v_fst_1584_);
v___x_1588_ = ((size_t)3ULL);
v___x_1589_ = lean_usize_shift_right(v___x_1587_, v___x_1588_);
v___x_1590_ = lean_usize_to_uint64(v___x_1589_);
v___x_1591_ = lean_uint64_of_nat(v_snd_1585_);
v___x_1592_ = lean_uint64_mix_hash(v___x_1590_, v___x_1591_);
v___x_1593_ = 32ULL;
v___x_1594_ = lean_uint64_shift_right(v___x_1592_, v___x_1593_);
v_fold_1595_ = lean_uint64_xor(v___x_1592_, v___x_1594_);
v___x_1596_ = 16ULL;
v___x_1597_ = lean_uint64_shift_right(v_fold_1595_, v___x_1596_);
v___x_1598_ = lean_uint64_xor(v_fold_1595_, v___x_1597_);
v___x_1599_ = lean_uint64_to_usize(v___x_1598_);
v___x_1600_ = lean_usize_of_nat(v___x_1586_);
v___x_1601_ = ((size_t)1ULL);
v___x_1602_ = lean_usize_sub(v___x_1600_, v___x_1601_);
v___x_1603_ = lean_usize_land(v___x_1599_, v___x_1602_);
v___x_1604_ = lean_array_uget_borrowed(v_x_1576_, v___x_1603_);
lean_inc(v___x_1604_);
if (v_isShared_1583_ == 0)
{
lean_ctor_set(v___x_1582_, 2, v___x_1604_);
v___x_1606_ = v___x_1582_;
goto v_reusejp_1605_;
}
else
{
lean_object* v_reuseFailAlloc_1609_; 
v_reuseFailAlloc_1609_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1609_, 0, v_key_1578_);
lean_ctor_set(v_reuseFailAlloc_1609_, 1, v_value_1579_);
lean_ctor_set(v_reuseFailAlloc_1609_, 2, v___x_1604_);
v___x_1606_ = v_reuseFailAlloc_1609_;
goto v_reusejp_1605_;
}
v_reusejp_1605_:
{
lean_object* v___x_1607_; 
v___x_1607_ = lean_array_uset(v_x_1576_, v___x_1603_, v___x_1606_);
v_x_1576_ = v___x_1607_;
v_x_1577_ = v_tail_1580_;
goto _start;
}
}
}
else
{
return v_x_1576_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__1_spec__2___redArg(lean_object* v_i_1611_, lean_object* v_source_1612_, lean_object* v_target_1613_){
_start:
{
lean_object* v___x_1614_; uint8_t v___x_1615_; 
v___x_1614_ = lean_array_get_size(v_source_1612_);
v___x_1615_ = lean_nat_dec_lt(v_i_1611_, v___x_1614_);
if (v___x_1615_ == 0)
{
lean_dec_ref(v_source_1612_);
lean_dec(v_i_1611_);
return v_target_1613_;
}
else
{
lean_object* v_xs_1616_; lean_object* v_es_1617_; lean_object* v___x_1618_; lean_object* v_source_1619_; lean_object* v_target_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; 
v_xs_1616_ = lean_ensure_exclusive_array(v_source_1612_);
v_es_1617_ = lean_array_fget_borrowed(v_xs_1616_, v_i_1611_);
v___x_1618_ = lean_box(0);
v_source_1619_ = lean_array_fset_exclusive_no_dec(v_xs_1616_, v_i_1611_, v___x_1618_);
v_target_1620_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__1_spec__2_spec__3___redArg(v_target_1613_, v_es_1617_);
v___x_1621_ = lean_unsigned_to_nat(1u);
v___x_1622_ = lean_nat_add(v_i_1611_, v___x_1621_);
lean_dec(v_i_1611_);
v_i_1611_ = v___x_1622_;
v_source_1612_ = v_source_1619_;
v_target_1613_ = v_target_1620_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__1___redArg(lean_object* v_data_1624_){
_start:
{
lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v_nbuckets_1627_; lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; lean_object* v___x_1632_; 
v___x_1625_ = lean_array_get_size(v_data_1624_);
v___x_1626_ = lean_unsigned_to_nat(2u);
v_nbuckets_1627_ = lean_nat_mul(v___x_1625_, v___x_1626_);
v___x_1628_ = lean_unsigned_to_nat(0u);
v___x_1629_ = lean_box(0);
v___x_1630_ = lean_mk_array(v_nbuckets_1627_, v___x_1629_);
v___x_1631_ = lean_array_propagate_mark(v_data_1624_, v___x_1630_);
v___x_1632_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__1_spec__2___redArg(v___x_1628_, v_data_1624_, v___x_1631_);
return v___x_1632_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__2___redArg(lean_object* v_a_1633_, lean_object* v_b_1634_, lean_object* v_x_1635_){
_start:
{
if (!lean_is_scalar(v_x_1635_))
{
lean_object* v_key_1636_; lean_object* v_value_1637_; lean_object* v_tail_1638_; lean_object* v___x_1640_; uint8_t v_isShared_1641_; uint8_t v_isSharedCheck_1656_; 
v_key_1636_ = lean_ctor_get(v_x_1635_, 0);
v_value_1637_ = lean_ctor_get(v_x_1635_, 1);
v_tail_1638_ = lean_ctor_get(v_x_1635_, 2);
v_isSharedCheck_1656_ = !lean_is_exclusive(v_x_1635_);
if (v_isSharedCheck_1656_ == 0)
{
v___x_1640_ = v_x_1635_;
v_isShared_1641_ = v_isSharedCheck_1656_;
goto v_resetjp_1639_;
}
else
{
lean_inc(v_tail_1638_);
lean_inc(v_value_1637_);
lean_inc(v_key_1636_);
lean_dec(v_x_1635_);
v___x_1640_ = lean_box(0);
v_isShared_1641_ = v_isSharedCheck_1656_;
goto v_resetjp_1639_;
}
v_resetjp_1639_:
{
lean_object* v_fst_1647_; lean_object* v_snd_1648_; lean_object* v_fst_1649_; lean_object* v_snd_1650_; size_t v___x_1651_; size_t v___x_1652_; uint8_t v___x_1653_; 
v_fst_1647_ = lean_ctor_get(v_key_1636_, 0);
v_snd_1648_ = lean_ctor_get(v_key_1636_, 1);
v_fst_1649_ = lean_ctor_get(v_a_1633_, 0);
v_snd_1650_ = lean_ctor_get(v_a_1633_, 1);
v___x_1651_ = lean_ptr_addr(v_fst_1647_);
v___x_1652_ = lean_ptr_addr(v_fst_1649_);
v___x_1653_ = lean_usize_dec_eq(v___x_1651_, v___x_1652_);
if (v___x_1653_ == 0)
{
goto v___jp_1642_;
}
else
{
uint8_t v___x_1654_; 
v___x_1654_ = lean_nat_dec_eq(v_snd_1648_, v_snd_1650_);
if (v___x_1654_ == 0)
{
goto v___jp_1642_;
}
else
{
lean_object* v___x_1655_; 
lean_del_object(v___x_1640_);
lean_dec(v_value_1637_);
lean_dec(v_key_1636_);
v___x_1655_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1655_, 0, v_a_1633_);
lean_ctor_set(v___x_1655_, 1, v_b_1634_);
lean_ctor_set(v___x_1655_, 2, v_tail_1638_);
return v___x_1655_;
}
}
v___jp_1642_:
{
lean_object* v___x_1643_; lean_object* v___x_1645_; 
v___x_1643_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__2___redArg(v_a_1633_, v_b_1634_, v_tail_1638_);
if (v_isShared_1641_ == 0)
{
lean_ctor_set(v___x_1640_, 2, v___x_1643_);
v___x_1645_ = v___x_1640_;
goto v_reusejp_1644_;
}
else
{
lean_object* v_reuseFailAlloc_1646_; 
v_reuseFailAlloc_1646_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1646_, 0, v_key_1636_);
lean_ctor_set(v_reuseFailAlloc_1646_, 1, v_value_1637_);
lean_ctor_set(v_reuseFailAlloc_1646_, 2, v___x_1643_);
v___x_1645_ = v_reuseFailAlloc_1646_;
goto v_reusejp_1644_;
}
v_reusejp_1644_:
{
return v___x_1645_;
}
}
}
}
else
{
lean_dec(v_b_1634_);
lean_dec_ref(v_a_1633_);
return v_x_1635_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__0___redArg(lean_object* v_a_1657_, lean_object* v_x_1658_){
_start:
{
if (!lean_is_scalar(v_x_1658_))
{
lean_object* v_key_1660_; lean_object* v_tail_1661_; lean_object* v_fst_1662_; lean_object* v_snd_1663_; lean_object* v_fst_1664_; lean_object* v_snd_1665_; size_t v___x_1666_; size_t v___x_1667_; uint8_t v___x_1668_; 
v_key_1660_ = lean_ctor_get(v_x_1658_, 0);
v_tail_1661_ = lean_ctor_get(v_x_1658_, 2);
v_fst_1662_ = lean_ctor_get(v_key_1660_, 0);
v_snd_1663_ = lean_ctor_get(v_key_1660_, 1);
v_fst_1664_ = lean_ctor_get(v_a_1657_, 0);
v_snd_1665_ = lean_ctor_get(v_a_1657_, 1);
v___x_1666_ = lean_ptr_addr(v_fst_1662_);
v___x_1667_ = lean_ptr_addr(v_fst_1664_);
v___x_1668_ = lean_usize_dec_eq(v___x_1666_, v___x_1667_);
if (v___x_1668_ == 0)
{
v_x_1658_ = v_tail_1661_;
goto _start;
}
else
{
uint8_t v___x_1670_; 
v___x_1670_ = lean_nat_dec_eq(v_snd_1663_, v_snd_1665_);
if (v___x_1670_ == 0)
{
v_x_1658_ = v_tail_1661_;
goto _start;
}
else
{
return v___x_1670_;
}
}
}
else
{
uint8_t v___x_1659_; 
v___x_1659_ = 0;
return v___x_1659_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__0___redArg___boxed(lean_object* v_a_1672_, lean_object* v_x_1673_){
_start:
{
uint8_t v_res_1674_; lean_object* v_r_1675_; 
v_res_1674_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__0___redArg(v_a_1672_, v_x_1673_);
lean_dec(v_x_1673_);
lean_dec_ref(v_a_1672_);
v_r_1675_ = lean_box(v_res_1674_);
return v_r_1675_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0___redArg(lean_object* v_m_1676_, lean_object* v_a_1677_, lean_object* v_b_1678_){
_start:
{
lean_object* v_size_1679_; lean_object* v_buckets_1680_; lean_object* v___x_1682_; uint8_t v_isShared_1683_; uint8_t v_isSharedCheck_1730_; 
v_size_1679_ = lean_ctor_get(v_m_1676_, 0);
v_buckets_1680_ = lean_ctor_get(v_m_1676_, 1);
v_isSharedCheck_1730_ = !lean_is_exclusive(v_m_1676_);
if (v_isSharedCheck_1730_ == 0)
{
v___x_1682_ = v_m_1676_;
v_isShared_1683_ = v_isSharedCheck_1730_;
goto v_resetjp_1681_;
}
else
{
lean_inc(v_buckets_1680_);
lean_inc(v_size_1679_);
lean_dec(v_m_1676_);
v___x_1682_ = lean_box(0);
v_isShared_1683_ = v_isSharedCheck_1730_;
goto v_resetjp_1681_;
}
v_resetjp_1681_:
{
lean_object* v_fst_1684_; lean_object* v_snd_1685_; lean_object* v___x_1686_; size_t v___x_1687_; size_t v___x_1688_; size_t v___x_1689_; uint64_t v___x_1690_; uint64_t v___x_1691_; uint64_t v___x_1692_; uint64_t v___x_1693_; uint64_t v___x_1694_; uint64_t v_fold_1695_; uint64_t v___x_1696_; uint64_t v___x_1697_; uint64_t v___x_1698_; size_t v___x_1699_; size_t v___x_1700_; size_t v___x_1701_; size_t v___x_1702_; size_t v___x_1703_; lean_object* v_bkt_1704_; uint8_t v___x_1705_; 
v_fst_1684_ = lean_ctor_get(v_a_1677_, 0);
v_snd_1685_ = lean_ctor_get(v_a_1677_, 1);
v___x_1686_ = lean_array_get_size(v_buckets_1680_);
v___x_1687_ = lean_ptr_addr(v_fst_1684_);
v___x_1688_ = ((size_t)3ULL);
v___x_1689_ = lean_usize_shift_right(v___x_1687_, v___x_1688_);
v___x_1690_ = lean_usize_to_uint64(v___x_1689_);
v___x_1691_ = lean_uint64_of_nat(v_snd_1685_);
v___x_1692_ = lean_uint64_mix_hash(v___x_1690_, v___x_1691_);
v___x_1693_ = 32ULL;
v___x_1694_ = lean_uint64_shift_right(v___x_1692_, v___x_1693_);
v_fold_1695_ = lean_uint64_xor(v___x_1692_, v___x_1694_);
v___x_1696_ = 16ULL;
v___x_1697_ = lean_uint64_shift_right(v_fold_1695_, v___x_1696_);
v___x_1698_ = lean_uint64_xor(v_fold_1695_, v___x_1697_);
v___x_1699_ = lean_uint64_to_usize(v___x_1698_);
v___x_1700_ = lean_usize_of_nat(v___x_1686_);
v___x_1701_ = ((size_t)1ULL);
v___x_1702_ = lean_usize_sub(v___x_1700_, v___x_1701_);
v___x_1703_ = lean_usize_land(v___x_1699_, v___x_1702_);
v_bkt_1704_ = lean_array_uget_borrowed(v_buckets_1680_, v___x_1703_);
v___x_1705_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__0___redArg(v_a_1677_, v_bkt_1704_);
if (v___x_1705_ == 0)
{
lean_object* v___x_1706_; lean_object* v_size_x27_1707_; lean_object* v___x_1708_; lean_object* v_buckets_x27_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; uint8_t v___x_1715_; 
v___x_1706_ = lean_unsigned_to_nat(1u);
v_size_x27_1707_ = lean_nat_add(v_size_1679_, v___x_1706_);
lean_dec(v_size_1679_);
lean_inc(v_bkt_1704_);
v___x_1708_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1708_, 0, v_a_1677_);
lean_ctor_set(v___x_1708_, 1, v_b_1678_);
lean_ctor_set(v___x_1708_, 2, v_bkt_1704_);
v_buckets_x27_1709_ = lean_array_uset(v_buckets_1680_, v___x_1703_, v___x_1708_);
v___x_1710_ = lean_unsigned_to_nat(4u);
v___x_1711_ = lean_nat_mul(v_size_x27_1707_, v___x_1710_);
v___x_1712_ = lean_unsigned_to_nat(3u);
v___x_1713_ = lean_nat_div(v___x_1711_, v___x_1712_);
lean_dec(v___x_1711_);
v___x_1714_ = lean_array_get_size(v_buckets_x27_1709_);
v___x_1715_ = lean_nat_dec_le(v___x_1713_, v___x_1714_);
lean_dec(v___x_1713_);
if (v___x_1715_ == 0)
{
lean_object* v_val_1716_; lean_object* v___x_1718_; 
v_val_1716_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__1___redArg(v_buckets_x27_1709_);
if (v_isShared_1683_ == 0)
{
lean_ctor_set(v___x_1682_, 1, v_val_1716_);
lean_ctor_set(v___x_1682_, 0, v_size_x27_1707_);
v___x_1718_ = v___x_1682_;
goto v_reusejp_1717_;
}
else
{
lean_object* v_reuseFailAlloc_1719_; 
v_reuseFailAlloc_1719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1719_, 0, v_size_x27_1707_);
lean_ctor_set(v_reuseFailAlloc_1719_, 1, v_val_1716_);
v___x_1718_ = v_reuseFailAlloc_1719_;
goto v_reusejp_1717_;
}
v_reusejp_1717_:
{
return v___x_1718_;
}
}
else
{
lean_object* v___x_1721_; 
if (v_isShared_1683_ == 0)
{
lean_ctor_set(v___x_1682_, 1, v_buckets_x27_1709_);
lean_ctor_set(v___x_1682_, 0, v_size_x27_1707_);
v___x_1721_ = v___x_1682_;
goto v_reusejp_1720_;
}
else
{
lean_object* v_reuseFailAlloc_1722_; 
v_reuseFailAlloc_1722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1722_, 0, v_size_x27_1707_);
lean_ctor_set(v_reuseFailAlloc_1722_, 1, v_buckets_x27_1709_);
v___x_1721_ = v_reuseFailAlloc_1722_;
goto v_reusejp_1720_;
}
v_reusejp_1720_:
{
return v___x_1721_;
}
}
}
else
{
lean_object* v___x_1723_; lean_object* v_buckets_x27_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1728_; 
lean_inc(v_bkt_1704_);
v___x_1723_ = lean_box(0);
v_buckets_x27_1724_ = lean_array_uset(v_buckets_1680_, v___x_1703_, v___x_1723_);
v___x_1725_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__2___redArg(v_a_1677_, v_b_1678_, v_bkt_1704_);
v___x_1726_ = lean_array_uset(v_buckets_x27_1724_, v___x_1703_, v___x_1725_);
if (v_isShared_1683_ == 0)
{
lean_ctor_set(v___x_1682_, 1, v___x_1726_);
v___x_1728_ = v___x_1682_;
goto v_reusejp_1727_;
}
else
{
lean_object* v_reuseFailAlloc_1729_; 
v_reuseFailAlloc_1729_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1729_, 0, v_size_1679_);
lean_ctor_set(v_reuseFailAlloc_1729_, 1, v___x_1726_);
v___x_1728_ = v_reuseFailAlloc_1729_;
goto v_reusejp_1727_;
}
v_reusejp_1727_:
{
return v___x_1728_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save___redArg(lean_object* v_key_1731_, lean_object* v_r_1732_, lean_object* v_a_1733_, lean_object* v_a_1734_){
_start:
{
lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; 
lean_inc_ref(v_r_1732_);
v___x_1735_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0___redArg(v_a_1733_, v_key_1731_, v_r_1732_);
v___x_1736_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1736_, 0, v_r_1732_);
lean_ctor_set(v___x_1736_, 1, v___x_1735_);
v___x_1737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1737_, 0, v___x_1736_);
lean_ctor_set(v___x_1737_, 1, v_a_1734_);
return v___x_1737_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save(lean_object* v_key_1738_, lean_object* v_r_1739_, lean_object* v_a_1740_, uint8_t v_a_1741_, lean_object* v_a_1742_, lean_object* v_a_1743_){
_start:
{
lean_object* v___x_1744_; 
v___x_1744_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save___redArg(v_key_1738_, v_r_1739_, v_a_1740_, v_a_1743_);
return v___x_1744_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save___boxed(lean_object* v_key_1745_, lean_object* v_r_1746_, lean_object* v_a_1747_, lean_object* v_a_1748_, lean_object* v_a_1749_, lean_object* v_a_1750_){
_start:
{
uint8_t v_a_boxed_1751_; lean_object* v_res_1752_; 
v_a_boxed_1751_ = lean_unbox(v_a_1748_);
v_res_1752_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save(v_key_1745_, v_r_1746_, v_a_1747_, v_a_boxed_1751_, v_a_1749_, v_a_1750_);
lean_dec_ref(v_a_1749_);
return v_res_1752_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0(lean_object* v_00_u03b2_1753_, lean_object* v_m_1754_, lean_object* v_a_1755_, lean_object* v_b_1756_){
_start:
{
lean_object* v___x_1757_; 
v___x_1757_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0___redArg(v_m_1754_, v_a_1755_, v_b_1756_);
return v___x_1757_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__0(lean_object* v_00_u03b2_1758_, lean_object* v_a_1759_, lean_object* v_x_1760_){
_start:
{
uint8_t v___x_1761_; 
v___x_1761_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__0___redArg(v_a_1759_, v_x_1760_);
return v___x_1761_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1762_, lean_object* v_a_1763_, lean_object* v_x_1764_){
_start:
{
uint8_t v_res_1765_; lean_object* v_r_1766_; 
v_res_1765_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__0(v_00_u03b2_1762_, v_a_1763_, v_x_1764_);
lean_dec(v_x_1764_);
lean_dec_ref(v_a_1763_);
v_r_1766_ = lean_box(v_res_1765_);
return v_r_1766_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__1(lean_object* v_00_u03b2_1767_, lean_object* v_data_1768_){
_start:
{
lean_object* v___x_1769_; 
v___x_1769_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__1___redArg(v_data_1768_);
return v___x_1769_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__2(lean_object* v_00_u03b2_1770_, lean_object* v_a_1771_, lean_object* v_b_1772_, lean_object* v_x_1773_){
_start:
{
lean_object* v___x_1774_; 
v___x_1774_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__2___redArg(v_a_1771_, v_b_1772_, v_x_1773_);
return v___x_1774_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_1775_, lean_object* v_i_1776_, lean_object* v_source_1777_, lean_object* v_target_1778_){
_start:
{
lean_object* v___x_1779_; 
v___x_1779_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__1_spec__2___redArg(v_i_1776_, v_source_1777_, v_target_1778_);
return v___x_1779_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_1780_, lean_object* v_x_1781_, lean_object* v_x_1782_){
_start:
{
lean_object* v___x_1783_; 
v___x_1783_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save_spec__0_spec__1_spec__2_spec__3___redArg(v_x_1781_, v_x_1782_);
return v___x_1783_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitBVar_spec__0___redArg(lean_object* v_idx_1784_, lean_object* v___y_1785_, lean_object* v___y_1786_){
_start:
{
lean_object* v___x_1787_; lean_object* v___x_1788_; 
v___x_1787_ = l_Lean_Expr_bvar___override(v_idx_1784_);
v___x_1788_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_1787_, v___y_1786_);
if (lean_ptr_tag(v___x_1788_) == 0)
{
lean_object* v_a_1789_; lean_object* v_a_1790_; lean_object* v___x_1792_; uint8_t v_isShared_1793_; uint8_t v_isSharedCheck_1798_; 
v_a_1789_ = lean_ctor_get(v___x_1788_, 0);
v_a_1790_ = lean_ctor_get(v___x_1788_, 1);
v_isSharedCheck_1798_ = !lean_is_exclusive(v___x_1788_);
if (v_isSharedCheck_1798_ == 0)
{
v___x_1792_ = v___x_1788_;
v_isShared_1793_ = v_isSharedCheck_1798_;
goto v_resetjp_1791_;
}
else
{
lean_inc(v_a_1790_);
lean_inc(v_a_1789_);
lean_dec(v___x_1788_);
v___x_1792_ = lean_box(0);
v_isShared_1793_ = v_isSharedCheck_1798_;
goto v_resetjp_1791_;
}
v_resetjp_1791_:
{
lean_object* v___x_1794_; lean_object* v___x_1796_; 
v___x_1794_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1794_, 0, v_a_1789_);
lean_ctor_set(v___x_1794_, 1, v___y_1785_);
if (v_isShared_1793_ == 0)
{
lean_ctor_set(v___x_1792_, 0, v___x_1794_);
v___x_1796_ = v___x_1792_;
goto v_reusejp_1795_;
}
else
{
lean_object* v_reuseFailAlloc_1797_; 
v_reuseFailAlloc_1797_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1797_, 0, v___x_1794_);
lean_ctor_set(v_reuseFailAlloc_1797_, 1, v_a_1790_);
v___x_1796_ = v_reuseFailAlloc_1797_;
goto v_reusejp_1795_;
}
v_reusejp_1795_:
{
return v___x_1796_;
}
}
}
else
{
lean_object* v_a_1799_; lean_object* v_a_1800_; lean_object* v___x_1802_; uint8_t v_isShared_1803_; uint8_t v_isSharedCheck_1807_; 
lean_dec_ref(v___y_1785_);
v_a_1799_ = lean_ctor_get(v___x_1788_, 0);
v_a_1800_ = lean_ctor_get(v___x_1788_, 1);
v_isSharedCheck_1807_ = !lean_is_exclusive(v___x_1788_);
if (v_isSharedCheck_1807_ == 0)
{
v___x_1802_ = v___x_1788_;
v_isShared_1803_ = v_isSharedCheck_1807_;
goto v_resetjp_1801_;
}
else
{
lean_inc(v_a_1800_);
lean_inc(v_a_1799_);
lean_dec(v___x_1788_);
v___x_1802_ = lean_box(0);
v_isShared_1803_ = v_isSharedCheck_1807_;
goto v_resetjp_1801_;
}
v_resetjp_1801_:
{
lean_object* v___x_1805_; 
if (v_isShared_1803_ == 0)
{
v___x_1805_ = v___x_1802_;
goto v_reusejp_1804_;
}
else
{
lean_object* v_reuseFailAlloc_1806_; 
v_reuseFailAlloc_1806_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1806_, 0, v_a_1799_);
lean_ctor_set(v_reuseFailAlloc_1806_, 1, v_a_1800_);
v___x_1805_ = v_reuseFailAlloc_1806_;
goto v_reusejp_1804_;
}
v_reusejp_1804_:
{
return v___x_1805_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitBVar_spec__0(lean_object* v_idx_1808_, lean_object* v___y_1809_, uint8_t v___y_1810_, lean_object* v___y_1811_, lean_object* v___y_1812_){
_start:
{
lean_object* v___x_1813_; 
v___x_1813_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitBVar_spec__0___redArg(v_idx_1808_, v___y_1809_, v___y_1812_);
return v___x_1813_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitBVar_spec__0___boxed(lean_object* v_idx_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_, lean_object* v___y_1817_, lean_object* v___y_1818_){
_start:
{
uint8_t v___y_476__boxed_1819_; lean_object* v_res_1820_; 
v___y_476__boxed_1819_ = lean_unbox(v___y_1816_);
v_res_1820_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitBVar_spec__0(v_idx_1814_, v___y_1815_, v___y_476__boxed_1819_, v___y_1817_, v___y_1818_);
lean_dec_ref(v___y_1817_);
return v_res_1820_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitBVar(lean_object* v_subst_1821_, lean_object* v_e_1822_, lean_object* v_bidx_1823_, lean_object* v_offset_1824_, lean_object* v_a_1825_, uint8_t v_a_1826_, lean_object* v_a_1827_, lean_object* v_a_1828_){
_start:
{
uint8_t v___x_1829_; 
v___x_1829_ = lean_nat_dec_le(v_offset_1824_, v_bidx_1823_);
if (v___x_1829_ == 0)
{
lean_object* v___x_1830_; lean_object* v___x_1831_; 
v___x_1830_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1830_, 0, v_e_1822_);
lean_ctor_set(v___x_1830_, 1, v_a_1825_);
v___x_1831_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1831_, 0, v___x_1830_);
lean_ctor_set(v___x_1831_, 1, v_a_1828_);
return v___x_1831_;
}
else
{
lean_object* v_n_1832_; lean_object* v___x_1833_; uint8_t v___x_1834_; 
lean_dec_ref(v_e_1822_);
v_n_1832_ = lean_array_get_size(v_subst_1821_);
v___x_1833_ = lean_nat_add(v_offset_1824_, v_n_1832_);
v___x_1834_ = lean_nat_dec_lt(v_bidx_1823_, v___x_1833_);
lean_dec(v___x_1833_);
if (v___x_1834_ == 0)
{
lean_object* v___x_1835_; lean_object* v___x_1836_; 
v___x_1835_ = lean_nat_sub(v_bidx_1823_, v_n_1832_);
v___x_1836_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitBVar_spec__0___redArg(v___x_1835_, v_a_1825_, v_a_1828_);
return v___x_1836_;
}
else
{
lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; lean_object* v_v_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; 
v___x_1837_ = lean_nat_sub(v_bidx_1823_, v_offset_1824_);
v___x_1838_ = lean_nat_sub(v_n_1832_, v___x_1837_);
lean_dec(v___x_1837_);
v___x_1839_ = lean_unsigned_to_nat(1u);
v___x_1840_ = lean_nat_sub(v___x_1838_, v___x_1839_);
lean_dec(v___x_1838_);
v_v_1841_ = lean_array_fget_borrowed(v_subst_1821_, v___x_1840_);
lean_dec(v___x_1840_);
v___x_1842_ = lean_unsigned_to_nat(0u);
lean_inc(v_v_1841_);
v___x_1843_ = l_Lean_Meta_Sym_liftLooseBVarsS_x27(v_v_1841_, v___x_1842_, v_offset_1824_, v_a_1826_, v_a_1827_, v_a_1828_);
if (lean_ptr_tag(v___x_1843_) == 0)
{
lean_object* v_a_1844_; lean_object* v_a_1845_; lean_object* v___x_1847_; uint8_t v_isShared_1848_; uint8_t v_isSharedCheck_1853_; 
v_a_1844_ = lean_ctor_get(v___x_1843_, 0);
v_a_1845_ = lean_ctor_get(v___x_1843_, 1);
v_isSharedCheck_1853_ = !lean_is_exclusive(v___x_1843_);
if (v_isSharedCheck_1853_ == 0)
{
v___x_1847_ = v___x_1843_;
v_isShared_1848_ = v_isSharedCheck_1853_;
goto v_resetjp_1846_;
}
else
{
lean_inc(v_a_1845_);
lean_inc(v_a_1844_);
lean_dec(v___x_1843_);
v___x_1847_ = lean_box(0);
v_isShared_1848_ = v_isSharedCheck_1853_;
goto v_resetjp_1846_;
}
v_resetjp_1846_:
{
lean_object* v___x_1849_; lean_object* v___x_1851_; 
v___x_1849_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1849_, 0, v_a_1844_);
lean_ctor_set(v___x_1849_, 1, v_a_1825_);
if (v_isShared_1848_ == 0)
{
lean_ctor_set(v___x_1847_, 0, v___x_1849_);
v___x_1851_ = v___x_1847_;
goto v_reusejp_1850_;
}
else
{
lean_object* v_reuseFailAlloc_1852_; 
v_reuseFailAlloc_1852_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1852_, 0, v___x_1849_);
lean_ctor_set(v_reuseFailAlloc_1852_, 1, v_a_1845_);
v___x_1851_ = v_reuseFailAlloc_1852_;
goto v_reusejp_1850_;
}
v_reusejp_1850_:
{
return v___x_1851_;
}
}
}
else
{
lean_object* v_a_1854_; lean_object* v_a_1855_; lean_object* v___x_1857_; uint8_t v_isShared_1858_; uint8_t v_isSharedCheck_1862_; 
lean_dec_ref(v_a_1825_);
v_a_1854_ = lean_ctor_get(v___x_1843_, 0);
v_a_1855_ = lean_ctor_get(v___x_1843_, 1);
v_isSharedCheck_1862_ = !lean_is_exclusive(v___x_1843_);
if (v_isSharedCheck_1862_ == 0)
{
v___x_1857_ = v___x_1843_;
v_isShared_1858_ = v_isSharedCheck_1862_;
goto v_resetjp_1856_;
}
else
{
lean_inc(v_a_1855_);
lean_inc(v_a_1854_);
lean_dec(v___x_1843_);
v___x_1857_ = lean_box(0);
v_isShared_1858_ = v_isSharedCheck_1862_;
goto v_resetjp_1856_;
}
v_resetjp_1856_:
{
lean_object* v___x_1860_; 
if (v_isShared_1858_ == 0)
{
v___x_1860_ = v___x_1857_;
goto v_reusejp_1859_;
}
else
{
lean_object* v_reuseFailAlloc_1861_; 
v_reuseFailAlloc_1861_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1861_, 0, v_a_1854_);
lean_ctor_set(v_reuseFailAlloc_1861_, 1, v_a_1855_);
v___x_1860_ = v_reuseFailAlloc_1861_;
goto v_reusejp_1859_;
}
v_reusejp_1859_:
{
return v___x_1860_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitBVar___boxed(lean_object* v_subst_1863_, lean_object* v_e_1864_, lean_object* v_bidx_1865_, lean_object* v_offset_1866_, lean_object* v_a_1867_, lean_object* v_a_1868_, lean_object* v_a_1869_, lean_object* v_a_1870_){
_start:
{
uint8_t v_a_boxed_1871_; lean_object* v_res_1872_; 
v_a_boxed_1871_ = lean_unbox(v_a_1868_);
v_res_1872_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitBVar(v_subst_1863_, v_e_1864_, v_bidx_1865_, v_offset_1866_, v_a_1867_, v_a_boxed_1871_, v_a_1869_, v_a_1870_);
lean_dec_ref(v_a_1869_);
lean_dec(v_offset_1866_);
lean_dec(v_bidx_1865_);
lean_dec_ref(v_subst_1863_);
return v_res_1872_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitAppDefault(lean_object* v_subst_1873_, lean_object* v_e_1874_, lean_object* v_offset_1875_, lean_object* v_a_1876_, uint8_t v_a_1877_, lean_object* v_a_1878_, lean_object* v_a_1879_){
_start:
{
if (lean_ptr_tag(v_e_1874_) == 5)
{
lean_object* v_fn_1880_; lean_object* v_arg_1881_; lean_object* v_key_1882_; lean_object* v___y_1884_; lean_object* v___x_1890_; 
v_fn_1880_ = lean_ctor_get(v_e_1874_, 0);
v_arg_1881_ = lean_ctor_get(v_e_1874_, 1);
lean_inc(v_offset_1875_);
lean_inc_ref(v_e_1874_);
v_key_1882_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_key_1882_, 0, v_e_1874_);
lean_ctor_set(v_key_1882_, 1, v_offset_1875_);
v___x_1890_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1_spec__3___redArg(v_a_1876_, v_key_1882_);
if (lean_obj_tag(v___x_1890_) == 1)
{
lean_object* v_val_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; 
lean_dec_ref_known(v_key_1882_, 2);
lean_dec_ref_known(v_e_1874_, 2);
lean_dec(v_offset_1875_);
v_val_1891_ = lean_ctor_get(v___x_1890_, 0);
lean_inc(v_val_1891_);
lean_dec_ref_known(v___x_1890_, 1);
v___x_1892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1892_, 0, v_val_1891_);
lean_ctor_set(v___x_1892_, 1, v_a_1876_);
v___x_1893_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1893_, 0, v___x_1892_);
lean_ctor_set(v___x_1893_, 1, v_a_1879_);
return v___x_1893_;
}
else
{
lean_object* v___x_1894_; 
lean_dec(v___x_1890_);
lean_inc(v_offset_1875_);
lean_inc_ref(v_fn_1880_);
v___x_1894_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitAppDefault(v_subst_1873_, v_fn_1880_, v_offset_1875_, v_a_1876_, v_a_1877_, v_a_1878_, v_a_1879_);
if (lean_ptr_tag(v___x_1894_) == 0)
{
lean_object* v_a_1895_; lean_object* v_a_1896_; lean_object* v_fst_1897_; lean_object* v_snd_1898_; lean_object* v___x_1899_; 
v_a_1895_ = lean_ctor_get(v___x_1894_, 0);
lean_inc(v_a_1895_);
v_a_1896_ = lean_ctor_get(v___x_1894_, 1);
lean_inc(v_a_1896_);
lean_dec_ref_known(v___x_1894_, 2);
v_fst_1897_ = lean_ctor_get(v_a_1895_, 0);
lean_inc(v_fst_1897_);
v_snd_1898_ = lean_ctor_get(v_a_1895_, 1);
lean_inc(v_snd_1898_);
lean_dec(v_a_1895_);
lean_inc_ref(v_arg_1881_);
v___x_1899_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitChild(v_subst_1873_, v_arg_1881_, v_offset_1875_, v_snd_1898_, v_a_1877_, v_a_1878_, v_a_1896_);
if (lean_ptr_tag(v___x_1899_) == 0)
{
lean_object* v_a_1900_; lean_object* v_a_1901_; lean_object* v_fst_1902_; lean_object* v_snd_1903_; size_t v___x_1904_; size_t v___x_1905_; uint8_t v___x_1906_; 
v_a_1900_ = lean_ctor_get(v___x_1899_, 0);
lean_inc(v_a_1900_);
v_a_1901_ = lean_ctor_get(v___x_1899_, 1);
lean_inc(v_a_1901_);
lean_dec_ref_known(v___x_1899_, 2);
v_fst_1902_ = lean_ctor_get(v_a_1900_, 0);
lean_inc(v_fst_1902_);
v_snd_1903_ = lean_ctor_get(v_a_1900_, 1);
lean_inc(v_snd_1903_);
lean_dec(v_a_1900_);
v___x_1904_ = lean_ptr_addr(v_fn_1880_);
v___x_1905_ = lean_ptr_addr(v_fst_1897_);
v___x_1906_ = lean_usize_dec_eq(v___x_1904_, v___x_1905_);
if (v___x_1906_ == 0)
{
lean_object* v___x_1907_; 
lean_dec_ref_known(v_e_1874_, 2);
v___x_1907_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__2(v_fst_1897_, v_fst_1902_, v_snd_1903_, v_a_1877_, v_a_1878_, v_a_1901_);
v___y_1884_ = v___x_1907_;
goto v___jp_1883_;
}
else
{
size_t v___x_1908_; size_t v___x_1909_; uint8_t v___x_1910_; 
v___x_1908_ = lean_ptr_addr(v_arg_1881_);
v___x_1909_ = lean_ptr_addr(v_fst_1902_);
v___x_1910_ = lean_usize_dec_eq(v___x_1908_, v___x_1909_);
if (v___x_1910_ == 0)
{
lean_object* v___x_1911_; 
lean_dec_ref_known(v_e_1874_, 2);
v___x_1911_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__2(v_fst_1897_, v_fst_1902_, v_snd_1903_, v_a_1877_, v_a_1878_, v_a_1901_);
v___y_1884_ = v___x_1911_;
goto v___jp_1883_;
}
else
{
lean_object* v___x_1912_; 
lean_dec(v_fst_1902_);
lean_dec(v_fst_1897_);
v___x_1912_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save___redArg(v_key_1882_, v_e_1874_, v_snd_1903_, v_a_1901_);
return v___x_1912_;
}
}
}
else
{
lean_dec(v_fst_1897_);
lean_dec_ref_known(v_key_1882_, 2);
lean_dec_ref_known(v_e_1874_, 2);
return v___x_1899_;
}
}
else
{
lean_dec_ref_known(v_key_1882_, 2);
lean_dec_ref_known(v_e_1874_, 2);
lean_dec(v_offset_1875_);
return v___x_1894_;
}
}
v___jp_1883_:
{
if (lean_ptr_tag(v___y_1884_) == 0)
{
lean_object* v_a_1885_; lean_object* v_a_1886_; lean_object* v_fst_1887_; lean_object* v_snd_1888_; lean_object* v___x_1889_; 
v_a_1885_ = lean_ctor_get(v___y_1884_, 0);
lean_inc(v_a_1885_);
v_a_1886_ = lean_ctor_get(v___y_1884_, 1);
lean_inc(v_a_1886_);
lean_dec_ref_known(v___y_1884_, 2);
v_fst_1887_ = lean_ctor_get(v_a_1885_, 0);
lean_inc(v_fst_1887_);
v_snd_1888_ = lean_ctor_get(v_a_1885_, 1);
lean_inc(v_snd_1888_);
lean_dec(v_a_1885_);
v___x_1889_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save___redArg(v_key_1882_, v_fst_1887_, v_snd_1888_, v_a_1886_);
return v___x_1889_;
}
else
{
lean_dec_ref_known(v_key_1882_, 2);
return v___y_1884_;
}
}
}
else
{
lean_object* v___x_1913_; 
v___x_1913_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitChild(v_subst_1873_, v_e_1874_, v_offset_1875_, v_a_1876_, v_a_1877_, v_a_1878_, v_a_1879_);
return v___x_1913_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitApp___redArg___closed__2(void){
_start:
{
lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; 
v___x_1916_ = ((lean_object*)(l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitApp___redArg___closed__1));
v___x_1917_ = lean_unsigned_to_nat(25u);
v___x_1918_ = lean_unsigned_to_nat(148u);
v___x_1919_ = ((lean_object*)(l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitApp___redArg___closed__0));
v___x_1920_ = ((lean_object*)(l_Lean_Meta_Sym_instantiateRevRangeS___closed__0));
v___x_1921_ = l_mkPanicMessageWithDecl(v___x_1920_, v___x_1919_, v___x_1918_, v___x_1917_, v___x_1916_);
return v___x_1921_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitAppBeta___closed__1(void){
_start:
{
lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; 
v___x_1923_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1___closed__2));
v___x_1924_ = lean_unsigned_to_nat(11u);
v___x_1925_ = lean_unsigned_to_nat(166u);
v___x_1926_ = ((lean_object*)(l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitAppBeta___closed__0));
v___x_1927_ = ((lean_object*)(l_Lean_Meta_Sym_instantiateRevRangeS___closed__3));
v___x_1928_ = l_mkPanicMessageWithDecl(v___x_1927_, v___x_1926_, v___x_1925_, v___x_1924_, v___x_1923_);
return v___x_1928_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitAppBeta(lean_object* v_subst_1929_, lean_object* v_e_1930_, lean_object* v_f_1931_, lean_object* v_argsRev_1932_, lean_object* v_offset_1933_, uint8_t v_modified_1934_, lean_object* v_a_1935_, uint8_t v_a_1936_, lean_object* v_a_1937_, lean_object* v_a_1938_){
_start:
{
switch(lean_ptr_tag(v_f_1931_))
{
case 5:
{
lean_object* v_fn_1939_; lean_object* v_arg_1940_; lean_object* v___x_1941_; 
v_fn_1939_ = lean_ctor_get(v_f_1931_, 0);
lean_inc_ref(v_fn_1939_);
v_arg_1940_ = lean_ctor_get(v_f_1931_, 1);
lean_inc_ref_n(v_arg_1940_, 2);
lean_dec_ref_known(v_f_1931_, 2);
lean_inc(v_offset_1933_);
v___x_1941_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitChild(v_subst_1929_, v_arg_1940_, v_offset_1933_, v_a_1935_, v_a_1936_, v_a_1937_, v_a_1938_);
if (lean_ptr_tag(v___x_1941_) == 0)
{
lean_object* v_a_1942_; lean_object* v_a_1943_; lean_object* v_fst_1944_; lean_object* v_snd_1945_; lean_object* v___x_1946_; 
v_a_1942_ = lean_ctor_get(v___x_1941_, 0);
lean_inc(v_a_1942_);
v_a_1943_ = lean_ctor_get(v___x_1941_, 1);
lean_inc(v_a_1943_);
lean_dec_ref_known(v___x_1941_, 2);
v_fst_1944_ = lean_ctor_get(v_a_1942_, 0);
lean_inc_n(v_fst_1944_, 2);
v_snd_1945_ = lean_ctor_get(v_a_1942_, 1);
lean_inc(v_snd_1945_);
lean_dec(v_a_1942_);
v___x_1946_ = lean_array_push(v_argsRev_1932_, v_fst_1944_);
if (v_modified_1934_ == 0)
{
size_t v___x_1947_; size_t v___x_1948_; uint8_t v___x_1949_; 
v___x_1947_ = lean_ptr_addr(v_arg_1940_);
lean_dec_ref(v_arg_1940_);
v___x_1948_ = lean_ptr_addr(v_fst_1944_);
lean_dec(v_fst_1944_);
v___x_1949_ = lean_usize_dec_eq(v___x_1947_, v___x_1948_);
if (v___x_1949_ == 0)
{
uint8_t v___x_1950_; 
v___x_1950_ = 1;
v_f_1931_ = v_fn_1939_;
v_argsRev_1932_ = v___x_1946_;
v_modified_1934_ = v___x_1950_;
v_a_1935_ = v_snd_1945_;
v_a_1938_ = v_a_1943_;
goto _start;
}
else
{
v_f_1931_ = v_fn_1939_;
v_argsRev_1932_ = v___x_1946_;
v_a_1935_ = v_snd_1945_;
v_a_1938_ = v_a_1943_;
goto _start;
}
}
else
{
lean_dec(v_fst_1944_);
lean_dec_ref(v_arg_1940_);
v_f_1931_ = v_fn_1939_;
v_argsRev_1932_ = v___x_1946_;
v_a_1935_ = v_snd_1945_;
v_a_1938_ = v_a_1943_;
goto _start;
}
}
else
{
lean_dec_ref(v_arg_1940_);
lean_dec_ref(v_fn_1939_);
lean_dec(v_offset_1933_);
lean_dec_ref(v_argsRev_1932_);
lean_dec_ref(v_e_1930_);
return v___x_1941_;
}
}
case 0:
{
lean_object* v_deBruijnIndex_1954_; lean_object* v___x_1955_; 
v_deBruijnIndex_1954_ = lean_ctor_get(v_f_1931_, 0);
lean_inc_ref(v_f_1931_);
v___x_1955_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitBVar(v_subst_1929_, v_f_1931_, v_deBruijnIndex_1954_, v_offset_1933_, v_a_1935_, v_a_1936_, v_a_1937_, v_a_1938_);
lean_dec(v_offset_1933_);
if (lean_ptr_tag(v___x_1955_) == 0)
{
lean_object* v_a_1956_; lean_object* v_a_1957_; lean_object* v___x_1959_; uint8_t v_isShared_1960_; uint8_t v_isSharedCheck_1997_; 
v_a_1956_ = lean_ctor_get(v___x_1955_, 0);
v_a_1957_ = lean_ctor_get(v___x_1955_, 1);
v_isSharedCheck_1997_ = !lean_is_exclusive(v___x_1955_);
if (v_isSharedCheck_1997_ == 0)
{
v___x_1959_ = v___x_1955_;
v_isShared_1960_ = v_isSharedCheck_1997_;
goto v_resetjp_1958_;
}
else
{
lean_inc(v_a_1957_);
lean_inc(v_a_1956_);
lean_dec(v___x_1955_);
v___x_1959_ = lean_box(0);
v_isShared_1960_ = v_isSharedCheck_1997_;
goto v_resetjp_1958_;
}
v_resetjp_1958_:
{
lean_object* v_fst_1961_; lean_object* v_snd_1962_; lean_object* v___x_1964_; uint8_t v_isShared_1965_; uint8_t v_isSharedCheck_1996_; 
v_fst_1961_ = lean_ctor_get(v_a_1956_, 0);
v_snd_1962_ = lean_ctor_get(v_a_1956_, 1);
v_isSharedCheck_1996_ = !lean_is_exclusive(v_a_1956_);
if (v_isSharedCheck_1996_ == 0)
{
v___x_1964_ = v_a_1956_;
v_isShared_1965_ = v_isSharedCheck_1996_;
goto v_resetjp_1963_;
}
else
{
lean_inc(v_snd_1962_);
lean_inc(v_fst_1961_);
lean_dec(v_a_1956_);
v___x_1964_ = lean_box(0);
v_isShared_1965_ = v_isSharedCheck_1996_;
goto v_resetjp_1963_;
}
v_resetjp_1963_:
{
if (v_modified_1934_ == 0)
{
size_t v___x_1989_; size_t v___x_1990_; uint8_t v___x_1991_; 
v___x_1989_ = lean_ptr_addr(v_f_1931_);
lean_dec_ref_known(v_f_1931_, 1);
v___x_1990_ = lean_ptr_addr(v_fst_1961_);
v___x_1991_ = lean_usize_dec_eq(v___x_1989_, v___x_1990_);
if (v___x_1991_ == 0)
{
lean_del_object(v___x_1959_);
lean_dec_ref(v_e_1930_);
goto v___jp_1966_;
}
else
{
lean_object* v___x_1992_; lean_object* v___x_1994_; 
lean_del_object(v___x_1964_);
lean_dec(v_fst_1961_);
lean_dec_ref(v_argsRev_1932_);
v___x_1992_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1992_, 0, v_e_1930_);
lean_ctor_set(v___x_1992_, 1, v_snd_1962_);
if (v_isShared_1960_ == 0)
{
lean_ctor_set(v___x_1959_, 0, v___x_1992_);
v___x_1994_ = v___x_1959_;
goto v_reusejp_1993_;
}
else
{
lean_object* v_reuseFailAlloc_1995_; 
v_reuseFailAlloc_1995_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1995_, 0, v___x_1992_);
lean_ctor_set(v_reuseFailAlloc_1995_, 1, v_a_1957_);
v___x_1994_ = v_reuseFailAlloc_1995_;
goto v_reusejp_1993_;
}
v_reusejp_1993_:
{
return v___x_1994_;
}
}
}
else
{
lean_del_object(v___x_1959_);
lean_dec_ref_known(v_f_1931_, 1);
lean_dec_ref(v_e_1930_);
goto v___jp_1966_;
}
v___jp_1966_:
{
lean_object* v___x_1967_; 
v___x_1967_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_betaRevS_x27(v_fst_1961_, v_argsRev_1932_, v_a_1936_, v_a_1937_, v_a_1957_);
lean_dec_ref(v_argsRev_1932_);
if (lean_ptr_tag(v___x_1967_) == 0)
{
lean_object* v_a_1968_; lean_object* v_a_1969_; lean_object* v___x_1971_; uint8_t v_isShared_1972_; uint8_t v_isSharedCheck_1979_; 
v_a_1968_ = lean_ctor_get(v___x_1967_, 0);
v_a_1969_ = lean_ctor_get(v___x_1967_, 1);
v_isSharedCheck_1979_ = !lean_is_exclusive(v___x_1967_);
if (v_isSharedCheck_1979_ == 0)
{
v___x_1971_ = v___x_1967_;
v_isShared_1972_ = v_isSharedCheck_1979_;
goto v_resetjp_1970_;
}
else
{
lean_inc(v_a_1969_);
lean_inc(v_a_1968_);
lean_dec(v___x_1967_);
v___x_1971_ = lean_box(0);
v_isShared_1972_ = v_isSharedCheck_1979_;
goto v_resetjp_1970_;
}
v_resetjp_1970_:
{
lean_object* v___x_1974_; 
if (v_isShared_1965_ == 0)
{
lean_ctor_set(v___x_1964_, 0, v_a_1968_);
v___x_1974_ = v___x_1964_;
goto v_reusejp_1973_;
}
else
{
lean_object* v_reuseFailAlloc_1978_; 
v_reuseFailAlloc_1978_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1978_, 0, v_a_1968_);
lean_ctor_set(v_reuseFailAlloc_1978_, 1, v_snd_1962_);
v___x_1974_ = v_reuseFailAlloc_1978_;
goto v_reusejp_1973_;
}
v_reusejp_1973_:
{
lean_object* v___x_1976_; 
if (v_isShared_1972_ == 0)
{
lean_ctor_set(v___x_1971_, 0, v___x_1974_);
v___x_1976_ = v___x_1971_;
goto v_reusejp_1975_;
}
else
{
lean_object* v_reuseFailAlloc_1977_; 
v_reuseFailAlloc_1977_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1977_, 0, v___x_1974_);
lean_ctor_set(v_reuseFailAlloc_1977_, 1, v_a_1969_);
v___x_1976_ = v_reuseFailAlloc_1977_;
goto v_reusejp_1975_;
}
v_reusejp_1975_:
{
return v___x_1976_;
}
}
}
}
else
{
lean_object* v_a_1980_; lean_object* v_a_1981_; lean_object* v___x_1983_; uint8_t v_isShared_1984_; uint8_t v_isSharedCheck_1988_; 
lean_del_object(v___x_1964_);
lean_dec(v_snd_1962_);
v_a_1980_ = lean_ctor_get(v___x_1967_, 0);
v_a_1981_ = lean_ctor_get(v___x_1967_, 1);
v_isSharedCheck_1988_ = !lean_is_exclusive(v___x_1967_);
if (v_isSharedCheck_1988_ == 0)
{
v___x_1983_ = v___x_1967_;
v_isShared_1984_ = v_isSharedCheck_1988_;
goto v_resetjp_1982_;
}
else
{
lean_inc(v_a_1981_);
lean_inc(v_a_1980_);
lean_dec(v___x_1967_);
v___x_1983_ = lean_box(0);
v_isShared_1984_ = v_isSharedCheck_1988_;
goto v_resetjp_1982_;
}
v_resetjp_1982_:
{
lean_object* v___x_1986_; 
if (v_isShared_1984_ == 0)
{
v___x_1986_ = v___x_1983_;
goto v_reusejp_1985_;
}
else
{
lean_object* v_reuseFailAlloc_1987_; 
v_reuseFailAlloc_1987_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1987_, 0, v_a_1980_);
lean_ctor_set(v_reuseFailAlloc_1987_, 1, v_a_1981_);
v___x_1986_ = v_reuseFailAlloc_1987_;
goto v_reusejp_1985_;
}
v_reusejp_1985_:
{
return v___x_1986_;
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_f_1931_, 1);
lean_dec_ref(v_argsRev_1932_);
lean_dec_ref(v_e_1930_);
return v___x_1955_;
}
}
default: 
{
lean_object* v___x_1998_; lean_object* v___x_1999_; 
lean_dec(v_offset_1933_);
lean_dec_ref(v_argsRev_1932_);
lean_dec_ref(v_f_1931_);
lean_dec_ref(v_e_1930_);
v___x_1998_ = lean_obj_once(&l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitAppBeta___closed__1, &l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitAppBeta___closed__1_once, _init_l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitAppBeta___closed__1);
v___x_1999_ = l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8(v___x_1998_, v_a_1935_, v_a_1936_, v_a_1937_, v_a_1938_);
return v___x_1999_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitApp___redArg(lean_object* v_subst_2000_, lean_object* v_e_2001_, lean_object* v_f_2002_, lean_object* v_arg_2003_, lean_object* v_offset_2004_, lean_object* v_a_2005_, uint8_t v_a_2006_, lean_object* v_a_2007_, lean_object* v_a_2008_){
_start:
{
lean_object* v___x_2009_; 
lean_inc(v_offset_2004_);
lean_inc_ref(v_arg_2003_);
v___x_2009_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitChild(v_subst_2000_, v_arg_2003_, v_offset_2004_, v_a_2005_, v_a_2006_, v_a_2007_, v_a_2008_);
if (lean_ptr_tag(v___x_2009_) == 0)
{
lean_object* v_a_2010_; lean_object* v_a_2011_; lean_object* v_fst_2012_; lean_object* v_snd_2013_; lean_object* v___x_2014_; uint8_t v___x_2015_; 
v_a_2010_ = lean_ctor_get(v___x_2009_, 0);
lean_inc(v_a_2010_);
v_a_2011_ = lean_ctor_get(v___x_2009_, 1);
lean_inc(v_a_2011_);
lean_dec_ref_known(v___x_2009_, 2);
v_fst_2012_ = lean_ctor_get(v_a_2010_, 0);
lean_inc(v_fst_2012_);
v_snd_2013_ = lean_ctor_get(v_a_2010_, 1);
lean_inc(v_snd_2013_);
lean_dec(v_a_2010_);
v___x_2014_ = l_Lean_Expr_getAppFn(v_f_2002_);
v___x_2015_ = l_Lean_Expr_isBVar(v___x_2014_);
lean_dec_ref(v___x_2014_);
if (v___x_2015_ == 0)
{
lean_object* v___x_2016_; 
lean_dec_ref(v_arg_2003_);
v___x_2016_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitAppDefault(v_subst_2000_, v_f_2002_, v_offset_2004_, v_snd_2013_, v_a_2006_, v_a_2007_, v_a_2011_);
if (lean_ptr_tag(v___x_2016_) == 0)
{
lean_object* v_a_2017_; 
v_a_2017_ = lean_ctor_get(v___x_2016_, 0);
lean_inc(v_a_2017_);
if (lean_ptr_tag(v_e_2001_) == 5)
{
lean_object* v_a_2018_; lean_object* v___x_2020_; uint8_t v_isShared_2021_; uint8_t v_isSharedCheck_2044_; 
v_a_2018_ = lean_ctor_get(v___x_2016_, 1);
v_isSharedCheck_2044_ = !lean_is_exclusive(v___x_2016_);
if (v_isSharedCheck_2044_ == 0)
{
lean_object* v_unused_2045_; 
v_unused_2045_ = lean_ctor_get(v___x_2016_, 0);
lean_dec(v_unused_2045_);
v___x_2020_ = v___x_2016_;
v_isShared_2021_ = v_isSharedCheck_2044_;
goto v_resetjp_2019_;
}
else
{
lean_inc(v_a_2018_);
lean_dec(v___x_2016_);
v___x_2020_ = lean_box(0);
v_isShared_2021_ = v_isSharedCheck_2044_;
goto v_resetjp_2019_;
}
v_resetjp_2019_:
{
lean_object* v_fst_2022_; lean_object* v_snd_2023_; lean_object* v___x_2025_; uint8_t v_isShared_2026_; uint8_t v_isSharedCheck_2043_; 
v_fst_2022_ = lean_ctor_get(v_a_2017_, 0);
v_snd_2023_ = lean_ctor_get(v_a_2017_, 1);
v_isSharedCheck_2043_ = !lean_is_exclusive(v_a_2017_);
if (v_isSharedCheck_2043_ == 0)
{
v___x_2025_ = v_a_2017_;
v_isShared_2026_ = v_isSharedCheck_2043_;
goto v_resetjp_2024_;
}
else
{
lean_inc(v_snd_2023_);
lean_inc(v_fst_2022_);
lean_dec(v_a_2017_);
v___x_2025_ = lean_box(0);
v_isShared_2026_ = v_isSharedCheck_2043_;
goto v_resetjp_2024_;
}
v_resetjp_2024_:
{
lean_object* v_fn_2027_; lean_object* v_arg_2028_; size_t v___x_2029_; size_t v___x_2030_; uint8_t v___x_2031_; 
v_fn_2027_ = lean_ctor_get(v_e_2001_, 0);
v_arg_2028_ = lean_ctor_get(v_e_2001_, 1);
v___x_2029_ = lean_ptr_addr(v_fn_2027_);
v___x_2030_ = lean_ptr_addr(v_fst_2022_);
v___x_2031_ = lean_usize_dec_eq(v___x_2029_, v___x_2030_);
if (v___x_2031_ == 0)
{
lean_object* v___x_2032_; 
lean_del_object(v___x_2025_);
lean_del_object(v___x_2020_);
lean_dec_ref_known(v_e_2001_, 2);
v___x_2032_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__2(v_fst_2022_, v_fst_2012_, v_snd_2023_, v_a_2006_, v_a_2007_, v_a_2018_);
return v___x_2032_;
}
else
{
size_t v___x_2033_; size_t v___x_2034_; uint8_t v___x_2035_; 
v___x_2033_ = lean_ptr_addr(v_arg_2028_);
v___x_2034_ = lean_ptr_addr(v_fst_2012_);
v___x_2035_ = lean_usize_dec_eq(v___x_2033_, v___x_2034_);
if (v___x_2035_ == 0)
{
lean_object* v___x_2036_; 
lean_del_object(v___x_2025_);
lean_del_object(v___x_2020_);
lean_dec_ref_known(v_e_2001_, 2);
v___x_2036_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__2(v_fst_2022_, v_fst_2012_, v_snd_2023_, v_a_2006_, v_a_2007_, v_a_2018_);
return v___x_2036_;
}
else
{
lean_object* v___x_2038_; 
lean_dec(v_fst_2022_);
lean_dec(v_fst_2012_);
if (v_isShared_2026_ == 0)
{
lean_ctor_set(v___x_2025_, 0, v_e_2001_);
v___x_2038_ = v___x_2025_;
goto v_reusejp_2037_;
}
else
{
lean_object* v_reuseFailAlloc_2042_; 
v_reuseFailAlloc_2042_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2042_, 0, v_e_2001_);
lean_ctor_set(v_reuseFailAlloc_2042_, 1, v_snd_2023_);
v___x_2038_ = v_reuseFailAlloc_2042_;
goto v_reusejp_2037_;
}
v_reusejp_2037_:
{
lean_object* v___x_2040_; 
if (v_isShared_2021_ == 0)
{
lean_ctor_set(v___x_2020_, 0, v___x_2038_);
v___x_2040_ = v___x_2020_;
goto v_reusejp_2039_;
}
else
{
lean_object* v_reuseFailAlloc_2041_; 
v_reuseFailAlloc_2041_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2041_, 0, v___x_2038_);
lean_ctor_set(v_reuseFailAlloc_2041_, 1, v_a_2018_);
v___x_2040_ = v_reuseFailAlloc_2041_;
goto v_reusejp_2039_;
}
v_reusejp_2039_:
{
return v___x_2040_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_2046_; lean_object* v_snd_2047_; lean_object* v___x_2048_; lean_object* v___x_2049_; 
lean_dec(v_fst_2012_);
lean_dec_ref(v_e_2001_);
v_a_2046_ = lean_ctor_get(v___x_2016_, 1);
lean_inc(v_a_2046_);
lean_dec_ref_known(v___x_2016_, 2);
v_snd_2047_ = lean_ctor_get(v_a_2017_, 1);
lean_inc(v_snd_2047_);
lean_dec(v_a_2017_);
v___x_2048_ = lean_obj_once(&l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitApp___redArg___closed__2, &l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitApp___redArg___closed__2_once, _init_l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitApp___redArg___closed__2);
v___x_2049_ = l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8(v___x_2048_, v_snd_2047_, v_a_2006_, v_a_2007_, v_a_2046_);
return v___x_2049_;
}
}
else
{
lean_dec(v_fst_2012_);
lean_dec_ref(v_e_2001_);
return v___x_2016_;
}
}
else
{
lean_object* v___x_2050_; lean_object* v___x_2051_; lean_object* v___x_2052_; size_t v___x_2053_; size_t v___x_2054_; uint8_t v___x_2055_; 
v___x_2050_ = lean_unsigned_to_nat(1u);
v___x_2051_ = lean_mk_empty_array_with_capacity(v___x_2050_);
lean_inc(v_fst_2012_);
v___x_2052_ = lean_array_push(v___x_2051_, v_fst_2012_);
v___x_2053_ = lean_ptr_addr(v_arg_2003_);
lean_dec_ref(v_arg_2003_);
v___x_2054_ = lean_ptr_addr(v_fst_2012_);
lean_dec(v_fst_2012_);
v___x_2055_ = lean_usize_dec_eq(v___x_2053_, v___x_2054_);
if (v___x_2055_ == 0)
{
lean_object* v___x_2056_; 
v___x_2056_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitAppBeta(v_subst_2000_, v_e_2001_, v_f_2002_, v___x_2052_, v_offset_2004_, v___x_2015_, v_snd_2013_, v_a_2006_, v_a_2007_, v_a_2011_);
return v___x_2056_;
}
else
{
uint8_t v___x_2057_; lean_object* v___x_2058_; 
v___x_2057_ = 0;
v___x_2058_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitAppBeta(v_subst_2000_, v_e_2001_, v_f_2002_, v___x_2052_, v_offset_2004_, v___x_2057_, v_snd_2013_, v_a_2006_, v_a_2007_, v_a_2011_);
return v___x_2058_;
}
}
}
else
{
lean_dec(v_offset_2004_);
lean_dec_ref(v_arg_2003_);
lean_dec_ref(v_f_2002_);
lean_dec_ref(v_e_2001_);
return v___x_2009_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visit___closed__1(void){
_start:
{
lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; 
v___x_2060_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1___closed__2));
v___x_2061_ = lean_unsigned_to_nat(59u);
v___x_2062_ = lean_unsigned_to_nat(177u);
v___x_2063_ = ((lean_object*)(l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visit___closed__0));
v___x_2064_ = ((lean_object*)(l_Lean_Meta_Sym_instantiateRevRangeS___closed__3));
v___x_2065_ = l_mkPanicMessageWithDecl(v___x_2064_, v___x_2063_, v___x_2062_, v___x_2061_, v___x_2060_);
return v___x_2065_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visit(lean_object* v_subst_2066_, lean_object* v_e_2067_, lean_object* v_offset_2068_, lean_object* v_a_2069_, uint8_t v_a_2070_, lean_object* v_a_2071_, lean_object* v_a_2072_){
_start:
{
switch(lean_ptr_tag(v_e_2067_))
{
case 0:
{
lean_object* v_deBruijnIndex_2073_; lean_object* v___x_2074_; 
v_deBruijnIndex_2073_ = lean_ctor_get(v_e_2067_, 0);
lean_inc(v_deBruijnIndex_2073_);
v___x_2074_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitBVar(v_subst_2066_, v_e_2067_, v_deBruijnIndex_2073_, v_offset_2068_, v_a_2069_, v_a_2070_, v_a_2071_, v_a_2072_);
lean_dec(v_offset_2068_);
lean_dec(v_deBruijnIndex_2073_);
return v___x_2074_;
}
case 5:
{
lean_object* v_fn_2075_; lean_object* v_arg_2076_; lean_object* v___x_2077_; 
v_fn_2075_ = lean_ctor_get(v_e_2067_, 0);
lean_inc_ref(v_fn_2075_);
v_arg_2076_ = lean_ctor_get(v_e_2067_, 1);
lean_inc_ref(v_arg_2076_);
v___x_2077_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitApp___redArg(v_subst_2066_, v_e_2067_, v_fn_2075_, v_arg_2076_, v_offset_2068_, v_a_2069_, v_a_2070_, v_a_2071_, v_a_2072_);
return v___x_2077_;
}
case 6:
{
lean_object* v_binderName_2078_; lean_object* v_binderType_2079_; lean_object* v_body_2080_; uint8_t v_binderInfo_2081_; lean_object* v___x_2082_; 
v_binderName_2078_ = lean_ctor_get(v_e_2067_, 0);
v_binderType_2079_ = lean_ctor_get(v_e_2067_, 1);
v_body_2080_ = lean_ctor_get(v_e_2067_, 2);
v_binderInfo_2081_ = lean_ctor_get_uint8(v_e_2067_, sizeof(void*)*3 + 8);
lean_inc(v_offset_2068_);
lean_inc_ref(v_binderType_2079_);
v___x_2082_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitChild(v_subst_2066_, v_binderType_2079_, v_offset_2068_, v_a_2069_, v_a_2070_, v_a_2071_, v_a_2072_);
if (lean_ptr_tag(v___x_2082_) == 0)
{
lean_object* v_a_2083_; lean_object* v_a_2084_; lean_object* v_fst_2085_; lean_object* v_snd_2086_; lean_object* v___x_2087_; lean_object* v___x_2088_; lean_object* v___x_2089_; 
v_a_2083_ = lean_ctor_get(v___x_2082_, 0);
lean_inc(v_a_2083_);
v_a_2084_ = lean_ctor_get(v___x_2082_, 1);
lean_inc(v_a_2084_);
lean_dec_ref_known(v___x_2082_, 2);
v_fst_2085_ = lean_ctor_get(v_a_2083_, 0);
lean_inc(v_fst_2085_);
v_snd_2086_ = lean_ctor_get(v_a_2083_, 1);
lean_inc(v_snd_2086_);
lean_dec(v_a_2083_);
v___x_2087_ = lean_unsigned_to_nat(1u);
v___x_2088_ = lean_nat_add(v_offset_2068_, v___x_2087_);
lean_dec(v_offset_2068_);
lean_inc_ref(v_body_2080_);
v___x_2089_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitChild(v_subst_2066_, v_body_2080_, v___x_2088_, v_snd_2086_, v_a_2070_, v_a_2071_, v_a_2084_);
if (lean_ptr_tag(v___x_2089_) == 0)
{
lean_object* v_a_2090_; lean_object* v_a_2091_; lean_object* v___x_2093_; uint8_t v_isShared_2094_; uint8_t v_isSharedCheck_2115_; 
v_a_2090_ = lean_ctor_get(v___x_2089_, 0);
v_a_2091_ = lean_ctor_get(v___x_2089_, 1);
v_isSharedCheck_2115_ = !lean_is_exclusive(v___x_2089_);
if (v_isSharedCheck_2115_ == 0)
{
v___x_2093_ = v___x_2089_;
v_isShared_2094_ = v_isSharedCheck_2115_;
goto v_resetjp_2092_;
}
else
{
lean_inc(v_a_2091_);
lean_inc(v_a_2090_);
lean_dec(v___x_2089_);
v___x_2093_ = lean_box(0);
v_isShared_2094_ = v_isSharedCheck_2115_;
goto v_resetjp_2092_;
}
v_resetjp_2092_:
{
lean_object* v_fst_2095_; lean_object* v_snd_2096_; lean_object* v___x_2098_; uint8_t v_isShared_2099_; uint8_t v_isSharedCheck_2114_; 
v_fst_2095_ = lean_ctor_get(v_a_2090_, 0);
v_snd_2096_ = lean_ctor_get(v_a_2090_, 1);
v_isSharedCheck_2114_ = !lean_is_exclusive(v_a_2090_);
if (v_isSharedCheck_2114_ == 0)
{
v___x_2098_ = v_a_2090_;
v_isShared_2099_ = v_isSharedCheck_2114_;
goto v_resetjp_2097_;
}
else
{
lean_inc(v_snd_2096_);
lean_inc(v_fst_2095_);
lean_dec(v_a_2090_);
v___x_2098_ = lean_box(0);
v_isShared_2099_ = v_isSharedCheck_2114_;
goto v_resetjp_2097_;
}
v_resetjp_2097_:
{
size_t v___x_2100_; size_t v___x_2101_; uint8_t v___x_2102_; 
v___x_2100_ = lean_ptr_addr(v_binderType_2079_);
v___x_2101_ = lean_ptr_addr(v_fst_2085_);
v___x_2102_ = lean_usize_dec_eq(v___x_2100_, v___x_2101_);
if (v___x_2102_ == 0)
{
lean_object* v___x_2103_; 
lean_inc(v_binderName_2078_);
lean_del_object(v___x_2098_);
lean_del_object(v___x_2093_);
lean_dec_ref_known(v_e_2067_, 3);
v___x_2103_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__3(v_binderName_2078_, v_binderInfo_2081_, v_fst_2085_, v_fst_2095_, v_snd_2096_, v_a_2070_, v_a_2071_, v_a_2091_);
return v___x_2103_;
}
else
{
size_t v___x_2104_; size_t v___x_2105_; uint8_t v___x_2106_; 
v___x_2104_ = lean_ptr_addr(v_body_2080_);
v___x_2105_ = lean_ptr_addr(v_fst_2095_);
v___x_2106_ = lean_usize_dec_eq(v___x_2104_, v___x_2105_);
if (v___x_2106_ == 0)
{
lean_object* v___x_2107_; 
lean_inc(v_binderName_2078_);
lean_del_object(v___x_2098_);
lean_del_object(v___x_2093_);
lean_dec_ref_known(v_e_2067_, 3);
v___x_2107_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__3(v_binderName_2078_, v_binderInfo_2081_, v_fst_2085_, v_fst_2095_, v_snd_2096_, v_a_2070_, v_a_2071_, v_a_2091_);
return v___x_2107_;
}
else
{
lean_object* v___x_2109_; 
lean_dec(v_fst_2095_);
lean_dec(v_fst_2085_);
if (v_isShared_2099_ == 0)
{
lean_ctor_set(v___x_2098_, 0, v_e_2067_);
v___x_2109_ = v___x_2098_;
goto v_reusejp_2108_;
}
else
{
lean_object* v_reuseFailAlloc_2113_; 
v_reuseFailAlloc_2113_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2113_, 0, v_e_2067_);
lean_ctor_set(v_reuseFailAlloc_2113_, 1, v_snd_2096_);
v___x_2109_ = v_reuseFailAlloc_2113_;
goto v_reusejp_2108_;
}
v_reusejp_2108_:
{
lean_object* v___x_2111_; 
if (v_isShared_2094_ == 0)
{
lean_ctor_set(v___x_2093_, 0, v___x_2109_);
v___x_2111_ = v___x_2093_;
goto v_reusejp_2110_;
}
else
{
lean_object* v_reuseFailAlloc_2112_; 
v_reuseFailAlloc_2112_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2112_, 0, v___x_2109_);
lean_ctor_set(v_reuseFailAlloc_2112_, 1, v_a_2091_);
v___x_2111_ = v_reuseFailAlloc_2112_;
goto v_reusejp_2110_;
}
v_reusejp_2110_:
{
return v___x_2111_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_2085_);
lean_dec_ref_known(v_e_2067_, 3);
return v___x_2089_;
}
}
else
{
lean_dec_ref_known(v_e_2067_, 3);
lean_dec(v_offset_2068_);
return v___x_2082_;
}
}
case 7:
{
lean_object* v_binderName_2116_; lean_object* v_binderType_2117_; lean_object* v_body_2118_; uint8_t v_binderInfo_2119_; lean_object* v___x_2120_; 
v_binderName_2116_ = lean_ctor_get(v_e_2067_, 0);
v_binderType_2117_ = lean_ctor_get(v_e_2067_, 1);
v_body_2118_ = lean_ctor_get(v_e_2067_, 2);
v_binderInfo_2119_ = lean_ctor_get_uint8(v_e_2067_, sizeof(void*)*3 + 8);
lean_inc(v_offset_2068_);
lean_inc_ref(v_binderType_2117_);
v___x_2120_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitChild(v_subst_2066_, v_binderType_2117_, v_offset_2068_, v_a_2069_, v_a_2070_, v_a_2071_, v_a_2072_);
if (lean_ptr_tag(v___x_2120_) == 0)
{
lean_object* v_a_2121_; lean_object* v_a_2122_; lean_object* v_fst_2123_; lean_object* v_snd_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; 
v_a_2121_ = lean_ctor_get(v___x_2120_, 0);
lean_inc(v_a_2121_);
v_a_2122_ = lean_ctor_get(v___x_2120_, 1);
lean_inc(v_a_2122_);
lean_dec_ref_known(v___x_2120_, 2);
v_fst_2123_ = lean_ctor_get(v_a_2121_, 0);
lean_inc(v_fst_2123_);
v_snd_2124_ = lean_ctor_get(v_a_2121_, 1);
lean_inc(v_snd_2124_);
lean_dec(v_a_2121_);
v___x_2125_ = lean_unsigned_to_nat(1u);
v___x_2126_ = lean_nat_add(v_offset_2068_, v___x_2125_);
lean_dec(v_offset_2068_);
lean_inc_ref(v_body_2118_);
v___x_2127_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitChild(v_subst_2066_, v_body_2118_, v___x_2126_, v_snd_2124_, v_a_2070_, v_a_2071_, v_a_2122_);
if (lean_ptr_tag(v___x_2127_) == 0)
{
lean_object* v_a_2128_; lean_object* v_a_2129_; lean_object* v___x_2131_; uint8_t v_isShared_2132_; uint8_t v_isSharedCheck_2153_; 
v_a_2128_ = lean_ctor_get(v___x_2127_, 0);
v_a_2129_ = lean_ctor_get(v___x_2127_, 1);
v_isSharedCheck_2153_ = !lean_is_exclusive(v___x_2127_);
if (v_isSharedCheck_2153_ == 0)
{
v___x_2131_ = v___x_2127_;
v_isShared_2132_ = v_isSharedCheck_2153_;
goto v_resetjp_2130_;
}
else
{
lean_inc(v_a_2129_);
lean_inc(v_a_2128_);
lean_dec(v___x_2127_);
v___x_2131_ = lean_box(0);
v_isShared_2132_ = v_isSharedCheck_2153_;
goto v_resetjp_2130_;
}
v_resetjp_2130_:
{
lean_object* v_fst_2133_; lean_object* v_snd_2134_; lean_object* v___x_2136_; uint8_t v_isShared_2137_; uint8_t v_isSharedCheck_2152_; 
v_fst_2133_ = lean_ctor_get(v_a_2128_, 0);
v_snd_2134_ = lean_ctor_get(v_a_2128_, 1);
v_isSharedCheck_2152_ = !lean_is_exclusive(v_a_2128_);
if (v_isSharedCheck_2152_ == 0)
{
v___x_2136_ = v_a_2128_;
v_isShared_2137_ = v_isSharedCheck_2152_;
goto v_resetjp_2135_;
}
else
{
lean_inc(v_snd_2134_);
lean_inc(v_fst_2133_);
lean_dec(v_a_2128_);
v___x_2136_ = lean_box(0);
v_isShared_2137_ = v_isSharedCheck_2152_;
goto v_resetjp_2135_;
}
v_resetjp_2135_:
{
size_t v___x_2138_; size_t v___x_2139_; uint8_t v___x_2140_; 
v___x_2138_ = lean_ptr_addr(v_binderType_2117_);
v___x_2139_ = lean_ptr_addr(v_fst_2123_);
v___x_2140_ = lean_usize_dec_eq(v___x_2138_, v___x_2139_);
if (v___x_2140_ == 0)
{
lean_object* v___x_2141_; 
lean_inc(v_binderName_2116_);
lean_del_object(v___x_2136_);
lean_del_object(v___x_2131_);
lean_dec_ref_known(v_e_2067_, 3);
v___x_2141_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__4(v_binderName_2116_, v_binderInfo_2119_, v_fst_2123_, v_fst_2133_, v_snd_2134_, v_a_2070_, v_a_2071_, v_a_2129_);
return v___x_2141_;
}
else
{
size_t v___x_2142_; size_t v___x_2143_; uint8_t v___x_2144_; 
v___x_2142_ = lean_ptr_addr(v_body_2118_);
v___x_2143_ = lean_ptr_addr(v_fst_2133_);
v___x_2144_ = lean_usize_dec_eq(v___x_2142_, v___x_2143_);
if (v___x_2144_ == 0)
{
lean_object* v___x_2145_; 
lean_inc(v_binderName_2116_);
lean_del_object(v___x_2136_);
lean_del_object(v___x_2131_);
lean_dec_ref_known(v_e_2067_, 3);
v___x_2145_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__4(v_binderName_2116_, v_binderInfo_2119_, v_fst_2123_, v_fst_2133_, v_snd_2134_, v_a_2070_, v_a_2071_, v_a_2129_);
return v___x_2145_;
}
else
{
lean_object* v___x_2147_; 
lean_dec(v_fst_2133_);
lean_dec(v_fst_2123_);
if (v_isShared_2137_ == 0)
{
lean_ctor_set(v___x_2136_, 0, v_e_2067_);
v___x_2147_ = v___x_2136_;
goto v_reusejp_2146_;
}
else
{
lean_object* v_reuseFailAlloc_2151_; 
v_reuseFailAlloc_2151_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2151_, 0, v_e_2067_);
lean_ctor_set(v_reuseFailAlloc_2151_, 1, v_snd_2134_);
v___x_2147_ = v_reuseFailAlloc_2151_;
goto v_reusejp_2146_;
}
v_reusejp_2146_:
{
lean_object* v___x_2149_; 
if (v_isShared_2132_ == 0)
{
lean_ctor_set(v___x_2131_, 0, v___x_2147_);
v___x_2149_ = v___x_2131_;
goto v_reusejp_2148_;
}
else
{
lean_object* v_reuseFailAlloc_2150_; 
v_reuseFailAlloc_2150_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2150_, 0, v___x_2147_);
lean_ctor_set(v_reuseFailAlloc_2150_, 1, v_a_2129_);
v___x_2149_ = v_reuseFailAlloc_2150_;
goto v_reusejp_2148_;
}
v_reusejp_2148_:
{
return v___x_2149_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_2123_);
lean_dec_ref_known(v_e_2067_, 3);
return v___x_2127_;
}
}
else
{
lean_dec_ref_known(v_e_2067_, 3);
lean_dec(v_offset_2068_);
return v___x_2120_;
}
}
case 8:
{
lean_object* v_declName_2154_; lean_object* v_type_2155_; lean_object* v_value_2156_; lean_object* v_body_2157_; uint8_t v_nondep_2158_; lean_object* v___x_2159_; 
v_declName_2154_ = lean_ctor_get(v_e_2067_, 0);
v_type_2155_ = lean_ctor_get(v_e_2067_, 1);
v_value_2156_ = lean_ctor_get(v_e_2067_, 2);
v_body_2157_ = lean_ctor_get(v_e_2067_, 3);
v_nondep_2158_ = lean_ctor_get_uint8(v_e_2067_, sizeof(void*)*4 + 8);
lean_inc(v_offset_2068_);
lean_inc_ref(v_type_2155_);
v___x_2159_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitChild(v_subst_2066_, v_type_2155_, v_offset_2068_, v_a_2069_, v_a_2070_, v_a_2071_, v_a_2072_);
if (lean_ptr_tag(v___x_2159_) == 0)
{
lean_object* v_a_2160_; lean_object* v_a_2161_; lean_object* v_fst_2162_; lean_object* v_snd_2163_; lean_object* v___x_2164_; 
v_a_2160_ = lean_ctor_get(v___x_2159_, 0);
lean_inc(v_a_2160_);
v_a_2161_ = lean_ctor_get(v___x_2159_, 1);
lean_inc(v_a_2161_);
lean_dec_ref_known(v___x_2159_, 2);
v_fst_2162_ = lean_ctor_get(v_a_2160_, 0);
lean_inc(v_fst_2162_);
v_snd_2163_ = lean_ctor_get(v_a_2160_, 1);
lean_inc(v_snd_2163_);
lean_dec(v_a_2160_);
lean_inc(v_offset_2068_);
lean_inc_ref(v_value_2156_);
v___x_2164_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitChild(v_subst_2066_, v_value_2156_, v_offset_2068_, v_snd_2163_, v_a_2070_, v_a_2071_, v_a_2161_);
if (lean_ptr_tag(v___x_2164_) == 0)
{
lean_object* v_a_2165_; lean_object* v_a_2166_; lean_object* v_fst_2167_; lean_object* v_snd_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; 
v_a_2165_ = lean_ctor_get(v___x_2164_, 0);
lean_inc(v_a_2165_);
v_a_2166_ = lean_ctor_get(v___x_2164_, 1);
lean_inc(v_a_2166_);
lean_dec_ref_known(v___x_2164_, 2);
v_fst_2167_ = lean_ctor_get(v_a_2165_, 0);
lean_inc(v_fst_2167_);
v_snd_2168_ = lean_ctor_get(v_a_2165_, 1);
lean_inc(v_snd_2168_);
lean_dec(v_a_2165_);
v___x_2169_ = lean_unsigned_to_nat(1u);
v___x_2170_ = lean_nat_add(v_offset_2068_, v___x_2169_);
lean_dec(v_offset_2068_);
lean_inc_ref(v_body_2157_);
v___x_2171_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitChild(v_subst_2066_, v_body_2157_, v___x_2170_, v_snd_2168_, v_a_2070_, v_a_2071_, v_a_2166_);
if (lean_ptr_tag(v___x_2171_) == 0)
{
lean_object* v_a_2172_; lean_object* v_a_2173_; lean_object* v___x_2175_; uint8_t v_isShared_2176_; uint8_t v_isSharedCheck_2201_; 
v_a_2172_ = lean_ctor_get(v___x_2171_, 0);
v_a_2173_ = lean_ctor_get(v___x_2171_, 1);
v_isSharedCheck_2201_ = !lean_is_exclusive(v___x_2171_);
if (v_isSharedCheck_2201_ == 0)
{
v___x_2175_ = v___x_2171_;
v_isShared_2176_ = v_isSharedCheck_2201_;
goto v_resetjp_2174_;
}
else
{
lean_inc(v_a_2173_);
lean_inc(v_a_2172_);
lean_dec(v___x_2171_);
v___x_2175_ = lean_box(0);
v_isShared_2176_ = v_isSharedCheck_2201_;
goto v_resetjp_2174_;
}
v_resetjp_2174_:
{
lean_object* v_fst_2177_; lean_object* v_snd_2178_; lean_object* v___x_2180_; uint8_t v_isShared_2181_; uint8_t v_isSharedCheck_2200_; 
v_fst_2177_ = lean_ctor_get(v_a_2172_, 0);
v_snd_2178_ = lean_ctor_get(v_a_2172_, 1);
v_isSharedCheck_2200_ = !lean_is_exclusive(v_a_2172_);
if (v_isSharedCheck_2200_ == 0)
{
v___x_2180_ = v_a_2172_;
v_isShared_2181_ = v_isSharedCheck_2200_;
goto v_resetjp_2179_;
}
else
{
lean_inc(v_snd_2178_);
lean_inc(v_fst_2177_);
lean_dec(v_a_2172_);
v___x_2180_ = lean_box(0);
v_isShared_2181_ = v_isSharedCheck_2200_;
goto v_resetjp_2179_;
}
v_resetjp_2179_:
{
size_t v___x_2182_; size_t v___x_2183_; uint8_t v___x_2184_; 
v___x_2182_ = lean_ptr_addr(v_type_2155_);
v___x_2183_ = lean_ptr_addr(v_fst_2162_);
v___x_2184_ = lean_usize_dec_eq(v___x_2182_, v___x_2183_);
if (v___x_2184_ == 0)
{
lean_object* v___x_2185_; 
lean_inc(v_declName_2154_);
lean_del_object(v___x_2180_);
lean_del_object(v___x_2175_);
lean_dec_ref_known(v_e_2067_, 4);
v___x_2185_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__5(v_declName_2154_, v_fst_2162_, v_fst_2167_, v_fst_2177_, v_nondep_2158_, v_snd_2178_, v_a_2070_, v_a_2071_, v_a_2173_);
return v___x_2185_;
}
else
{
size_t v___x_2186_; size_t v___x_2187_; uint8_t v___x_2188_; 
v___x_2186_ = lean_ptr_addr(v_value_2156_);
v___x_2187_ = lean_ptr_addr(v_fst_2167_);
v___x_2188_ = lean_usize_dec_eq(v___x_2186_, v___x_2187_);
if (v___x_2188_ == 0)
{
lean_object* v___x_2189_; 
lean_inc(v_declName_2154_);
lean_del_object(v___x_2180_);
lean_del_object(v___x_2175_);
lean_dec_ref_known(v_e_2067_, 4);
v___x_2189_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__5(v_declName_2154_, v_fst_2162_, v_fst_2167_, v_fst_2177_, v_nondep_2158_, v_snd_2178_, v_a_2070_, v_a_2071_, v_a_2173_);
return v___x_2189_;
}
else
{
size_t v___x_2190_; size_t v___x_2191_; uint8_t v___x_2192_; 
v___x_2190_ = lean_ptr_addr(v_body_2157_);
v___x_2191_ = lean_ptr_addr(v_fst_2177_);
v___x_2192_ = lean_usize_dec_eq(v___x_2190_, v___x_2191_);
if (v___x_2192_ == 0)
{
lean_object* v___x_2193_; 
lean_inc(v_declName_2154_);
lean_del_object(v___x_2180_);
lean_del_object(v___x_2175_);
lean_dec_ref_known(v_e_2067_, 4);
v___x_2193_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__5(v_declName_2154_, v_fst_2162_, v_fst_2167_, v_fst_2177_, v_nondep_2158_, v_snd_2178_, v_a_2070_, v_a_2071_, v_a_2173_);
return v___x_2193_;
}
else
{
lean_object* v___x_2195_; 
lean_dec(v_fst_2177_);
lean_dec(v_fst_2167_);
lean_dec(v_fst_2162_);
if (v_isShared_2181_ == 0)
{
lean_ctor_set(v___x_2180_, 0, v_e_2067_);
v___x_2195_ = v___x_2180_;
goto v_reusejp_2194_;
}
else
{
lean_object* v_reuseFailAlloc_2199_; 
v_reuseFailAlloc_2199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2199_, 0, v_e_2067_);
lean_ctor_set(v_reuseFailAlloc_2199_, 1, v_snd_2178_);
v___x_2195_ = v_reuseFailAlloc_2199_;
goto v_reusejp_2194_;
}
v_reusejp_2194_:
{
lean_object* v___x_2197_; 
if (v_isShared_2176_ == 0)
{
lean_ctor_set(v___x_2175_, 0, v___x_2195_);
v___x_2197_ = v___x_2175_;
goto v_reusejp_2196_;
}
else
{
lean_object* v_reuseFailAlloc_2198_; 
v_reuseFailAlloc_2198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2198_, 0, v___x_2195_);
lean_ctor_set(v_reuseFailAlloc_2198_, 1, v_a_2173_);
v___x_2197_ = v_reuseFailAlloc_2198_;
goto v_reusejp_2196_;
}
v_reusejp_2196_:
{
return v___x_2197_;
}
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_2167_);
lean_dec(v_fst_2162_);
lean_dec_ref_known(v_e_2067_, 4);
return v___x_2171_;
}
}
else
{
lean_dec(v_fst_2162_);
lean_dec_ref_known(v_e_2067_, 4);
lean_dec(v_offset_2068_);
return v___x_2164_;
}
}
else
{
lean_dec_ref_known(v_e_2067_, 4);
lean_dec(v_offset_2068_);
return v___x_2159_;
}
}
case 10:
{
lean_object* v_data_2202_; lean_object* v_expr_2203_; lean_object* v___x_2204_; 
v_data_2202_ = lean_ctor_get(v_e_2067_, 0);
v_expr_2203_ = lean_ctor_get(v_e_2067_, 1);
lean_inc_ref(v_expr_2203_);
v___x_2204_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitChild(v_subst_2066_, v_expr_2203_, v_offset_2068_, v_a_2069_, v_a_2070_, v_a_2071_, v_a_2072_);
if (lean_ptr_tag(v___x_2204_) == 0)
{
lean_object* v_a_2205_; lean_object* v_a_2206_; lean_object* v___x_2208_; uint8_t v_isShared_2209_; uint8_t v_isSharedCheck_2226_; 
v_a_2205_ = lean_ctor_get(v___x_2204_, 0);
v_a_2206_ = lean_ctor_get(v___x_2204_, 1);
v_isSharedCheck_2226_ = !lean_is_exclusive(v___x_2204_);
if (v_isSharedCheck_2226_ == 0)
{
v___x_2208_ = v___x_2204_;
v_isShared_2209_ = v_isSharedCheck_2226_;
goto v_resetjp_2207_;
}
else
{
lean_inc(v_a_2206_);
lean_inc(v_a_2205_);
lean_dec(v___x_2204_);
v___x_2208_ = lean_box(0);
v_isShared_2209_ = v_isSharedCheck_2226_;
goto v_resetjp_2207_;
}
v_resetjp_2207_:
{
lean_object* v_fst_2210_; lean_object* v_snd_2211_; lean_object* v___x_2213_; uint8_t v_isShared_2214_; uint8_t v_isSharedCheck_2225_; 
v_fst_2210_ = lean_ctor_get(v_a_2205_, 0);
v_snd_2211_ = lean_ctor_get(v_a_2205_, 1);
v_isSharedCheck_2225_ = !lean_is_exclusive(v_a_2205_);
if (v_isSharedCheck_2225_ == 0)
{
v___x_2213_ = v_a_2205_;
v_isShared_2214_ = v_isSharedCheck_2225_;
goto v_resetjp_2212_;
}
else
{
lean_inc(v_snd_2211_);
lean_inc(v_fst_2210_);
lean_dec(v_a_2205_);
v___x_2213_ = lean_box(0);
v_isShared_2214_ = v_isSharedCheck_2225_;
goto v_resetjp_2212_;
}
v_resetjp_2212_:
{
size_t v___x_2215_; size_t v___x_2216_; uint8_t v___x_2217_; 
v___x_2215_ = lean_ptr_addr(v_expr_2203_);
v___x_2216_ = lean_ptr_addr(v_fst_2210_);
v___x_2217_ = lean_usize_dec_eq(v___x_2215_, v___x_2216_);
if (v___x_2217_ == 0)
{
lean_object* v___x_2218_; 
lean_inc(v_data_2202_);
lean_del_object(v___x_2213_);
lean_del_object(v___x_2208_);
lean_dec_ref_known(v_e_2067_, 2);
v___x_2218_ = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__6(v_data_2202_, v_fst_2210_, v_snd_2211_, v_a_2070_, v_a_2071_, v_a_2206_);
return v___x_2218_;
}
else
{
lean_object* v___x_2220_; 
lean_dec(v_fst_2210_);
if (v_isShared_2214_ == 0)
{
lean_ctor_set(v___x_2213_, 0, v_e_2067_);
v___x_2220_ = v___x_2213_;
goto v_reusejp_2219_;
}
else
{
lean_object* v_reuseFailAlloc_2224_; 
v_reuseFailAlloc_2224_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2224_, 0, v_e_2067_);
lean_ctor_set(v_reuseFailAlloc_2224_, 1, v_snd_2211_);
v___x_2220_ = v_reuseFailAlloc_2224_;
goto v_reusejp_2219_;
}
v_reusejp_2219_:
{
lean_object* v___x_2222_; 
if (v_isShared_2209_ == 0)
{
lean_ctor_set(v___x_2208_, 0, v___x_2220_);
v___x_2222_ = v___x_2208_;
goto v_reusejp_2221_;
}
else
{
lean_object* v_reuseFailAlloc_2223_; 
v_reuseFailAlloc_2223_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2223_, 0, v___x_2220_);
lean_ctor_set(v_reuseFailAlloc_2223_, 1, v_a_2206_);
v___x_2222_ = v_reuseFailAlloc_2223_;
goto v_reusejp_2221_;
}
v_reusejp_2221_:
{
return v___x_2222_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_2067_, 2);
return v___x_2204_;
}
}
case 11:
{
lean_object* v_typeName_2227_; lean_object* v_idx_2228_; lean_object* v_struct_2229_; lean_object* v___x_2230_; 
v_typeName_2227_ = lean_ctor_get(v_e_2067_, 0);
v_idx_2228_ = lean_ctor_get(v_e_2067_, 1);
v_struct_2229_ = lean_ctor_get(v_e_2067_, 2);
lean_inc_ref(v_struct_2229_);
v___x_2230_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitChild(v_subst_2066_, v_struct_2229_, v_offset_2068_, v_a_2069_, v_a_2070_, v_a_2071_, v_a_2072_);
if (lean_ptr_tag(v___x_2230_) == 0)
{
lean_object* v_a_2231_; lean_object* v_a_2232_; lean_object* v___x_2234_; uint8_t v_isShared_2235_; uint8_t v_isSharedCheck_2252_; 
v_a_2231_ = lean_ctor_get(v___x_2230_, 0);
v_a_2232_ = lean_ctor_get(v___x_2230_, 1);
v_isSharedCheck_2252_ = !lean_is_exclusive(v___x_2230_);
if (v_isSharedCheck_2252_ == 0)
{
v___x_2234_ = v___x_2230_;
v_isShared_2235_ = v_isSharedCheck_2252_;
goto v_resetjp_2233_;
}
else
{
lean_inc(v_a_2232_);
lean_inc(v_a_2231_);
lean_dec(v___x_2230_);
v___x_2234_ = lean_box(0);
v_isShared_2235_ = v_isSharedCheck_2252_;
goto v_resetjp_2233_;
}
v_resetjp_2233_:
{
lean_object* v_fst_2236_; lean_object* v_snd_2237_; lean_object* v___x_2239_; uint8_t v_isShared_2240_; uint8_t v_isSharedCheck_2251_; 
v_fst_2236_ = lean_ctor_get(v_a_2231_, 0);
v_snd_2237_ = lean_ctor_get(v_a_2231_, 1);
v_isSharedCheck_2251_ = !lean_is_exclusive(v_a_2231_);
if (v_isSharedCheck_2251_ == 0)
{
v___x_2239_ = v_a_2231_;
v_isShared_2240_ = v_isSharedCheck_2251_;
goto v_resetjp_2238_;
}
else
{
lean_inc(v_snd_2237_);
lean_inc(v_fst_2236_);
lean_dec(v_a_2231_);
v___x_2239_ = lean_box(0);
v_isShared_2240_ = v_isSharedCheck_2251_;
goto v_resetjp_2238_;
}
v_resetjp_2238_:
{
size_t v___x_2241_; size_t v___x_2242_; uint8_t v___x_2243_; 
v___x_2241_ = lean_ptr_addr(v_struct_2229_);
v___x_2242_ = lean_ptr_addr(v_fst_2236_);
v___x_2243_ = lean_usize_dec_eq(v___x_2241_, v___x_2242_);
if (v___x_2243_ == 0)
{
lean_object* v___x_2244_; 
lean_inc(v_idx_2228_);
lean_inc(v_typeName_2227_);
lean_del_object(v___x_2239_);
lean_del_object(v___x_2234_);
lean_dec_ref_known(v_e_2067_, 3);
v___x_2244_ = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__7(v_typeName_2227_, v_idx_2228_, v_fst_2236_, v_snd_2237_, v_a_2070_, v_a_2071_, v_a_2232_);
return v___x_2244_;
}
else
{
lean_object* v___x_2246_; 
lean_dec(v_fst_2236_);
if (v_isShared_2240_ == 0)
{
lean_ctor_set(v___x_2239_, 0, v_e_2067_);
v___x_2246_ = v___x_2239_;
goto v_reusejp_2245_;
}
else
{
lean_object* v_reuseFailAlloc_2250_; 
v_reuseFailAlloc_2250_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2250_, 0, v_e_2067_);
lean_ctor_set(v_reuseFailAlloc_2250_, 1, v_snd_2237_);
v___x_2246_ = v_reuseFailAlloc_2250_;
goto v_reusejp_2245_;
}
v_reusejp_2245_:
{
lean_object* v___x_2248_; 
if (v_isShared_2235_ == 0)
{
lean_ctor_set(v___x_2234_, 0, v___x_2246_);
v___x_2248_ = v___x_2234_;
goto v_reusejp_2247_;
}
else
{
lean_object* v_reuseFailAlloc_2249_; 
v_reuseFailAlloc_2249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2249_, 0, v___x_2246_);
lean_ctor_set(v_reuseFailAlloc_2249_, 1, v_a_2232_);
v___x_2248_ = v_reuseFailAlloc_2249_;
goto v_reusejp_2247_;
}
v_reusejp_2247_:
{
return v___x_2248_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_2067_, 3);
return v___x_2230_;
}
}
default: 
{
lean_object* v___x_2253_; lean_object* v___x_2254_; 
lean_dec(v_offset_2068_);
lean_dec_ref(v_e_2067_);
v___x_2253_ = lean_obj_once(&l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visit___closed__1, &l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visit___closed__1_once, _init_l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visit___closed__1);
v___x_2254_ = l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__8(v___x_2253_, v_a_2069_, v_a_2070_, v_a_2071_, v_a_2072_);
return v___x_2254_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitChild(lean_object* v_subst_2255_, lean_object* v_e_2256_, lean_object* v_offset_2257_, lean_object* v_a_2258_, uint8_t v_a_2259_, lean_object* v_a_2260_, lean_object* v_a_2261_){
_start:
{
lean_object* v___x_2262_; uint8_t v___x_2263_; 
v___x_2262_ = l_Lean_Expr_looseBVarRange(v_e_2256_);
v___x_2263_ = lean_nat_dec_le(v___x_2262_, v_offset_2257_);
lean_dec(v___x_2262_);
if (v___x_2263_ == 0)
{
lean_object* v_key_2264_; lean_object* v___x_2265_; 
lean_inc(v_offset_2257_);
lean_inc_ref(v_e_2256_);
v_key_2264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_key_2264_, 0, v_e_2256_);
lean_ctor_set(v_key_2264_, 1, v_offset_2257_);
v___x_2265_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__1_spec__1_spec__3___redArg(v_a_2258_, v_key_2264_);
if (lean_obj_tag(v___x_2265_) == 1)
{
lean_object* v_val_2266_; lean_object* v___x_2267_; lean_object* v___x_2268_; 
lean_dec_ref_known(v_key_2264_, 2);
lean_dec(v_offset_2257_);
lean_dec_ref(v_e_2256_);
v_val_2266_ = lean_ctor_get(v___x_2265_, 0);
lean_inc(v_val_2266_);
lean_dec_ref_known(v___x_2265_, 1);
v___x_2267_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2267_, 0, v_val_2266_);
lean_ctor_set(v___x_2267_, 1, v_a_2258_);
v___x_2268_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2268_, 0, v___x_2267_);
lean_ctor_set(v___x_2268_, 1, v_a_2261_);
return v___x_2268_;
}
else
{
lean_dec(v___x_2265_);
switch(lean_ptr_tag(v_e_2256_))
{
case 0:
{
lean_object* v_deBruijnIndex_2269_; lean_object* v___x_2270_; 
v_deBruijnIndex_2269_ = lean_ctor_get(v_e_2256_, 0);
lean_inc(v_deBruijnIndex_2269_);
v___x_2270_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitBVar(v_subst_2255_, v_e_2256_, v_deBruijnIndex_2269_, v_offset_2257_, v_a_2258_, v_a_2259_, v_a_2260_, v_a_2261_);
lean_dec(v_offset_2257_);
lean_dec(v_deBruijnIndex_2269_);
if (lean_ptr_tag(v___x_2270_) == 0)
{
lean_object* v_a_2271_; lean_object* v_a_2272_; lean_object* v_fst_2273_; lean_object* v_snd_2274_; lean_object* v___x_2275_; 
v_a_2271_ = lean_ctor_get(v___x_2270_, 0);
lean_inc(v_a_2271_);
v_a_2272_ = lean_ctor_get(v___x_2270_, 1);
lean_inc(v_a_2272_);
lean_dec_ref_known(v___x_2270_, 2);
v_fst_2273_ = lean_ctor_get(v_a_2271_, 0);
lean_inc(v_fst_2273_);
v_snd_2274_ = lean_ctor_get(v_a_2271_, 1);
lean_inc(v_snd_2274_);
lean_dec(v_a_2271_);
v___x_2275_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save___redArg(v_key_2264_, v_fst_2273_, v_snd_2274_, v_a_2272_);
return v___x_2275_;
}
else
{
lean_dec_ref_known(v_key_2264_, 2);
return v___x_2270_;
}
}
case 9:
{
lean_object* v___x_2276_; 
lean_dec(v_offset_2257_);
v___x_2276_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save___redArg(v_key_2264_, v_e_2256_, v_a_2258_, v_a_2261_);
return v___x_2276_;
}
case 2:
{
lean_object* v___x_2277_; 
lean_dec(v_offset_2257_);
v___x_2277_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save___redArg(v_key_2264_, v_e_2256_, v_a_2258_, v_a_2261_);
return v___x_2277_;
}
case 1:
{
lean_object* v___x_2278_; 
lean_dec(v_offset_2257_);
v___x_2278_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save___redArg(v_key_2264_, v_e_2256_, v_a_2258_, v_a_2261_);
return v___x_2278_;
}
case 4:
{
lean_object* v___x_2279_; 
lean_dec(v_offset_2257_);
v___x_2279_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save___redArg(v_key_2264_, v_e_2256_, v_a_2258_, v_a_2261_);
return v___x_2279_;
}
case 3:
{
lean_object* v___x_2280_; 
lean_dec(v_offset_2257_);
v___x_2280_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save___redArg(v_key_2264_, v_e_2256_, v_a_2258_, v_a_2261_);
return v___x_2280_;
}
default: 
{
lean_object* v___x_2281_; 
v___x_2281_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visit(v_subst_2255_, v_e_2256_, v_offset_2257_, v_a_2258_, v_a_2259_, v_a_2260_, v_a_2261_);
if (lean_ptr_tag(v___x_2281_) == 0)
{
lean_object* v_a_2282_; lean_object* v_a_2283_; lean_object* v_fst_2284_; lean_object* v_snd_2285_; lean_object* v___x_2286_; 
v_a_2282_ = lean_ctor_get(v___x_2281_, 0);
lean_inc(v_a_2282_);
v_a_2283_ = lean_ctor_get(v___x_2281_, 1);
lean_inc(v_a_2283_);
lean_dec_ref_known(v___x_2281_, 2);
v_fst_2284_ = lean_ctor_get(v_a_2282_, 0);
lean_inc(v_fst_2284_);
v_snd_2285_ = lean_ctor_get(v_a_2282_, 1);
lean_inc(v_snd_2285_);
lean_dec(v_a_2282_);
v___x_2286_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_save___redArg(v_key_2264_, v_fst_2284_, v_snd_2285_, v_a_2283_);
return v___x_2286_;
}
else
{
lean_dec_ref_known(v_key_2264_, 2);
return v___x_2281_;
}
}
}
}
}
else
{
lean_object* v___x_2287_; lean_object* v___x_2288_; 
lean_dec(v_offset_2257_);
v___x_2287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2287_, 0, v_e_2256_);
lean_ctor_set(v___x_2287_, 1, v_a_2258_);
v___x_2288_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2288_, 0, v___x_2287_);
lean_ctor_set(v___x_2288_, 1, v_a_2261_);
return v___x_2288_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitChild___boxed(lean_object* v_subst_2289_, lean_object* v_e_2290_, lean_object* v_offset_2291_, lean_object* v_a_2292_, lean_object* v_a_2293_, lean_object* v_a_2294_, lean_object* v_a_2295_){
_start:
{
uint8_t v_a_boxed_2296_; lean_object* v_res_2297_; 
v_a_boxed_2296_ = lean_unbox(v_a_2293_);
v_res_2297_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitChild(v_subst_2289_, v_e_2290_, v_offset_2291_, v_a_2292_, v_a_boxed_2296_, v_a_2294_, v_a_2295_);
lean_dec_ref(v_a_2294_);
lean_dec_ref(v_subst_2289_);
return v_res_2297_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitAppDefault___boxed(lean_object* v_subst_2298_, lean_object* v_e_2299_, lean_object* v_offset_2300_, lean_object* v_a_2301_, lean_object* v_a_2302_, lean_object* v_a_2303_, lean_object* v_a_2304_){
_start:
{
uint8_t v_a_boxed_2305_; lean_object* v_res_2306_; 
v_a_boxed_2305_ = lean_unbox(v_a_2302_);
v_res_2306_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitAppDefault(v_subst_2298_, v_e_2299_, v_offset_2300_, v_a_2301_, v_a_boxed_2305_, v_a_2303_, v_a_2304_);
lean_dec_ref(v_a_2303_);
lean_dec_ref(v_subst_2298_);
return v_res_2306_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitApp___redArg___boxed(lean_object* v_subst_2307_, lean_object* v_e_2308_, lean_object* v_f_2309_, lean_object* v_arg_2310_, lean_object* v_offset_2311_, lean_object* v_a_2312_, lean_object* v_a_2313_, lean_object* v_a_2314_, lean_object* v_a_2315_){
_start:
{
uint8_t v_a_boxed_2316_; lean_object* v_res_2317_; 
v_a_boxed_2316_ = lean_unbox(v_a_2313_);
v_res_2317_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitApp___redArg(v_subst_2307_, v_e_2308_, v_f_2309_, v_arg_2310_, v_offset_2311_, v_a_2312_, v_a_boxed_2316_, v_a_2314_, v_a_2315_);
lean_dec_ref(v_a_2314_);
lean_dec_ref(v_subst_2307_);
return v_res_2317_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitAppBeta___boxed(lean_object* v_subst_2318_, lean_object* v_e_2319_, lean_object* v_f_2320_, lean_object* v_argsRev_2321_, lean_object* v_offset_2322_, lean_object* v_modified_2323_, lean_object* v_a_2324_, lean_object* v_a_2325_, lean_object* v_a_2326_, lean_object* v_a_2327_){
_start:
{
uint8_t v_modified_boxed_2328_; uint8_t v_a_boxed_2329_; lean_object* v_res_2330_; 
v_modified_boxed_2328_ = lean_unbox(v_modified_2323_);
v_a_boxed_2329_ = lean_unbox(v_a_2325_);
v_res_2330_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitAppBeta(v_subst_2318_, v_e_2319_, v_f_2320_, v_argsRev_2321_, v_offset_2322_, v_modified_boxed_2328_, v_a_2324_, v_a_boxed_2329_, v_a_2326_, v_a_2327_);
lean_dec_ref(v_a_2326_);
lean_dec_ref(v_subst_2318_);
return v_res_2330_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visit___boxed(lean_object* v_subst_2331_, lean_object* v_e_2332_, lean_object* v_offset_2333_, lean_object* v_a_2334_, lean_object* v_a_2335_, lean_object* v_a_2336_, lean_object* v_a_2337_){
_start:
{
uint8_t v_a_boxed_2338_; lean_object* v_res_2339_; 
v_a_boxed_2338_ = lean_unbox(v_a_2335_);
v_res_2339_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visit(v_subst_2331_, v_e_2332_, v_offset_2333_, v_a_2334_, v_a_boxed_2338_, v_a_2336_, v_a_2337_);
lean_dec_ref(v_a_2336_);
lean_dec_ref(v_subst_2331_);
return v_res_2339_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitApp(lean_object* v_subst_2340_, lean_object* v_e_2341_, lean_object* v_f_2342_, lean_object* v_arg_2343_, lean_object* v_offset_2344_, lean_object* v_x_2345_, lean_object* v_a_2346_, uint8_t v_a_2347_, lean_object* v_a_2348_, lean_object* v_a_2349_){
_start:
{
lean_object* v___x_2350_; 
v___x_2350_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitApp___redArg(v_subst_2340_, v_e_2341_, v_f_2342_, v_arg_2343_, v_offset_2344_, v_a_2346_, v_a_2347_, v_a_2348_, v_a_2349_);
return v___x_2350_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitApp___boxed(lean_object* v_subst_2351_, lean_object* v_e_2352_, lean_object* v_f_2353_, lean_object* v_arg_2354_, lean_object* v_offset_2355_, lean_object* v_x_2356_, lean_object* v_a_2357_, lean_object* v_a_2358_, lean_object* v_a_2359_, lean_object* v_a_2360_){
_start:
{
uint8_t v_a_boxed_2361_; lean_object* v_res_2362_; 
v_a_boxed_2361_ = lean_unbox(v_a_2358_);
v_res_2362_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visitApp(v_subst_2351_, v_e_2352_, v_f_2353_, v_arg_2354_, v_offset_2355_, v_x_2356_, v_a_2357_, v_a_boxed_2361_, v_a_2359_, v_a_2360_);
lean_dec_ref(v_a_2359_);
lean_dec_ref(v_subst_2351_);
return v_res_2362_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27(lean_object* v_e_2363_, lean_object* v_subst_2364_, uint8_t v_a_2365_, lean_object* v_a_2366_, lean_object* v_a_2367_){
_start:
{
lean_object* v___x_2368_; lean_object* v___x_2369_; uint8_t v___x_2370_; 
v___x_2368_ = lean_array_get_size(v_subst_2364_);
v___x_2369_ = lean_unsigned_to_nat(0u);
v___x_2370_ = lean_nat_dec_eq(v___x_2368_, v___x_2369_);
if (v___x_2370_ == 0)
{
uint8_t v___x_2371_; 
v___x_2371_ = l_Lean_Expr_hasLooseBVars(v_e_2363_);
if (v___x_2371_ == 0)
{
lean_object* v___x_2372_; 
v___x_2372_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2372_, 0, v_e_2363_);
lean_ctor_set(v___x_2372_, 1, v_a_2367_);
return v___x_2372_;
}
else
{
lean_object* v___x_2373_; lean_object* v___x_2374_; 
v___x_2373_ = lean_obj_once(&l_Lean_Meta_Sym_instantiateRevRangeS___lam__0___closed__1, &l_Lean_Meta_Sym_instantiateRevRangeS___lam__0___closed__1_once, _init_l_Lean_Meta_Sym_instantiateRevRangeS___lam__0___closed__1);
v___x_2374_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27_visit(v_subst_2364_, v_e_2363_, v___x_2369_, v___x_2373_, v_a_2365_, v_a_2366_, v_a_2367_);
if (lean_ptr_tag(v___x_2374_) == 0)
{
lean_object* v_a_2375_; lean_object* v_a_2376_; lean_object* v___x_2378_; uint8_t v_isShared_2379_; uint8_t v_isSharedCheck_2384_; 
v_a_2375_ = lean_ctor_get(v___x_2374_, 0);
v_a_2376_ = lean_ctor_get(v___x_2374_, 1);
v_isSharedCheck_2384_ = !lean_is_exclusive(v___x_2374_);
if (v_isSharedCheck_2384_ == 0)
{
v___x_2378_ = v___x_2374_;
v_isShared_2379_ = v_isSharedCheck_2384_;
goto v_resetjp_2377_;
}
else
{
lean_inc(v_a_2376_);
lean_inc(v_a_2375_);
lean_dec(v___x_2374_);
v___x_2378_ = lean_box(0);
v_isShared_2379_ = v_isSharedCheck_2384_;
goto v_resetjp_2377_;
}
v_resetjp_2377_:
{
lean_object* v_fst_2380_; lean_object* v___x_2382_; 
v_fst_2380_ = lean_ctor_get(v_a_2375_, 0);
lean_inc(v_fst_2380_);
lean_dec(v_a_2375_);
if (v_isShared_2379_ == 0)
{
lean_ctor_set(v___x_2378_, 0, v_fst_2380_);
v___x_2382_ = v___x_2378_;
goto v_reusejp_2381_;
}
else
{
lean_object* v_reuseFailAlloc_2383_; 
v_reuseFailAlloc_2383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2383_, 0, v_fst_2380_);
lean_ctor_set(v_reuseFailAlloc_2383_, 1, v_a_2376_);
v___x_2382_ = v_reuseFailAlloc_2383_;
goto v_reusejp_2381_;
}
v_reusejp_2381_:
{
return v___x_2382_;
}
}
}
else
{
lean_object* v_a_2385_; lean_object* v_a_2386_; lean_object* v___x_2388_; uint8_t v_isShared_2389_; uint8_t v_isSharedCheck_2393_; 
v_a_2385_ = lean_ctor_get(v___x_2374_, 0);
v_a_2386_ = lean_ctor_get(v___x_2374_, 1);
v_isSharedCheck_2393_ = !lean_is_exclusive(v___x_2374_);
if (v_isSharedCheck_2393_ == 0)
{
v___x_2388_ = v___x_2374_;
v_isShared_2389_ = v_isSharedCheck_2393_;
goto v_resetjp_2387_;
}
else
{
lean_inc(v_a_2386_);
lean_inc(v_a_2385_);
lean_dec(v___x_2374_);
v___x_2388_ = lean_box(0);
v_isShared_2389_ = v_isSharedCheck_2393_;
goto v_resetjp_2387_;
}
v_resetjp_2387_:
{
lean_object* v___x_2391_; 
if (v_isShared_2389_ == 0)
{
v___x_2391_ = v___x_2388_;
goto v_reusejp_2390_;
}
else
{
lean_object* v_reuseFailAlloc_2392_; 
v_reuseFailAlloc_2392_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2392_, 0, v_a_2385_);
lean_ctor_set(v_reuseFailAlloc_2392_, 1, v_a_2386_);
v___x_2391_ = v_reuseFailAlloc_2392_;
goto v_reusejp_2390_;
}
v_reusejp_2390_:
{
return v___x_2391_;
}
}
}
}
}
else
{
lean_object* v___x_2394_; 
v___x_2394_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2394_, 0, v_e_2363_);
lean_ctor_set(v___x_2394_, 1, v_a_2367_);
return v___x_2394_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27___boxed(lean_object* v_e_2395_, lean_object* v_subst_2396_, lean_object* v_a_2397_, lean_object* v_a_2398_, lean_object* v_a_2399_){
_start:
{
uint8_t v_a_boxed_2400_; lean_object* v_res_2401_; 
v_a_boxed_2400_ = lean_unbox(v_a_2397_);
v_res_2401_ = l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27(v_e_2395_, v_subst_2396_, v_a_boxed_2400_, v_a_2398_, v_a_2399_);
lean_dec_ref(v_a_2398_);
lean_dec_ref(v_subst_2396_);
return v_res_2401_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_instantiateRevBetaS(lean_object* v_e_2402_, lean_object* v_subst_2403_, lean_object* v_a_2404_, lean_object* v_a_2405_, lean_object* v_a_2406_, lean_object* v_a_2407_, lean_object* v_a_2408_, lean_object* v_a_2409_){
_start:
{
uint8_t v___x_2411_; 
v___x_2411_ = l_Lean_Expr_hasLooseBVars(v_e_2402_);
if (v___x_2411_ == 0)
{
uint8_t v_tag_2412_; 
lean_dec_ref(v_subst_2403_);
v_tag_2412_ = 0;
struct lean_results_1 _res = {v_e_2402_, v_tag_2412_};
return _res;
}
else
{
lean_object* v___x_2413_; lean_object* v___x_2414_; uint8_t v___x_2415_; 
v___x_2413_ = lean_array_get_size(v_subst_2403_);
v___x_2414_ = lean_unsigned_to_nat(0u);
v___x_2415_ = lean_nat_dec_eq(v___x_2413_, v___x_2414_);
if (v___x_2415_ == 0)
{
lean_object* v___x_2416_; uint8_t v_debug_2417_; lean_object* v___x_2418_; lean_object* v_env_2419_; lean_object* v___x_2420_; lean_object* v___x_2421_; lean_object* v___x_2422_; lean_object* v___y_2423_; uint8_t v___y_2424_; 
v___x_2416_ = lean_st_ref_get(v_a_2405_);
v_debug_2417_ = lean_ctor_get_uint8(v___x_2416_, sizeof(void*)*13);
lean_dec(v___x_2416_);
v___x_2418_ = lean_st_ref_get(v_a_2409_);
v_env_2419_ = lean_ctor_get(v___x_2418_, 0);
lean_inc_ref(v_env_2419_);
lean_dec(v___x_2418_);
v___x_2420_ = lean_box(v_debug_2417_);
v___x_2421_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_instantiateRevBetaS_x27___boxed), 5, 3);
lean_closure_set(v___x_2421_, 0, v_e_2402_);
lean_closure_set(v___x_2421_, 1, v_subst_2403_);
lean_closure_set(v___x_2421_, 2, v___x_2420_);
v___x_2422_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2422_, 0, v_env_2419_);
lean_ctor_set_uint8(v___x_2422_, sizeof(void*)*1, v___x_2415_);
lean_ctor_set_uint8(v___x_2422_, sizeof(void*)*1 + 1, v___x_2415_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_runShareCommonM___redArg(v___x_2421_, v___x_2422_, v_a_2405_);
v___y_2423_ = _res.v0;
v___y_2424_ = _res.v1;
}
if (v___y_2424_ == 0)
{
if (lean_obj_tag(v___y_2423_) == 0)
{
lean_object* v___x_2425_; 
lean_dec_ref_known(v___y_2423_, 1);
v___x_2425_ = lean_obj_once(&l_Lean_Meta_Sym_instantiateRevRangeS___closed__2, &l_Lean_Meta_Sym_instantiateRevRangeS___closed__2_once, _init_l_Lean_Meta_Sym_instantiateRevRangeS___closed__2);
return l_panic___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__2(v___x_2425_, v_a_2404_, v_a_2405_, v_a_2406_, v_a_2407_, v_a_2408_, v_a_2409_);
}
else
{
lean_object* v_a_2428_; uint8_t v_tag_2429_; 
v_a_2428_ = lean_ctor_get(v___y_2423_, 0);
lean_inc(v_a_2428_);
lean_dec_ref_known(v___y_2423_, 1);
v_tag_2429_ = 0;
struct lean_results_1 _res = {v_a_2428_, v_tag_2429_};
return _res;
}
}
else
{
uint8_t v_tag_2430_; 
v_tag_2430_ = 1;
struct lean_results_1 _res = {v___y_2423_, v_tag_2430_};
return _res;
}
}
else
{
uint8_t v_tag_2431_; 
lean_dec_ref(v_subst_2403_);
v_tag_2431_ = 0;
struct lean_results_1 _res = {v_e_2402_, v_tag_2431_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instantiateRevBetaS___boxed(lean_object* v_e_2432_, lean_object* v_subst_2433_, lean_object* v_a_2434_, lean_object* v_a_2435_, lean_object* v_a_2436_, lean_object* v_a_2437_, lean_object* v_a_2438_, lean_object* v_a_2439_, lean_object* v_a_2440_){
_start:
{
lean_object* v_res_2441_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateRevBetaS(v_e_2432_, v_subst_2433_, v_a_2434_, v_a_2435_, v_a_2436_, v_a_2437_, v_a_2438_, v_a_2439_);
v_res_2441_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2441_, 0, _res.v0);
}
lean_dec(v_a_2439_);
lean_dec_ref(v_a_2438_);
lean_dec(v_a_2437_);
lean_dec_ref(v_a_2436_);
lean_dec(v_a_2435_);
lean_dec_ref(v_a_2434_);
return v_res_2441_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_betaRevS(lean_object* v_f_2442_, lean_object* v_revArgs_2443_, lean_object* v_a_2444_, lean_object* v_a_2445_, lean_object* v_a_2446_, lean_object* v_a_2447_, lean_object* v_a_2448_, lean_object* v_a_2449_){
_start:
{
lean_object* v___x_2451_; uint8_t v_debug_2452_; lean_object* v___x_2453_; lean_object* v_env_2454_; lean_object* v___x_2455_; lean_object* v___x_2456_; uint8_t v___x_2457_; lean_object* v___x_2458_; lean_object* v___y_2459_; uint8_t v___y_2460_; 
v___x_2451_ = lean_st_ref_get(v_a_2445_);
v_debug_2452_ = lean_ctor_get_uint8(v___x_2451_, sizeof(void*)*13);
lean_dec(v___x_2451_);
v___x_2453_ = lean_st_ref_get(v_a_2449_);
v_env_2454_ = lean_ctor_get(v___x_2453_, 0);
lean_inc_ref(v_env_2454_);
lean_dec(v___x_2453_);
v___x_2455_ = lean_box(v_debug_2452_);
v___x_2456_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_InstantiateS_0__Lean_Meta_Sym_betaRevS_x27___boxed), 5, 3);
lean_closure_set(v___x_2456_, 0, v_f_2442_);
lean_closure_set(v___x_2456_, 1, v_revArgs_2443_);
lean_closure_set(v___x_2456_, 2, v___x_2455_);
v___x_2457_ = 0;
v___x_2458_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2458_, 0, v_env_2454_);
lean_ctor_set_uint8(v___x_2458_, sizeof(void*)*1, v___x_2457_);
lean_ctor_set_uint8(v___x_2458_, sizeof(void*)*1 + 1, v___x_2457_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_runShareCommonM___redArg(v___x_2456_, v___x_2458_, v_a_2445_);
v___y_2459_ = _res.v0;
v___y_2460_ = _res.v1;
}
if (v___y_2460_ == 0)
{
if (lean_obj_tag(v___y_2459_) == 0)
{
lean_object* v___x_2461_; 
lean_dec_ref_known(v___y_2459_, 1);
v___x_2461_ = lean_obj_once(&l_Lean_Meta_Sym_instantiateRevRangeS___closed__2, &l_Lean_Meta_Sym_instantiateRevRangeS___closed__2_once, _init_l_Lean_Meta_Sym_instantiateRevRangeS___closed__2);
return l_panic___at___00Lean_Meta_Sym_instantiateRevRangeS_spec__2(v___x_2461_, v_a_2444_, v_a_2445_, v_a_2446_, v_a_2447_, v_a_2448_, v_a_2449_);
}
else
{
lean_object* v_a_2464_; uint8_t v_tag_2465_; 
v_a_2464_ = lean_ctor_get(v___y_2459_, 0);
lean_inc(v_a_2464_);
lean_dec_ref_known(v___y_2459_, 1);
v_tag_2465_ = 0;
struct lean_results_1 _res = {v_a_2464_, v_tag_2465_};
return _res;
}
}
else
{
uint8_t v_tag_2466_; 
v_tag_2466_ = 1;
struct lean_results_1 _res = {v___y_2459_, v_tag_2466_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_betaRevS___boxed(lean_object* v_f_2467_, lean_object* v_revArgs_2468_, lean_object* v_a_2469_, lean_object* v_a_2470_, lean_object* v_a_2471_, lean_object* v_a_2472_, lean_object* v_a_2473_, lean_object* v_a_2474_, lean_object* v_a_2475_){
_start:
{
lean_object* v_res_2476_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_betaRevS(v_f_2467_, v_revArgs_2468_, v_a_2469_, v_a_2470_, v_a_2471_, v_a_2472_, v_a_2473_, v_a_2474_);
v_res_2476_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2476_, 0, _res.v0);
}
lean_dec(v_a_2474_);
lean_dec_ref(v_a_2473_);
lean_dec(v_a_2472_);
lean_dec_ref(v_a_2471_);
lean_dec(v_a_2470_);
lean_dec_ref(v_a_2469_);
return v_res_2476_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_betaS(lean_object* v_f_2477_, lean_object* v_args_2478_, lean_object* v_a_2479_, lean_object* v_a_2480_, lean_object* v_a_2481_, lean_object* v_a_2482_, lean_object* v_a_2483_, lean_object* v_a_2484_){
_start:
{
lean_object* v___x_2486_; 
v___x_2486_ = l_Array_reverse___redArg(v_args_2478_);
return l_Lean_Meta_Sym_betaRevS(v_f_2477_, v___x_2486_, v_a_2479_, v_a_2480_, v_a_2481_, v_a_2482_, v_a_2483_, v_a_2484_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_betaS___boxed(lean_object* v_f_2489_, lean_object* v_args_2490_, lean_object* v_a_2491_, lean_object* v_a_2492_, lean_object* v_a_2493_, lean_object* v_a_2494_, lean_object* v_a_2495_, lean_object* v_a_2496_, lean_object* v_a_2497_){
_start:
{
lean_object* v_res_2498_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_betaS(v_f_2489_, v_args_2490_, v_a_2491_, v_a_2492_, v_a_2493_, v_a_2494_, v_a_2495_, v_a_2496_);
v_res_2498_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2498_, 0, _res.v0);
}
lean_dec(v_a_2496_);
lean_dec_ref(v_a_2495_);
lean_dec(v_a_2494_);
lean_dec_ref(v_a_2493_);
lean_dec(v_a_2492_);
lean_dec_ref(v_a_2491_);
return v_res_2498_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_LooseBVarsS(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_InstantiateS(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_LooseBVarsS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_InstantiateS(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_LooseBVarsS(uint8_t builtin);
lean_object* initialize_Init_Grind(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_InstantiateS(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_LooseBVarsS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InstantiateS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_InstantiateS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_InstantiateS(builtin);
}
#ifdef __cplusplus
}
#endif
