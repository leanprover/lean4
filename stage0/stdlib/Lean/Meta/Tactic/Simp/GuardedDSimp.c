// Lean compiler output
// Module: Lean.Meta.Tactic.Simp.GuardedDSimp
// Imports: public import Lean.Meta.Tactic.Simp.Types import Init.While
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
lean_object* l_Lean_Meta_mkLetFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_letBody_x21(lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Simp_Guarded_appGuard___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_bindingBody_x21(lean_object*);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_Simp_Guarded_subtermGuard(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Meta_getFunInfoNArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Simp_Guarded_checkInstanceArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_Meta_Simp_Guarded_couldBeInstanceParam(lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint64_t l_Lean_ExprStructEq_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
uint8_t l_Lean_ExprStructEq_beq(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_Simp_Guarded_couldHaveInstanceDeps(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Meta_Simp_Guarded_admitsStep(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
static const lean_string_object l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 2, .m_data = "↓ "};
static const lean_object* l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__1;
static const lean_string_object l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 4, .m_data = "↓ ← "};
static const lean_object* l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__2_value;
static lean_once_cell_t l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__3;
static const lean_string_object l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 2, .m_data = "← "};
static const lean_object* l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__4_value;
static lean_once_cell_t l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__5;
LEAN_EXPORT lean_object* l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0___closed__0_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0___closed__0_value)}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__0_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__1;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "with "};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__2 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__2_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__3;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__4 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__4_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__5;
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Simp_Guarded_guardedStep___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Simp_Guarded_guardedStep___closed__0 = (const lean_object*)&l_Lean_Meta_Simp_Guarded_guardedStep___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Simp_Guarded_guardedStep___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Simp_Guarded_guardedStep___closed__1 = (const lean_object*)&l_Lean_Meta_Simp_Guarded_guardedStep___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_guardedStep(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_guardedStep___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16_spec__22___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__8(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren_spec__5(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Lean.Expr"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Expr.updateLetE!"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "let expression expected"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.Expr.updateLambdaE!"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "lambda expected"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.Expr.updateForallE!"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "forall expected"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__5;
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "dsimp"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps___closed__0_value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___boxed(lean_object**);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16_spec__22(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_guardedTransformWithCache(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_guardedTransformWithCache___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = ((lean_object*)(l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__0));
v___x_3_ = l_Lean_stringToMessageData(v___x_2_);
return v___x_3_;
}
}
static lean_object* _init_l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_5_ = ((lean_object*)(l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__2));
v___x_6_ = l_Lean_stringToMessageData(v___x_5_);
return v___x_6_;
}
}
static lean_object* _init_l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__5(void){
_start:
{
lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_8_ = ((lean_object*)(l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__4));
v___x_9_ = l_Lean_stringToMessageData(v___x_8_);
return v___x_9_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg(lean_object* v_x_10_){
_start:
{
switch(lean_ptr_tag(v_x_10_))
{
case 0:
{
lean_object* v_declName_12_; uint8_t v_post_13_; uint8_t v_inv_14_; uint8_t v___x_15_; lean_object* v_r_16_; 
v_declName_12_ = lean_ctor_get(v_x_10_, 0);
lean_inc(v_declName_12_);
v_post_13_ = lean_ctor_get_uint8(v_x_10_, sizeof(void*)*1);
v_inv_14_ = lean_ctor_get_uint8(v_x_10_, sizeof(void*)*1 + 1);
lean_dec_ref_known(v_x_10_, 1);
v___x_15_ = 0;
v_r_16_ = l_Lean_MessageData_ofConstName(v_declName_12_, v___x_15_);
if (v_post_13_ == 0)
{
if (v_inv_14_ == 0)
{
lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; 
v___x_17_ = lean_obj_once(&l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__1, &l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__1_once, _init_l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__1);
v___x_18_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_18_, 0, v___x_17_);
lean_ctor_set(v___x_18_, 1, v_r_16_);
v___x_19_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_19_, 0, v___x_18_);
return v___x_19_;
}
else
{
lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; 
v___x_20_ = lean_obj_once(&l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__3, &l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__3_once, _init_l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__3);
v___x_21_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_21_, 0, v___x_20_);
lean_ctor_set(v___x_21_, 1, v_r_16_);
v___x_22_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_22_, 0, v___x_21_);
return v___x_22_;
}
}
else
{
if (v_inv_14_ == 0)
{
lean_object* v___x_23_; 
v___x_23_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_23_, 0, v_r_16_);
return v___x_23_;
}
else
{
lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; 
v___x_24_ = lean_obj_once(&l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__5, &l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__5_once, _init_l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__5);
v___x_25_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_25_, 0, v___x_24_);
lean_ctor_set(v___x_25_, 1, v_r_16_);
v___x_26_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_26_, 0, v___x_25_);
return v___x_26_;
}
}
}
case 1:
{
lean_object* v_fvarId_27_; lean_object* v___x_29_; uint8_t v_isShared_30_; uint8_t v_isSharedCheck_36_; 
v_fvarId_27_ = lean_ctor_get(v_x_10_, 0);
v_isSharedCheck_36_ = !lean_is_exclusive(v_x_10_);
if (v_isSharedCheck_36_ == 0)
{
v___x_29_ = v_x_10_;
v_isShared_30_ = v_isSharedCheck_36_;
goto v_resetjp_28_;
}
else
{
lean_inc(v_fvarId_27_);
lean_dec(v_x_10_);
v___x_29_ = lean_box(0);
v_isShared_30_ = v_isSharedCheck_36_;
goto v_resetjp_28_;
}
v_resetjp_28_:
{
lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_34_; 
v___x_31_ = l_Lean_mkFVar(v_fvarId_27_);
v___x_32_ = l_Lean_MessageData_ofExpr(v___x_31_);
if (v_isShared_30_ == 0)
{
lean_ctor_set_tag(v___x_29_, 0);
lean_ctor_set(v___x_29_, 0, v___x_32_);
v___x_34_ = v___x_29_;
goto v_reusejp_33_;
}
else
{
lean_object* v_reuseFailAlloc_35_; 
v_reuseFailAlloc_35_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_35_, 0, v___x_32_);
v___x_34_ = v_reuseFailAlloc_35_;
goto v_reusejp_33_;
}
v_reusejp_33_:
{
return v___x_34_;
}
}
}
case 2:
{
lean_object* v_ref_37_; lean_object* v___x_38_; lean_object* v___x_39_; 
v_ref_37_ = lean_ctor_get(v_x_10_, 1);
lean_inc(v_ref_37_);
lean_dec_ref_known(v_x_10_, 2);
v___x_38_ = l_Lean_MessageData_ofSyntax(v_ref_37_);
v___x_39_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_39_, 0, v___x_38_);
return v___x_39_;
}
case 3:
{
lean_object* v_name_40_; lean_object* v___x_42_; uint8_t v_isShared_43_; uint8_t v_isSharedCheck_48_; 
v_name_40_ = lean_ctor_get(v_x_10_, 0);
v_isSharedCheck_48_ = !lean_is_exclusive(v_x_10_);
if (v_isSharedCheck_48_ == 0)
{
v___x_42_ = v_x_10_;
v_isShared_43_ = v_isSharedCheck_48_;
goto v_resetjp_41_;
}
else
{
lean_inc(v_name_40_);
lean_dec(v_x_10_);
v___x_42_ = lean_box(0);
v_isShared_43_ = v_isSharedCheck_48_;
goto v_resetjp_41_;
}
v_resetjp_41_:
{
lean_object* v___x_44_; lean_object* v___x_46_; 
v___x_44_ = l_Lean_MessageData_ofName(v_name_40_);
if (v_isShared_43_ == 0)
{
lean_ctor_set_tag(v___x_42_, 0);
lean_ctor_set(v___x_42_, 0, v___x_44_);
v___x_46_ = v___x_42_;
goto v_reusejp_45_;
}
else
{
lean_object* v_reuseFailAlloc_47_; 
v_reuseFailAlloc_47_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_47_, 0, v___x_44_);
v___x_46_ = v_reuseFailAlloc_47_;
goto v_reusejp_45_;
}
v_reusejp_45_:
{
return v___x_46_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___boxed(lean_object* v_x_49_, lean_object* v___y_50_){
_start:
{
lean_object* v_res_51_; 
v_res_51_ = l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg(v_x_49_);
return v_res_51_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0(lean_object* v_x_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_){
_start:
{
lean_object* v___x_61_; 
v___x_61_ = l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg(v_x_52_);
return v___x_61_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___boxed(lean_object* v_x_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_){
_start:
{
lean_object* v_res_71_; 
v_res_71_ = l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0(v_x_62_, v___y_63_, v___y_64_, v___y_65_, v___y_66_, v___y_67_, v___y_68_, v___y_69_);
lean_dec(v___y_69_);
lean_dec_ref(v___y_68_);
lean_dec(v___y_67_);
lean_dec_ref(v___y_66_);
lean_dec(v___y_65_);
lean_dec_ref(v___y_64_);
lean_dec(v___y_63_);
return v_res_71_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0(lean_object* v_val_76_, lean_object* v_e_77_, lean_object* v___y_78_, lean_object* v_lastRewrite_x3f_79_, lean_object* v___x_80_, lean_object* v_snd_81_, lean_object* v_a_82_, lean_object* v_how_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_){
_start:
{
lean_object* v___x_92_; 
v___x_92_ = l_Lean_Meta_Simp_Guarded_admitsStep(v_val_76_, v_e_77_, v___y_78_, v_how_83_, v___y_84_, v___y_85_, v___y_86_, v___y_87_, v___y_88_, v___y_89_, v___y_90_);
if (lean_ptr_tag(v___x_92_) == 0)
{
lean_object* v_a_93_; lean_object* v___x_95_; uint8_t v_isShared_96_; uint8_t v_isSharedCheck_148_; 
v_a_93_ = lean_ctor_get(v___x_92_, 0);
v_isSharedCheck_148_ = !lean_is_exclusive(v___x_92_);
if (v_isSharedCheck_148_ == 0)
{
v___x_95_ = v___x_92_;
v_isShared_96_ = v_isSharedCheck_148_;
goto v_resetjp_94_;
}
else
{
lean_inc(v_a_93_);
lean_dec(v___x_92_);
v___x_95_ = lean_box(0);
v_isShared_96_ = v_isSharedCheck_148_;
goto v_resetjp_94_;
}
v_resetjp_94_:
{
uint8_t v___x_104_; 
v___x_104_ = lean_unbox(v_a_93_);
lean_dec(v_a_93_);
if (v___x_104_ == 0)
{
lean_dec_ref(v_a_82_);
if (lean_obj_tag(v_lastRewrite_x3f_79_) == 1)
{
lean_object* v_val_105_; lean_object* v___x_107_; uint8_t v_isShared_108_; uint8_t v_isSharedCheck_139_; 
v_val_105_ = lean_ctor_get(v_lastRewrite_x3f_79_, 0);
v_isSharedCheck_139_ = !lean_is_exclusive(v_lastRewrite_x3f_79_);
if (v_isSharedCheck_139_ == 0)
{
v___x_107_ = v_lastRewrite_x3f_79_;
v_isShared_108_ = v_isSharedCheck_139_;
goto v_resetjp_106_;
}
else
{
lean_inc(v_val_105_);
lean_dec(v_lastRewrite_x3f_79_);
v___x_107_ = lean_box(0);
v_isShared_108_ = v_isSharedCheck_139_;
goto v_resetjp_106_;
}
v_resetjp_106_:
{
lean_object* v_snd_109_; lean_object* v_fst_110_; lean_object* v___x_112_; uint8_t v_isShared_113_; uint8_t v_isSharedCheck_138_; 
v_snd_109_ = lean_ctor_get(v_val_105_, 1);
v_fst_110_ = lean_ctor_get(v_val_105_, 0);
v_isSharedCheck_138_ = !lean_is_exclusive(v_val_105_);
if (v_isSharedCheck_138_ == 0)
{
v___x_112_ = v_val_105_;
v_isShared_113_ = v_isSharedCheck_138_;
goto v_resetjp_111_;
}
else
{
lean_inc(v_snd_109_);
lean_inc(v_fst_110_);
lean_dec(v_val_105_);
v___x_112_ = lean_box(0);
v_isShared_113_ = v_isSharedCheck_138_;
goto v_resetjp_111_;
}
v_resetjp_111_:
{
lean_object* v_fst_114_; lean_object* v___x_116_; uint8_t v_isShared_117_; uint8_t v_isSharedCheck_136_; 
v_fst_114_ = lean_ctor_get(v_snd_109_, 0);
v_isSharedCheck_136_ = !lean_is_exclusive(v_snd_109_);
if (v_isSharedCheck_136_ == 0)
{
lean_object* v_unused_137_; 
v_unused_137_ = lean_ctor_get(v_snd_109_, 1);
lean_dec(v_unused_137_);
v___x_116_ = v_snd_109_;
v_isShared_117_ = v_isSharedCheck_136_;
goto v_resetjp_115_;
}
else
{
lean_inc(v_fst_114_);
lean_dec(v_snd_109_);
v___x_116_ = lean_box(0);
v_isShared_117_ = v_isSharedCheck_136_;
goto v_resetjp_115_;
}
v_resetjp_115_:
{
if (!lean_is_scalar(v_snd_81_))
{
lean_object* v_val_130_; lean_object* v_fst_131_; lean_object* v_snd_132_; uint8_t v___x_133_; 
v_val_130_ = lean_ctor_get(v_snd_81_, 0);
v_fst_131_ = lean_ctor_get(v_val_130_, 0);
v_snd_132_ = lean_ctor_get(v_val_130_, 1);
v___x_133_ = lean_nat_dec_lt(v_fst_110_, v_fst_131_);
if (v___x_133_ == 0)
{
uint8_t v___x_134_; 
v___x_134_ = lean_nat_dec_eq(v_fst_110_, v_fst_131_);
if (v___x_134_ == 0)
{
lean_dec_ref_known(v_snd_81_, 1);
lean_del_object(v___x_95_);
goto v___jp_118_;
}
else
{
uint8_t v___x_135_; 
v___x_135_ = lean_nat_dec_le(v_fst_114_, v_snd_132_);
if (v___x_135_ == 0)
{
lean_dec_ref_known(v_snd_81_, 1);
lean_del_object(v___x_95_);
goto v___jp_118_;
}
else
{
lean_del_object(v___x_116_);
lean_dec(v_fst_114_);
lean_del_object(v___x_112_);
lean_dec(v_fst_110_);
lean_del_object(v___x_107_);
lean_dec(v___x_80_);
goto v___jp_97_;
}
}
}
else
{
lean_del_object(v___x_116_);
lean_dec(v_fst_114_);
lean_del_object(v___x_112_);
lean_dec(v_fst_110_);
lean_del_object(v___x_107_);
lean_dec(v___x_80_);
goto v___jp_97_;
}
}
else
{
lean_del_object(v___x_95_);
goto v___jp_118_;
}
v___jp_118_:
{
lean_object* v___x_120_; 
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 1, v_fst_114_);
lean_ctor_set(v___x_116_, 0, v_fst_110_);
v___x_120_ = v___x_116_;
goto v_reusejp_119_;
}
else
{
lean_object* v_reuseFailAlloc_129_; 
v_reuseFailAlloc_129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_129_, 0, v_fst_110_);
lean_ctor_set(v_reuseFailAlloc_129_, 1, v_fst_114_);
v___x_120_ = v_reuseFailAlloc_129_;
goto v_reusejp_119_;
}
v_reusejp_119_:
{
lean_object* v___x_122_; 
if (v_isShared_108_ == 0)
{
lean_ctor_set(v___x_107_, 0, v___x_120_);
v___x_122_ = v___x_107_;
goto v_reusejp_121_;
}
else
{
lean_object* v_reuseFailAlloc_128_; 
v_reuseFailAlloc_128_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_128_, 0, v___x_120_);
v___x_122_ = v_reuseFailAlloc_128_;
goto v_reusejp_121_;
}
v_reusejp_121_:
{
lean_object* v___x_124_; 
if (v_isShared_113_ == 0)
{
lean_ctor_set(v___x_112_, 1, v___x_122_);
lean_ctor_set(v___x_112_, 0, v___x_80_);
v___x_124_ = v___x_112_;
goto v_reusejp_123_;
}
else
{
lean_object* v_reuseFailAlloc_127_; 
v_reuseFailAlloc_127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_127_, 0, v___x_80_);
lean_ctor_set(v_reuseFailAlloc_127_, 1, v___x_122_);
v___x_124_ = v_reuseFailAlloc_127_;
goto v_reusejp_123_;
}
v_reusejp_123_:
{
lean_object* v___x_125_; lean_object* v___x_126_; 
v___x_125_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_125_, 0, v___x_124_);
v___x_126_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_126_, 0, v___x_125_);
return v___x_126_;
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
lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; 
lean_del_object(v___x_95_);
lean_dec(v___x_80_);
lean_dec(v_lastRewrite_x3f_79_);
v___x_140_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0___closed__1));
v___x_141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_141_, 0, v___x_140_);
lean_ctor_set(v___x_141_, 1, v_snd_81_);
v___x_142_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_142_, 0, v___x_141_);
v___x_143_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_143_, 0, v___x_142_);
return v___x_143_;
}
}
else
{
lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; 
lean_del_object(v___x_95_);
lean_dec(v___x_80_);
lean_dec(v_lastRewrite_x3f_79_);
v___x_144_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_144_, 0, v_a_82_);
v___x_145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_145_, 0, v___x_144_);
lean_ctor_set(v___x_145_, 1, v_snd_81_);
v___x_146_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_146_, 0, v___x_145_);
v___x_147_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_147_, 0, v___x_146_);
return v___x_147_;
}
v___jp_97_:
{
lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_102_; 
v___x_98_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0___closed__1));
v___x_99_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_99_, 0, v___x_98_);
lean_ctor_set(v___x_99_, 1, v_snd_81_);
v___x_100_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_100_, 0, v___x_99_);
if (v_isShared_96_ == 0)
{
lean_ctor_set(v___x_95_, 0, v___x_100_);
v___x_102_ = v___x_95_;
goto v_reusejp_101_;
}
else
{
lean_object* v_reuseFailAlloc_103_; 
v_reuseFailAlloc_103_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_103_, 0, v___x_100_);
v___x_102_ = v_reuseFailAlloc_103_;
goto v_reusejp_101_;
}
v_reusejp_101_:
{
return v___x_102_;
}
}
}
}
else
{
lean_object* v_a_149_; lean_object* v___x_151_; uint8_t v_isShared_152_; uint8_t v_isSharedCheck_156_; 
lean_dec_ref(v_a_82_);
lean_dec(v_snd_81_);
lean_dec(v___x_80_);
lean_dec(v_lastRewrite_x3f_79_);
v_a_149_ = lean_ctor_get(v___x_92_, 0);
v_isSharedCheck_156_ = !lean_is_exclusive(v___x_92_);
if (v_isSharedCheck_156_ == 0)
{
v___x_151_ = v___x_92_;
v_isShared_152_ = v_isSharedCheck_156_;
goto v_resetjp_150_;
}
else
{
lean_inc(v_a_149_);
lean_dec(v___x_92_);
v___x_151_ = lean_box(0);
v_isShared_152_ = v_isSharedCheck_156_;
goto v_resetjp_150_;
}
v_resetjp_150_:
{
lean_object* v___x_154_; 
if (v_isShared_152_ == 0)
{
v___x_154_ = v___x_151_;
goto v_reusejp_153_;
}
else
{
lean_object* v_reuseFailAlloc_155_; 
v_reuseFailAlloc_155_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_155_, 0, v_a_149_);
v___x_154_ = v_reuseFailAlloc_155_;
goto v_reusejp_153_;
}
v_reusejp_153_:
{
return v___x_154_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0___boxed(lean_object* v_val_157_, lean_object* v_e_158_, lean_object* v___y_159_, lean_object* v_lastRewrite_x3f_160_, lean_object* v___x_161_, lean_object* v_snd_162_, lean_object* v_a_163_, lean_object* v_how_164_, lean_object* v___y_165_, lean_object* v___y_166_, lean_object* v___y_167_, lean_object* v___y_168_, lean_object* v___y_169_, lean_object* v___y_170_, lean_object* v___y_171_, lean_object* v___y_172_){
_start:
{
lean_object* v_res_173_; 
v_res_173_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0(v_val_157_, v_e_158_, v___y_159_, v_lastRewrite_x3f_160_, v___x_161_, v_snd_162_, v_a_163_, v_how_164_, v___y_165_, v___y_166_, v___y_167_, v___y_168_, v___y_169_, v___y_170_, v___y_171_);
lean_dec(v___y_171_);
lean_dec_ref(v___y_170_);
lean_dec(v___y_169_);
lean_dec_ref(v___y_168_);
lean_dec(v___y_167_);
lean_dec_ref(v___y_166_);
lean_dec(v___y_165_);
return v_res_173_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_175_; lean_object* v___x_176_; 
v___x_175_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__0));
v___x_176_ = l_Lean_stringToMessageData(v___x_175_);
return v___x_176_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_178_; lean_object* v___x_179_; 
v___x_178_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__2));
v___x_179_ = l_Lean_stringToMessageData(v___x_178_);
return v___x_179_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__5(void){
_start:
{
lean_object* v___x_181_; lean_object* v___x_182_; 
v___x_181_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__4));
v___x_182_ = l_Lean_stringToMessageData(v___x_181_);
return v___x_182_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg(lean_object* v_step_183_, lean_object* v_e_184_, lean_object* v_val_185_, lean_object* v_a_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_){
_start:
{
lean_object* v___y_196_; lean_object* v_snd_216_; lean_object* v___x_218_; uint8_t v_isShared_219_; uint8_t v_isSharedCheck_326_; 
v_snd_216_ = lean_ctor_get(v_a_186_, 1);
v_isSharedCheck_326_ = !lean_is_exclusive(v_a_186_);
if (v_isSharedCheck_326_ == 0)
{
lean_object* v_unused_327_; 
v_unused_327_ = lean_ctor_get(v_a_186_, 0);
lean_dec(v_unused_327_);
v___x_218_ = v_a_186_;
v_isShared_219_ = v_isSharedCheck_326_;
goto v_resetjp_217_;
}
else
{
lean_inc(v_snd_216_);
lean_dec(v_a_186_);
v___x_218_ = lean_box(0);
v_isShared_219_ = v_isSharedCheck_326_;
goto v_resetjp_217_;
}
v___jp_195_:
{
if (lean_ptr_tag(v___y_196_) == 0)
{
lean_object* v_a_197_; lean_object* v___x_199_; uint8_t v_isShared_200_; uint8_t v_isSharedCheck_207_; 
v_a_197_ = lean_ctor_get(v___y_196_, 0);
v_isSharedCheck_207_ = !lean_is_exclusive(v___y_196_);
if (v_isSharedCheck_207_ == 0)
{
v___x_199_ = v___y_196_;
v_isShared_200_ = v_isSharedCheck_207_;
goto v_resetjp_198_;
}
else
{
lean_inc(v_a_197_);
lean_dec(v___y_196_);
v___x_199_ = lean_box(0);
v_isShared_200_ = v_isSharedCheck_207_;
goto v_resetjp_198_;
}
v_resetjp_198_:
{
if (lean_obj_tag(v_a_197_) == 0)
{
lean_object* v_a_201_; lean_object* v___x_203_; 
lean_dec_ref(v_val_185_);
lean_dec_ref(v_e_184_);
lean_dec_ref(v_step_183_);
v_a_201_ = lean_ctor_get(v_a_197_, 0);
lean_inc(v_a_201_);
lean_dec_ref_known(v_a_197_, 1);
if (v_isShared_200_ == 0)
{
lean_ctor_set(v___x_199_, 0, v_a_201_);
v___x_203_ = v___x_199_;
goto v_reusejp_202_;
}
else
{
lean_object* v_reuseFailAlloc_204_; 
v_reuseFailAlloc_204_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_204_, 0, v_a_201_);
v___x_203_ = v_reuseFailAlloc_204_;
goto v_reusejp_202_;
}
v_reusejp_202_:
{
return v___x_203_;
}
}
else
{
lean_object* v_a_205_; 
lean_del_object(v___x_199_);
v_a_205_ = lean_ctor_get(v_a_197_, 0);
lean_inc(v_a_205_);
lean_dec_ref_known(v_a_197_, 1);
v_a_186_ = v_a_205_;
goto _start;
}
}
}
else
{
lean_object* v_a_208_; lean_object* v___x_210_; uint8_t v_isShared_211_; uint8_t v_isSharedCheck_215_; 
lean_dec_ref(v_val_185_);
lean_dec_ref(v_e_184_);
lean_dec_ref(v_step_183_);
v_a_208_ = lean_ctor_get(v___y_196_, 0);
v_isSharedCheck_215_ = !lean_is_exclusive(v___y_196_);
if (v_isSharedCheck_215_ == 0)
{
v___x_210_ = v___y_196_;
v_isShared_211_ = v_isSharedCheck_215_;
goto v_resetjp_209_;
}
else
{
lean_inc(v_a_208_);
lean_dec(v___y_196_);
v___x_210_ = lean_box(0);
v_isShared_211_ = v_isSharedCheck_215_;
goto v_resetjp_209_;
}
v_resetjp_209_:
{
lean_object* v___x_213_; 
if (v_isShared_211_ == 0)
{
v___x_213_ = v___x_210_;
goto v_reusejp_212_;
}
else
{
lean_object* v_reuseFailAlloc_214_; 
v_reuseFailAlloc_214_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_214_, 0, v_a_208_);
v___x_213_ = v_reuseFailAlloc_214_;
goto v_reusejp_212_;
}
v_reusejp_212_:
{
return v___x_213_;
}
}
}
}
v_resetjp_217_:
{
lean_object* v_resume_x3f_220_; lean_object* v___x_221_; lean_object* v_cache_222_; lean_object* v_hypCache_223_; lean_object* v_congrCache_224_; lean_object* v_dsimpCache_225_; lean_object* v_usedTheorems_226_; lean_object* v_numSteps_227_; lean_object* v_diag_228_; lean_object* v_numRefused_229_; lean_object* v_refusal_x3f_230_; lean_object* v_nextGuard_x3f_231_; lean_object* v___x_233_; uint8_t v_isShared_234_; uint8_t v_isSharedCheck_323_; 
v_resume_x3f_220_ = lean_box(0);
v___x_221_ = lean_st_ref_take(v___y_189_);
v_cache_222_ = lean_ctor_get(v___x_221_, 0);
v_hypCache_223_ = lean_ctor_get(v___x_221_, 1);
v_congrCache_224_ = lean_ctor_get(v___x_221_, 2);
v_dsimpCache_225_ = lean_ctor_get(v___x_221_, 3);
v_usedTheorems_226_ = lean_ctor_get(v___x_221_, 4);
v_numSteps_227_ = lean_ctor_get(v___x_221_, 5);
v_diag_228_ = lean_ctor_get(v___x_221_, 6);
v_numRefused_229_ = lean_ctor_get(v___x_221_, 7);
v_refusal_x3f_230_ = lean_ctor_get(v___x_221_, 8);
v_nextGuard_x3f_231_ = lean_ctor_get(v___x_221_, 11);
v_isSharedCheck_323_ = !lean_is_exclusive(v___x_221_);
if (v_isSharedCheck_323_ == 0)
{
lean_object* v_unused_324_; lean_object* v_unused_325_; 
v_unused_324_ = lean_ctor_get(v___x_221_, 10);
lean_dec(v_unused_324_);
v_unused_325_ = lean_ctor_get(v___x_221_, 9);
lean_dec(v_unused_325_);
v___x_233_ = v___x_221_;
v_isShared_234_ = v_isSharedCheck_323_;
goto v_resetjp_232_;
}
else
{
lean_inc(v_nextGuard_x3f_231_);
lean_inc(v_refusal_x3f_230_);
lean_inc(v_numRefused_229_);
lean_inc(v_diag_228_);
lean_inc(v_numSteps_227_);
lean_inc(v_usedTheorems_226_);
lean_inc(v_dsimpCache_225_);
lean_inc(v_congrCache_224_);
lean_inc(v_hypCache_223_);
lean_inc(v_cache_222_);
lean_dec(v___x_221_);
v___x_233_ = lean_box(0);
v_isShared_234_ = v_isSharedCheck_323_;
goto v_resetjp_232_;
}
v_resetjp_232_:
{
lean_object* v___x_236_; 
lean_inc(v_snd_216_);
if (v_isShared_234_ == 0)
{
lean_ctor_set(v___x_233_, 10, v_resume_x3f_220_);
lean_ctor_set(v___x_233_, 9, v_snd_216_);
v___x_236_ = v___x_233_;
goto v_reusejp_235_;
}
else
{
lean_object* v_reuseFailAlloc_322_; 
v_reuseFailAlloc_322_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_322_, 0, v_cache_222_);
lean_ctor_set(v_reuseFailAlloc_322_, 1, v_hypCache_223_);
lean_ctor_set(v_reuseFailAlloc_322_, 2, v_congrCache_224_);
lean_ctor_set(v_reuseFailAlloc_322_, 3, v_dsimpCache_225_);
lean_ctor_set(v_reuseFailAlloc_322_, 4, v_usedTheorems_226_);
lean_ctor_set(v_reuseFailAlloc_322_, 5, v_numSteps_227_);
lean_ctor_set(v_reuseFailAlloc_322_, 6, v_diag_228_);
lean_ctor_set(v_reuseFailAlloc_322_, 7, v_numRefused_229_);
lean_ctor_set(v_reuseFailAlloc_322_, 8, v_refusal_x3f_230_);
lean_ctor_set(v_reuseFailAlloc_322_, 9, v_snd_216_);
lean_ctor_set(v_reuseFailAlloc_322_, 10, v_resume_x3f_220_);
lean_ctor_set(v_reuseFailAlloc_322_, 11, v_nextGuard_x3f_231_);
v___x_236_ = v_reuseFailAlloc_322_;
goto v_reusejp_235_;
}
v_reusejp_235_:
{
lean_object* v___x_237_; lean_object* v___x_238_; 
v___x_237_ = lean_st_ref_put(v___y_189_, v___x_236_);
lean_inc_ref(v_step_183_);
lean_inc(v___y_193_);
lean_inc_ref(v___y_192_);
lean_inc(v___y_191_);
lean_inc_ref(v___y_190_);
lean_inc(v___y_189_);
lean_inc_ref(v___y_188_);
lean_inc(v___y_187_);
lean_inc_ref(v_e_184_);
v___x_238_ = lean_apply_9(v_step_183_, v_e_184_, v___y_187_, v___y_188_, v___y_189_, v___y_190_, v___y_191_, v___y_192_, v___y_193_, lean_box(0));
if (lean_ptr_tag(v___x_238_) == 0)
{
lean_object* v_a_239_; lean_object* v___x_241_; uint8_t v_isShared_242_; uint8_t v_isSharedCheck_313_; 
v_a_239_ = lean_ctor_get(v___x_238_, 0);
v_isSharedCheck_313_ = !lean_is_exclusive(v___x_238_);
if (v_isSharedCheck_313_ == 0)
{
v___x_241_ = v___x_238_;
v_isShared_242_ = v_isSharedCheck_313_;
goto v_resetjp_240_;
}
else
{
lean_inc(v_a_239_);
lean_dec(v___x_238_);
v___x_241_ = lean_box(0);
v_isShared_242_ = v_isSharedCheck_313_;
goto v_resetjp_240_;
}
v_resetjp_240_:
{
lean_object* v___x_243_; lean_object* v_cache_244_; lean_object* v_hypCache_245_; lean_object* v_congrCache_246_; lean_object* v_dsimpCache_247_; lean_object* v_usedTheorems_248_; lean_object* v_numSteps_249_; lean_object* v_diag_250_; lean_object* v_numRefused_251_; lean_object* v_refusal_x3f_252_; lean_object* v_lastRewrite_x3f_253_; lean_object* v_nextGuard_x3f_254_; lean_object* v___x_256_; uint8_t v_isShared_257_; uint8_t v_isSharedCheck_311_; 
v___x_243_ = lean_st_ref_take(v___y_189_);
v_cache_244_ = lean_ctor_get(v___x_243_, 0);
v_hypCache_245_ = lean_ctor_get(v___x_243_, 1);
v_congrCache_246_ = lean_ctor_get(v___x_243_, 2);
v_dsimpCache_247_ = lean_ctor_get(v___x_243_, 3);
v_usedTheorems_248_ = lean_ctor_get(v___x_243_, 4);
v_numSteps_249_ = lean_ctor_get(v___x_243_, 5);
v_diag_250_ = lean_ctor_get(v___x_243_, 6);
v_numRefused_251_ = lean_ctor_get(v___x_243_, 7);
v_refusal_x3f_252_ = lean_ctor_get(v___x_243_, 8);
v_lastRewrite_x3f_253_ = lean_ctor_get(v___x_243_, 10);
v_nextGuard_x3f_254_ = lean_ctor_get(v___x_243_, 11);
v_isSharedCheck_311_ = !lean_is_exclusive(v___x_243_);
if (v_isSharedCheck_311_ == 0)
{
lean_object* v_unused_312_; 
v_unused_312_ = lean_ctor_get(v___x_243_, 9);
lean_dec(v_unused_312_);
v___x_256_ = v___x_243_;
v_isShared_257_ = v_isSharedCheck_311_;
goto v_resetjp_255_;
}
else
{
lean_inc(v_nextGuard_x3f_254_);
lean_inc(v_lastRewrite_x3f_253_);
lean_inc(v_refusal_x3f_252_);
lean_inc(v_numRefused_251_);
lean_inc(v_diag_250_);
lean_inc(v_numSteps_249_);
lean_inc(v_usedTheorems_248_);
lean_inc(v_dsimpCache_247_);
lean_inc(v_congrCache_246_);
lean_inc(v_hypCache_245_);
lean_inc(v_cache_244_);
lean_dec(v___x_243_);
v___x_256_ = lean_box(0);
v_isShared_257_ = v_isSharedCheck_311_;
goto v_resetjp_255_;
}
v_resetjp_255_:
{
lean_object* v___x_259_; 
if (v_isShared_257_ == 0)
{
lean_ctor_set(v___x_256_, 9, v_resume_x3f_220_);
v___x_259_ = v___x_256_;
goto v_reusejp_258_;
}
else
{
lean_object* v_reuseFailAlloc_310_; 
v_reuseFailAlloc_310_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_310_, 0, v_cache_244_);
lean_ctor_set(v_reuseFailAlloc_310_, 1, v_hypCache_245_);
lean_ctor_set(v_reuseFailAlloc_310_, 2, v_congrCache_246_);
lean_ctor_set(v_reuseFailAlloc_310_, 3, v_dsimpCache_247_);
lean_ctor_set(v_reuseFailAlloc_310_, 4, v_usedTheorems_248_);
lean_ctor_set(v_reuseFailAlloc_310_, 5, v_numSteps_249_);
lean_ctor_set(v_reuseFailAlloc_310_, 6, v_diag_250_);
lean_ctor_set(v_reuseFailAlloc_310_, 7, v_numRefused_251_);
lean_ctor_set(v_reuseFailAlloc_310_, 8, v_refusal_x3f_252_);
lean_ctor_set(v_reuseFailAlloc_310_, 9, v_resume_x3f_220_);
lean_ctor_set(v_reuseFailAlloc_310_, 10, v_lastRewrite_x3f_253_);
lean_ctor_set(v_reuseFailAlloc_310_, 11, v_nextGuard_x3f_254_);
v___x_259_ = v_reuseFailAlloc_310_;
goto v_reusejp_258_;
}
v_reusejp_258_:
{
lean_object* v___x_260_; lean_object* v___y_262_; 
v___x_260_ = lean_st_ref_put(v___y_189_, v___x_259_);
if (lean_obj_tag(v_a_239_) == 2)
{
lean_object* v_e_x3f_307_; 
v_e_x3f_307_ = lean_ctor_get(v_a_239_, 0);
if (!lean_is_scalar(v_e_x3f_307_))
{
lean_object* v_val_308_; 
v_val_308_ = lean_ctor_get(v_e_x3f_307_, 0);
lean_inc(v_val_308_);
v___y_262_ = v_val_308_;
goto v___jp_261_;
}
else
{
lean_inc_ref(v_e_184_);
v___y_262_ = v_e_184_;
goto v___jp_261_;
}
}
else
{
lean_object* v_e_309_; 
v_e_309_ = lean_ctor_get(v_a_239_, 0);
lean_inc_ref(v_e_309_);
v___y_262_ = v_e_309_;
goto v___jp_261_;
}
v___jp_261_:
{
uint8_t v___x_263_; 
v___x_263_ = lean_expr_eqv(v___y_262_, v_e_184_);
if (v___x_263_ == 0)
{
lean_object* v___x_264_; lean_object* v_lastRewrite_x3f_265_; 
lean_del_object(v___x_241_);
lean_del_object(v___x_218_);
v___x_264_ = lean_st_ref_get(v___y_189_);
v_lastRewrite_x3f_265_ = lean_ctor_get(v___x_264_, 10);
lean_inc(v_lastRewrite_x3f_265_);
lean_dec(v___x_264_);
if (!lean_is_scalar(v_lastRewrite_x3f_265_))
{
lean_object* v_val_268_; lean_object* v_snd_269_; lean_object* v___x_271_; uint8_t v_isShared_272_; uint8_t v_isSharedCheck_298_; 
v_val_268_ = lean_ctor_get(v_lastRewrite_x3f_265_, 0);
lean_inc(v_val_268_);
v_snd_269_ = lean_ctor_get(v_val_268_, 1);
v_isSharedCheck_298_ = !lean_is_exclusive(v_val_268_);
if (v_isSharedCheck_298_ == 0)
{
lean_object* v_unused_299_; 
v_unused_299_ = lean_ctor_get(v_val_268_, 0);
lean_dec(v_unused_299_);
v___x_271_ = v_val_268_;
v_isShared_272_ = v_isSharedCheck_298_;
goto v_resetjp_270_;
}
else
{
lean_inc(v_snd_269_);
lean_dec(v_val_268_);
v___x_271_ = lean_box(0);
v_isShared_272_ = v_isSharedCheck_298_;
goto v_resetjp_270_;
}
v_resetjp_270_:
{
lean_object* v_snd_273_; lean_object* v___x_275_; uint8_t v_isShared_276_; uint8_t v_isSharedCheck_296_; 
v_snd_273_ = lean_ctor_get(v_snd_269_, 1);
v_isSharedCheck_296_ = !lean_is_exclusive(v_snd_269_);
if (v_isSharedCheck_296_ == 0)
{
lean_object* v_unused_297_; 
v_unused_297_ = lean_ctor_get(v_snd_269_, 0);
lean_dec(v_unused_297_);
v___x_275_ = v_snd_269_;
v_isShared_276_ = v_isSharedCheck_296_;
goto v_resetjp_274_;
}
else
{
lean_inc(v_snd_273_);
lean_dec(v_snd_269_);
v___x_275_ = lean_box(0);
v_isShared_276_ = v_isSharedCheck_296_;
goto v_resetjp_274_;
}
v_resetjp_274_:
{
lean_object* v___x_277_; 
v___x_277_ = l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg(v_snd_273_);
if (lean_ptr_tag(v___x_277_) == 0)
{
lean_object* v_a_278_; lean_object* v___x_279_; lean_object* v___x_281_; 
v_a_278_ = lean_ctor_get(v___x_277_, 0);
lean_inc(v_a_278_);
lean_dec_ref_known(v___x_277_, 1);
v___x_279_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__3, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__3_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__3);
if (v_isShared_276_ == 0)
{
lean_ctor_set_tag(v___x_275_, 7);
lean_ctor_set(v___x_275_, 1, v_a_278_);
lean_ctor_set(v___x_275_, 0, v___x_279_);
v___x_281_ = v___x_275_;
goto v_reusejp_280_;
}
else
{
lean_object* v_reuseFailAlloc_287_; 
v_reuseFailAlloc_287_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_287_, 0, v___x_279_);
lean_ctor_set(v_reuseFailAlloc_287_, 1, v_a_278_);
v___x_281_ = v_reuseFailAlloc_287_;
goto v_reusejp_280_;
}
v_reusejp_280_:
{
lean_object* v___x_282_; lean_object* v___x_284_; 
v___x_282_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__5, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__5_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__5);
if (v_isShared_272_ == 0)
{
lean_ctor_set_tag(v___x_271_, 7);
lean_ctor_set(v___x_271_, 1, v___x_282_);
lean_ctor_set(v___x_271_, 0, v___x_281_);
v___x_284_ = v___x_271_;
goto v_reusejp_283_;
}
else
{
lean_object* v_reuseFailAlloc_286_; 
v_reuseFailAlloc_286_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_286_, 0, v___x_281_);
lean_ctor_set(v_reuseFailAlloc_286_, 1, v___x_282_);
v___x_284_ = v_reuseFailAlloc_286_;
goto v_reusejp_283_;
}
v_reusejp_283_:
{
lean_object* v___x_285_; 
lean_inc_ref(v_e_184_);
lean_inc_ref(v_val_185_);
v___x_285_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0(v_val_185_, v_e_184_, v___y_262_, v_lastRewrite_x3f_265_, v_resume_x3f_220_, v_snd_216_, v_a_239_, v___x_284_, v___y_187_, v___y_188_, v___y_189_, v___y_190_, v___y_191_, v___y_192_, v___y_193_);
v___y_196_ = v___x_285_;
goto v___jp_195_;
}
}
}
else
{
lean_object* v_a_288_; lean_object* v___x_290_; uint8_t v_isShared_291_; uint8_t v_isSharedCheck_295_; 
lean_del_object(v___x_275_);
lean_del_object(v___x_271_);
lean_dec_ref_known(v_lastRewrite_x3f_265_, 1);
lean_dec_ref(v___y_262_);
lean_dec(v_a_239_);
lean_dec(v_snd_216_);
lean_dec_ref(v_val_185_);
lean_dec_ref(v_e_184_);
lean_dec_ref(v_step_183_);
v_a_288_ = lean_ctor_get(v___x_277_, 0);
v_isSharedCheck_295_ = !lean_is_exclusive(v___x_277_);
if (v_isSharedCheck_295_ == 0)
{
v___x_290_ = v___x_277_;
v_isShared_291_ = v_isSharedCheck_295_;
goto v_resetjp_289_;
}
else
{
lean_inc(v_a_288_);
lean_dec(v___x_277_);
v___x_290_ = lean_box(0);
v_isShared_291_ = v_isSharedCheck_295_;
goto v_resetjp_289_;
}
v_resetjp_289_:
{
lean_object* v___x_293_; 
if (v_isShared_291_ == 0)
{
v___x_293_ = v___x_290_;
goto v_reusejp_292_;
}
else
{
lean_object* v_reuseFailAlloc_294_; 
v_reuseFailAlloc_294_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_294_, 0, v_a_288_);
v___x_293_ = v_reuseFailAlloc_294_;
goto v_reusejp_292_;
}
v_reusejp_292_:
{
return v___x_293_;
}
}
}
}
}
}
else
{
lean_object* v___x_266_; lean_object* v___x_267_; 
v___x_266_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__1, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__1_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__1);
lean_inc_ref(v_e_184_);
lean_inc_ref(v_val_185_);
v___x_267_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0(v_val_185_, v_e_184_, v___y_262_, v_lastRewrite_x3f_265_, v_resume_x3f_220_, v_snd_216_, v_a_239_, v___x_266_, v___y_187_, v___y_188_, v___y_189_, v___y_190_, v___y_191_, v___y_192_, v___y_193_);
v___y_196_ = v___x_267_;
goto v___jp_195_;
}
}
else
{
lean_object* v___x_300_; lean_object* v___x_302_; 
lean_dec_ref(v___y_262_);
lean_dec_ref(v_val_185_);
lean_dec_ref(v_e_184_);
lean_dec_ref(v_step_183_);
v___x_300_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_300_, 0, v_a_239_);
if (v_isShared_219_ == 0)
{
lean_ctor_set(v___x_218_, 0, v___x_300_);
v___x_302_ = v___x_218_;
goto v_reusejp_301_;
}
else
{
lean_object* v_reuseFailAlloc_306_; 
v_reuseFailAlloc_306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_306_, 0, v___x_300_);
lean_ctor_set(v_reuseFailAlloc_306_, 1, v_snd_216_);
v___x_302_ = v_reuseFailAlloc_306_;
goto v_reusejp_301_;
}
v_reusejp_301_:
{
lean_object* v___x_304_; 
if (v_isShared_242_ == 0)
{
lean_ctor_set(v___x_241_, 0, v___x_302_);
v___x_304_ = v___x_241_;
goto v_reusejp_303_;
}
else
{
lean_object* v_reuseFailAlloc_305_; 
v_reuseFailAlloc_305_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_305_, 0, v___x_302_);
v___x_304_ = v_reuseFailAlloc_305_;
goto v_reusejp_303_;
}
v_reusejp_303_:
{
return v___x_304_;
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
lean_object* v_a_314_; lean_object* v___x_316_; uint8_t v_isShared_317_; uint8_t v_isSharedCheck_321_; 
lean_del_object(v___x_218_);
lean_dec(v_snd_216_);
lean_dec_ref(v_val_185_);
lean_dec_ref(v_e_184_);
lean_dec_ref(v_step_183_);
v_a_314_ = lean_ctor_get(v___x_238_, 0);
v_isSharedCheck_321_ = !lean_is_exclusive(v___x_238_);
if (v_isSharedCheck_321_ == 0)
{
v___x_316_ = v___x_238_;
v_isShared_317_ = v_isSharedCheck_321_;
goto v_resetjp_315_;
}
else
{
lean_inc(v_a_314_);
lean_dec(v___x_238_);
v___x_316_ = lean_box(0);
v_isShared_317_ = v_isSharedCheck_321_;
goto v_resetjp_315_;
}
v_resetjp_315_:
{
lean_object* v___x_319_; 
if (v_isShared_317_ == 0)
{
v___x_319_ = v___x_316_;
goto v_reusejp_318_;
}
else
{
lean_object* v_reuseFailAlloc_320_; 
v_reuseFailAlloc_320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_320_, 0, v_a_314_);
v___x_319_ = v_reuseFailAlloc_320_;
goto v_reusejp_318_;
}
v_reusejp_318_:
{
return v___x_319_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___boxed(lean_object* v_step_328_, lean_object* v_e_329_, lean_object* v_val_330_, lean_object* v_a_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_){
_start:
{
lean_object* v_res_340_; 
v_res_340_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg(v_step_328_, v_e_329_, v_val_330_, v_a_331_, v___y_332_, v___y_333_, v___y_334_, v___y_335_, v___y_336_, v___y_337_, v___y_338_);
lean_dec(v___y_338_);
lean_dec_ref(v___y_337_);
lean_dec(v___y_336_);
lean_dec_ref(v___y_335_);
lean_dec(v___y_334_);
lean_dec_ref(v___y_333_);
lean_dec(v___y_332_);
return v_res_340_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_guardedStep(lean_object* v_guard_x3f_345_, lean_object* v_step_346_, lean_object* v_e_347_, lean_object* v_a_348_, lean_object* v_a_349_, lean_object* v_a_350_, lean_object* v_a_351_, lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_){
_start:
{
if (lean_obj_tag(v_guard_x3f_345_) == 1)
{
lean_object* v_val_356_; lean_object* v___x_357_; lean_object* v___x_358_; 
v_val_356_ = lean_ctor_get(v_guard_x3f_345_, 0);
lean_inc(v_val_356_);
lean_dec_ref_known(v_guard_x3f_345_, 1);
v___x_357_ = ((lean_object*)(l_Lean_Meta_Simp_Guarded_guardedStep___closed__0));
v___x_358_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg(v_step_346_, v_e_347_, v_val_356_, v___x_357_, v_a_348_, v_a_349_, v_a_350_, v_a_351_, v_a_352_, v_a_353_, v_a_354_);
if (lean_ptr_tag(v___x_358_) == 0)
{
lean_object* v_a_359_; lean_object* v___x_361_; uint8_t v_isShared_362_; uint8_t v_isSharedCheck_372_; 
v_a_359_ = lean_ctor_get(v___x_358_, 0);
v_isSharedCheck_372_ = !lean_is_exclusive(v___x_358_);
if (v_isSharedCheck_372_ == 0)
{
v___x_361_ = v___x_358_;
v_isShared_362_ = v_isSharedCheck_372_;
goto v_resetjp_360_;
}
else
{
lean_inc(v_a_359_);
lean_dec(v___x_358_);
v___x_361_ = lean_box(0);
v_isShared_362_ = v_isSharedCheck_372_;
goto v_resetjp_360_;
}
v_resetjp_360_:
{
lean_object* v_fst_363_; 
v_fst_363_ = lean_ctor_get(v_a_359_, 0);
lean_inc(v_fst_363_);
lean_dec(v_a_359_);
if (!lean_is_scalar(v_fst_363_))
{
lean_object* v_val_368_; lean_object* v___x_370_; 
v_val_368_ = lean_ctor_get(v_fst_363_, 0);
lean_inc(v_val_368_);
lean_dec_ref_known(v_fst_363_, 1);
if (v_isShared_362_ == 0)
{
lean_ctor_set(v___x_361_, 0, v_val_368_);
v___x_370_ = v___x_361_;
goto v_reusejp_369_;
}
else
{
lean_object* v_reuseFailAlloc_371_; 
v_reuseFailAlloc_371_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_371_, 0, v_val_368_);
v___x_370_ = v_reuseFailAlloc_371_;
goto v_reusejp_369_;
}
v_reusejp_369_:
{
return v___x_370_;
}
}
else
{
lean_object* v___x_364_; lean_object* v___x_366_; 
v___x_364_ = ((lean_object*)(l_Lean_Meta_Simp_Guarded_guardedStep___closed__1));
if (v_isShared_362_ == 0)
{
lean_ctor_set(v___x_361_, 0, v___x_364_);
v___x_366_ = v___x_361_;
goto v_reusejp_365_;
}
else
{
lean_object* v_reuseFailAlloc_367_; 
v_reuseFailAlloc_367_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_367_, 0, v___x_364_);
v___x_366_ = v_reuseFailAlloc_367_;
goto v_reusejp_365_;
}
v_reusejp_365_:
{
return v___x_366_;
}
}
}
}
else
{
lean_object* v_a_373_; lean_object* v___x_375_; uint8_t v_isShared_376_; uint8_t v_isSharedCheck_380_; 
v_a_373_ = lean_ctor_get(v___x_358_, 0);
v_isSharedCheck_380_ = !lean_is_exclusive(v___x_358_);
if (v_isSharedCheck_380_ == 0)
{
v___x_375_ = v___x_358_;
v_isShared_376_ = v_isSharedCheck_380_;
goto v_resetjp_374_;
}
else
{
lean_inc(v_a_373_);
lean_dec(v___x_358_);
v___x_375_ = lean_box(0);
v_isShared_376_ = v_isSharedCheck_380_;
goto v_resetjp_374_;
}
v_resetjp_374_:
{
lean_object* v___x_378_; 
if (v_isShared_376_ == 0)
{
v___x_378_ = v___x_375_;
goto v_reusejp_377_;
}
else
{
lean_object* v_reuseFailAlloc_379_; 
v_reuseFailAlloc_379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_379_, 0, v_a_373_);
v___x_378_ = v_reuseFailAlloc_379_;
goto v_reusejp_377_;
}
v_reusejp_377_:
{
return v___x_378_;
}
}
}
}
else
{
lean_object* v___x_381_; 
lean_dec(v_guard_x3f_345_);
lean_inc(v_a_354_);
lean_inc_ref(v_a_353_);
lean_inc(v_a_352_);
lean_inc_ref(v_a_351_);
lean_inc(v_a_350_);
lean_inc_ref(v_a_349_);
lean_inc(v_a_348_);
v___x_381_ = lean_apply_9(v_step_346_, v_e_347_, v_a_348_, v_a_349_, v_a_350_, v_a_351_, v_a_352_, v_a_353_, v_a_354_, lean_box(0));
return v___x_381_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_guardedStep___boxed(lean_object* v_guard_x3f_382_, lean_object* v_step_383_, lean_object* v_e_384_, lean_object* v_a_385_, lean_object* v_a_386_, lean_object* v_a_387_, lean_object* v_a_388_, lean_object* v_a_389_, lean_object* v_a_390_, lean_object* v_a_391_, lean_object* v_a_392_){
_start:
{
lean_object* v_res_393_; 
v_res_393_ = l_Lean_Meta_Simp_Guarded_guardedStep(v_guard_x3f_382_, v_step_383_, v_e_384_, v_a_385_, v_a_386_, v_a_387_, v_a_388_, v_a_389_, v_a_390_, v_a_391_);
lean_dec(v_a_391_);
lean_dec_ref(v_a_390_);
lean_dec(v_a_389_);
lean_dec_ref(v_a_388_);
lean_dec(v_a_387_);
lean_dec_ref(v_a_386_);
lean_dec(v_a_385_);
return v_res_393_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1(lean_object* v_step_394_, lean_object* v_e_395_, lean_object* v_val_396_, lean_object* v_inst_397_, lean_object* v_a_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_){
_start:
{
lean_object* v___x_407_; 
v___x_407_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg(v_step_394_, v_e_395_, v_val_396_, v_a_398_, v___y_399_, v___y_400_, v___y_401_, v___y_402_, v___y_403_, v___y_404_, v___y_405_);
return v___x_407_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___boxed(lean_object* v_step_408_, lean_object* v_e_409_, lean_object* v_val_410_, lean_object* v_inst_411_, lean_object* v_a_412_, lean_object* v___y_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_){
_start:
{
lean_object* v_res_421_; 
v_res_421_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1(v_step_408_, v_e_409_, v_val_410_, v_inst_411_, v_a_412_, v___y_413_, v___y_414_, v___y_415_, v___y_416_, v___y_417_, v___y_418_, v___y_419_);
lean_dec(v___y_419_);
lean_dec_ref(v___y_418_);
lean_dec(v___y_417_);
lean_dec_ref(v___y_416_);
lean_dec(v___y_415_);
lean_dec_ref(v___y_414_);
lean_dec(v___y_413_);
return v_res_421_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___lam__0(lean_object* v_a_422_, lean_object* v_val_423_, lean_object* v_a_x3f_424_){
_start:
{
lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; 
v___x_426_ = lean_st_ref_take(v_a_422_);
lean_dec(v___x_426_);
v___x_427_ = lean_box(0);
v___x_428_ = lean_st_ref_put(v_a_422_, v_val_423_);
v___x_429_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_429_, 0, v___x_427_);
return v___x_429_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___lam__0___boxed(lean_object* v_a_430_, lean_object* v_val_431_, lean_object* v_a_x3f_432_, lean_object* v___y_433_){
_start:
{
lean_object* v_res_434_; 
v_res_434_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___lam__0(v_a_430_, v_val_431_, v_a_x3f_432_);
lean_dec(v_a_x3f_432_);
lean_dec(v_a_430_);
return v_res_434_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__0(void){
_start:
{
lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; 
v___x_435_ = lean_box(0);
v___x_436_ = lean_unsigned_to_nat(16u);
v___x_437_ = lean_mk_array(v___x_436_, v___x_435_);
return v___x_437_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__1(void){
_start:
{
lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; 
v___x_438_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__0, &l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__0);
v___x_439_ = lean_unsigned_to_nat(0u);
v___x_440_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_440_, 0, v___x_439_);
lean_ctor_set(v___x_440_, 1, v___x_438_);
return v___x_440_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg(lean_object* v_numLocalInstances_441_, lean_object* v_x_442_, lean_object* v_a_443_, lean_object* v_a_444_, lean_object* v_a_445_, lean_object* v_a_446_, lean_object* v_a_447_, lean_object* v_a_448_, lean_object* v_a_449_, lean_object* v_a_450_){
_start:
{
lean_object* v_localInstances_452_; lean_object* v___x_453_; uint8_t v___x_454_; 
v_localInstances_452_ = lean_ctor_get(v_a_447_, 3);
v___x_453_ = lean_array_get_size(v_localInstances_452_);
v___x_454_ = lean_nat_dec_eq(v___x_453_, v_numLocalInstances_441_);
if (v___x_454_ == 0)
{
lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v_r_459_; 
v___x_455_ = lean_st_ref_get(v_a_443_);
v___x_456_ = lean_st_ref_take(v_a_443_);
lean_dec(v___x_456_);
v___x_457_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__1, &l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__1);
v___x_458_ = lean_st_ref_put(v_a_443_, v___x_457_);
lean_inc(v_a_450_);
lean_inc_ref(v_a_449_);
lean_inc(v_a_448_);
lean_inc_ref(v_a_447_);
lean_inc(v_a_446_);
lean_inc_ref(v_a_445_);
lean_inc(v_a_444_);
lean_inc(v_a_443_);
v_r_459_ = lean_apply_9(v_x_442_, v_a_443_, v_a_444_, v_a_445_, v_a_446_, v_a_447_, v_a_448_, v_a_449_, v_a_450_, lean_box(0));
if (lean_ptr_tag(v_r_459_) == 0)
{
lean_object* v_a_460_; lean_object* v___x_462_; uint8_t v_isShared_463_; uint8_t v_isSharedCheck_476_; 
v_a_460_ = lean_ctor_get(v_r_459_, 0);
v_isSharedCheck_476_ = !lean_is_exclusive(v_r_459_);
if (v_isSharedCheck_476_ == 0)
{
v___x_462_ = v_r_459_;
v_isShared_463_ = v_isSharedCheck_476_;
goto v_resetjp_461_;
}
else
{
lean_inc(v_a_460_);
lean_dec(v_r_459_);
v___x_462_ = lean_box(0);
v_isShared_463_ = v_isSharedCheck_476_;
goto v_resetjp_461_;
}
v_resetjp_461_:
{
lean_object* v___x_465_; 
lean_inc(v_a_460_);
if (v_isShared_463_ == 0)
{
lean_ctor_set_tag(v___x_462_, 1);
v___x_465_ = v___x_462_;
goto v_reusejp_464_;
}
else
{
lean_object* v_reuseFailAlloc_475_; 
v_reuseFailAlloc_475_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_475_, 0, v_a_460_);
v___x_465_ = v_reuseFailAlloc_475_;
goto v_reusejp_464_;
}
v_reusejp_464_:
{
lean_object* v___x_466_; lean_object* v___x_468_; uint8_t v_isShared_469_; uint8_t v_isSharedCheck_473_; 
v___x_466_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___lam__0(v_a_443_, v___x_455_, v___x_465_);
lean_dec_ref(v___x_465_);
v_isSharedCheck_473_ = !lean_is_exclusive(v___x_466_);
if (v_isSharedCheck_473_ == 0)
{
lean_object* v_unused_474_; 
v_unused_474_ = lean_ctor_get(v___x_466_, 0);
lean_dec(v_unused_474_);
v___x_468_ = v___x_466_;
v_isShared_469_ = v_isSharedCheck_473_;
goto v_resetjp_467_;
}
else
{
lean_dec(v___x_466_);
v___x_468_ = lean_box(0);
v_isShared_469_ = v_isSharedCheck_473_;
goto v_resetjp_467_;
}
v_resetjp_467_:
{
lean_object* v___x_471_; 
if (v_isShared_469_ == 0)
{
lean_ctor_set(v___x_468_, 0, v_a_460_);
v___x_471_ = v___x_468_;
goto v_reusejp_470_;
}
else
{
lean_object* v_reuseFailAlloc_472_; 
v_reuseFailAlloc_472_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_472_, 0, v_a_460_);
v___x_471_ = v_reuseFailAlloc_472_;
goto v_reusejp_470_;
}
v_reusejp_470_:
{
return v___x_471_;
}
}
}
}
}
else
{
lean_object* v_a_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_481_; uint8_t v_isShared_482_; uint8_t v_isSharedCheck_486_; 
v_a_477_ = lean_ctor_get(v_r_459_, 0);
lean_inc(v_a_477_);
lean_dec_ref_known(v_r_459_, 1);
v___x_478_ = lean_box(0);
v___x_479_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___lam__0(v_a_443_, v___x_455_, v___x_478_);
v_isSharedCheck_486_ = !lean_is_exclusive(v___x_479_);
if (v_isSharedCheck_486_ == 0)
{
lean_object* v_unused_487_; 
v_unused_487_ = lean_ctor_get(v___x_479_, 0);
lean_dec(v_unused_487_);
v___x_481_ = v___x_479_;
v_isShared_482_ = v_isSharedCheck_486_;
goto v_resetjp_480_;
}
else
{
lean_dec(v___x_479_);
v___x_481_ = lean_box(0);
v_isShared_482_ = v_isSharedCheck_486_;
goto v_resetjp_480_;
}
v_resetjp_480_:
{
lean_object* v___x_484_; 
if (v_isShared_482_ == 0)
{
lean_ctor_set_tag(v___x_481_, 1);
lean_ctor_set(v___x_481_, 0, v_a_477_);
v___x_484_ = v___x_481_;
goto v_reusejp_483_;
}
else
{
lean_object* v_reuseFailAlloc_485_; 
v_reuseFailAlloc_485_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_485_, 0, v_a_477_);
v___x_484_ = v_reuseFailAlloc_485_;
goto v_reusejp_483_;
}
v_reusejp_483_:
{
return v___x_484_;
}
}
}
}
else
{
lean_object* v___x_488_; 
lean_inc(v_a_450_);
lean_inc_ref(v_a_449_);
lean_inc(v_a_448_);
lean_inc_ref(v_a_447_);
lean_inc(v_a_446_);
lean_inc_ref(v_a_445_);
lean_inc(v_a_444_);
lean_inc(v_a_443_);
v___x_488_ = lean_apply_9(v_x_442_, v_a_443_, v_a_444_, v_a_445_, v_a_446_, v_a_447_, v_a_448_, v_a_449_, v_a_450_, lean_box(0));
return v___x_488_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___boxed(lean_object* v_numLocalInstances_489_, lean_object* v_x_490_, lean_object* v_a_491_, lean_object* v_a_492_, lean_object* v_a_493_, lean_object* v_a_494_, lean_object* v_a_495_, lean_object* v_a_496_, lean_object* v_a_497_, lean_object* v_a_498_, lean_object* v_a_499_){
_start:
{
lean_object* v_res_500_; 
v_res_500_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg(v_numLocalInstances_489_, v_x_490_, v_a_491_, v_a_492_, v_a_493_, v_a_494_, v_a_495_, v_a_496_, v_a_497_, v_a_498_);
lean_dec(v_a_498_);
lean_dec_ref(v_a_497_);
lean_dec(v_a_496_);
lean_dec_ref(v_a_495_);
lean_dec(v_a_494_);
lean_dec_ref(v_a_493_);
lean_dec(v_a_492_);
lean_dec(v_a_491_);
lean_dec(v_numLocalInstances_489_);
return v_res_500_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder(lean_object* v_00_u03b1_501_, lean_object* v_numLocalInstances_502_, lean_object* v_x_503_, lean_object* v_a_504_, lean_object* v_a_505_, lean_object* v_a_506_, lean_object* v_a_507_, lean_object* v_a_508_, lean_object* v_a_509_, lean_object* v_a_510_, lean_object* v_a_511_){
_start:
{
lean_object* v___x_513_; 
v___x_513_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg(v_numLocalInstances_502_, v_x_503_, v_a_504_, v_a_505_, v_a_506_, v_a_507_, v_a_508_, v_a_509_, v_a_510_, v_a_511_);
return v___x_513_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___boxed(lean_object* v_00_u03b1_514_, lean_object* v_numLocalInstances_515_, lean_object* v_x_516_, lean_object* v_a_517_, lean_object* v_a_518_, lean_object* v_a_519_, lean_object* v_a_520_, lean_object* v_a_521_, lean_object* v_a_522_, lean_object* v_a_523_, lean_object* v_a_524_, lean_object* v_a_525_){
_start:
{
lean_object* v_res_526_; 
v_res_526_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder(v_00_u03b1_514_, v_numLocalInstances_515_, v_x_516_, v_a_517_, v_a_518_, v_a_519_, v_a_520_, v_a_521_, v_a_522_, v_a_523_, v_a_524_);
lean_dec(v_a_524_);
lean_dec_ref(v_a_523_);
lean_dec(v_a_522_);
lean_dec_ref(v_a_521_);
lean_dec(v_a_520_);
lean_dec_ref(v_a_519_);
lean_dec(v_a_518_);
lean_dec(v_a_517_);
lean_dec(v_numLocalInstances_515_);
return v_res_526_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16_spec__22___redArg(lean_object* v_x_527_, lean_object* v_x_528_){
_start:
{
if (!lean_is_scalar(v_x_528_))
{
lean_object* v_key_529_; lean_object* v_value_530_; lean_object* v_tail_531_; lean_object* v___x_533_; uint8_t v_isShared_534_; uint8_t v_isSharedCheck_554_; 
v_key_529_ = lean_ctor_get(v_x_528_, 0);
v_value_530_ = lean_ctor_get(v_x_528_, 1);
v_tail_531_ = lean_ctor_get(v_x_528_, 2);
v_isSharedCheck_554_ = !lean_is_exclusive(v_x_528_);
if (v_isSharedCheck_554_ == 0)
{
v___x_533_ = v_x_528_;
v_isShared_534_ = v_isSharedCheck_554_;
goto v_resetjp_532_;
}
else
{
lean_inc(v_tail_531_);
lean_inc(v_value_530_);
lean_inc(v_key_529_);
lean_dec(v_x_528_);
v___x_533_ = lean_box(0);
v_isShared_534_ = v_isSharedCheck_554_;
goto v_resetjp_532_;
}
v_resetjp_532_:
{
lean_object* v___x_535_; uint64_t v___x_536_; uint64_t v___x_537_; uint64_t v___x_538_; uint64_t v_fold_539_; uint64_t v___x_540_; uint64_t v___x_541_; uint64_t v___x_542_; size_t v___x_543_; size_t v___x_544_; size_t v___x_545_; size_t v___x_546_; size_t v___x_547_; lean_object* v___x_548_; lean_object* v___x_550_; 
v___x_535_ = lean_array_get_size(v_x_527_);
v___x_536_ = l_Lean_ExprStructEq_hash(v_key_529_);
v___x_537_ = 32ULL;
v___x_538_ = lean_uint64_shift_right(v___x_536_, v___x_537_);
v_fold_539_ = lean_uint64_xor(v___x_536_, v___x_538_);
v___x_540_ = 16ULL;
v___x_541_ = lean_uint64_shift_right(v_fold_539_, v___x_540_);
v___x_542_ = lean_uint64_xor(v_fold_539_, v___x_541_);
v___x_543_ = lean_uint64_to_usize(v___x_542_);
v___x_544_ = lean_usize_of_nat(v___x_535_);
v___x_545_ = ((size_t)1ULL);
v___x_546_ = lean_usize_sub(v___x_544_, v___x_545_);
v___x_547_ = lean_usize_land(v___x_543_, v___x_546_);
v___x_548_ = lean_array_uget_borrowed(v_x_527_, v___x_547_);
lean_inc(v___x_548_);
if (v_isShared_534_ == 0)
{
lean_ctor_set(v___x_533_, 2, v___x_548_);
v___x_550_ = v___x_533_;
goto v_reusejp_549_;
}
else
{
lean_object* v_reuseFailAlloc_553_; 
v_reuseFailAlloc_553_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_553_, 0, v_key_529_);
lean_ctor_set(v_reuseFailAlloc_553_, 1, v_value_530_);
lean_ctor_set(v_reuseFailAlloc_553_, 2, v___x_548_);
v___x_550_ = v_reuseFailAlloc_553_;
goto v_reusejp_549_;
}
v_reusejp_549_:
{
lean_object* v___x_551_; 
v___x_551_ = lean_array_uset(v_x_527_, v___x_547_, v___x_550_);
v_x_527_ = v___x_551_;
v_x_528_ = v_tail_531_;
goto _start;
}
}
}
else
{
return v_x_527_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16___redArg(lean_object* v_i_555_, lean_object* v_source_556_, lean_object* v_target_557_){
_start:
{
lean_object* v___x_558_; uint8_t v___x_559_; 
v___x_558_ = lean_array_get_size(v_source_556_);
v___x_559_ = lean_nat_dec_lt(v_i_555_, v___x_558_);
if (v___x_559_ == 0)
{
lean_dec_ref(v_source_556_);
lean_dec(v_i_555_);
return v_target_557_;
}
else
{
lean_object* v_xs_560_; lean_object* v_es_561_; lean_object* v___x_562_; lean_object* v_source_563_; lean_object* v_target_564_; lean_object* v___x_565_; lean_object* v___x_566_; 
v_xs_560_ = lean_ensure_exclusive_array(v_source_556_);
v_es_561_ = lean_array_fget_borrowed(v_xs_560_, v_i_555_);
v___x_562_ = lean_box(0);
v_source_563_ = lean_array_fset_exclusive_no_dec(v_xs_560_, v_i_555_, v___x_562_);
v_target_564_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16_spec__22___redArg(v_target_557_, v_es_561_);
v___x_565_ = lean_unsigned_to_nat(1u);
v___x_566_ = lean_nat_add(v_i_555_, v___x_565_);
lean_dec(v_i_555_);
v_i_555_ = v___x_566_;
v_source_556_ = v_source_563_;
v_target_557_ = v_target_564_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4___redArg(lean_object* v_data_568_){
_start:
{
lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v_nbuckets_571_; lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; 
v___x_569_ = lean_array_get_size(v_data_568_);
v___x_570_ = lean_unsigned_to_nat(2u);
v_nbuckets_571_ = lean_nat_mul(v___x_569_, v___x_570_);
v___x_572_ = lean_unsigned_to_nat(0u);
v___x_573_ = lean_box(0);
v___x_574_ = lean_mk_array(v_nbuckets_571_, v___x_573_);
v___x_575_ = lean_array_propagate_mark(v_data_568_, v___x_574_);
v___x_576_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16___redArg(v___x_572_, v_data_568_, v___x_575_);
return v___x_576_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__5___redArg(lean_object* v_a_577_, lean_object* v_b_578_, lean_object* v_x_579_){
_start:
{
if (!lean_is_scalar(v_x_579_))
{
lean_object* v_key_580_; lean_object* v_value_581_; lean_object* v_tail_582_; lean_object* v___x_584_; uint8_t v_isShared_585_; uint8_t v_isSharedCheck_594_; 
v_key_580_ = lean_ctor_get(v_x_579_, 0);
v_value_581_ = lean_ctor_get(v_x_579_, 1);
v_tail_582_ = lean_ctor_get(v_x_579_, 2);
v_isSharedCheck_594_ = !lean_is_exclusive(v_x_579_);
if (v_isSharedCheck_594_ == 0)
{
v___x_584_ = v_x_579_;
v_isShared_585_ = v_isSharedCheck_594_;
goto v_resetjp_583_;
}
else
{
lean_inc(v_tail_582_);
lean_inc(v_value_581_);
lean_inc(v_key_580_);
lean_dec(v_x_579_);
v___x_584_ = lean_box(0);
v_isShared_585_ = v_isSharedCheck_594_;
goto v_resetjp_583_;
}
v_resetjp_583_:
{
uint8_t v___x_586_; 
v___x_586_ = l_Lean_ExprStructEq_beq(v_key_580_, v_a_577_);
if (v___x_586_ == 0)
{
lean_object* v___x_587_; lean_object* v___x_589_; 
v___x_587_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__5___redArg(v_a_577_, v_b_578_, v_tail_582_);
if (v_isShared_585_ == 0)
{
lean_ctor_set(v___x_584_, 2, v___x_587_);
v___x_589_ = v___x_584_;
goto v_reusejp_588_;
}
else
{
lean_object* v_reuseFailAlloc_590_; 
v_reuseFailAlloc_590_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_590_, 0, v_key_580_);
lean_ctor_set(v_reuseFailAlloc_590_, 1, v_value_581_);
lean_ctor_set(v_reuseFailAlloc_590_, 2, v___x_587_);
v___x_589_ = v_reuseFailAlloc_590_;
goto v_reusejp_588_;
}
v_reusejp_588_:
{
return v___x_589_;
}
}
else
{
lean_object* v___x_592_; 
lean_dec(v_value_581_);
lean_dec(v_key_580_);
if (v_isShared_585_ == 0)
{
lean_ctor_set(v___x_584_, 1, v_b_578_);
lean_ctor_set(v___x_584_, 0, v_a_577_);
v___x_592_ = v___x_584_;
goto v_reusejp_591_;
}
else
{
lean_object* v_reuseFailAlloc_593_; 
v_reuseFailAlloc_593_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_593_, 0, v_a_577_);
lean_ctor_set(v_reuseFailAlloc_593_, 1, v_b_578_);
lean_ctor_set(v_reuseFailAlloc_593_, 2, v_tail_582_);
v___x_592_ = v_reuseFailAlloc_593_;
goto v_reusejp_591_;
}
v_reusejp_591_:
{
return v___x_592_;
}
}
}
}
else
{
lean_dec(v_b_578_);
lean_dec_ref(v_a_577_);
return v_x_579_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3___redArg(lean_object* v_a_595_, lean_object* v_x_596_){
_start:
{
if (!lean_is_scalar(v_x_596_))
{
lean_object* v_key_598_; lean_object* v_tail_599_; uint8_t v___x_600_; 
v_key_598_ = lean_ctor_get(v_x_596_, 0);
v_tail_599_ = lean_ctor_get(v_x_596_, 2);
v___x_600_ = l_Lean_ExprStructEq_beq(v_key_598_, v_a_595_);
if (v___x_600_ == 0)
{
v_x_596_ = v_tail_599_;
goto _start;
}
else
{
return v___x_600_;
}
}
else
{
uint8_t v___x_597_; 
v___x_597_ = 0;
return v___x_597_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3___redArg___boxed(lean_object* v_a_602_, lean_object* v_x_603_){
_start:
{
uint8_t v_res_604_; lean_object* v_r_605_; 
v_res_604_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3___redArg(v_a_602_, v_x_603_);
lean_dec(v_x_603_);
lean_dec_ref(v_a_602_);
v_r_605_ = lean_box(v_res_604_);
return v_r_605_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1___redArg(lean_object* v_m_606_, lean_object* v_a_607_, lean_object* v_b_608_){
_start:
{
lean_object* v_size_609_; lean_object* v_buckets_610_; lean_object* v___x_612_; uint8_t v_isShared_613_; uint8_t v_isSharedCheck_653_; 
v_size_609_ = lean_ctor_get(v_m_606_, 0);
v_buckets_610_ = lean_ctor_get(v_m_606_, 1);
v_isSharedCheck_653_ = !lean_is_exclusive(v_m_606_);
if (v_isSharedCheck_653_ == 0)
{
v___x_612_ = v_m_606_;
v_isShared_613_ = v_isSharedCheck_653_;
goto v_resetjp_611_;
}
else
{
lean_inc(v_buckets_610_);
lean_inc(v_size_609_);
lean_dec(v_m_606_);
v___x_612_ = lean_box(0);
v_isShared_613_ = v_isSharedCheck_653_;
goto v_resetjp_611_;
}
v_resetjp_611_:
{
lean_object* v___x_614_; uint64_t v___x_615_; uint64_t v___x_616_; uint64_t v___x_617_; uint64_t v_fold_618_; uint64_t v___x_619_; uint64_t v___x_620_; uint64_t v___x_621_; size_t v___x_622_; size_t v___x_623_; size_t v___x_624_; size_t v___x_625_; size_t v___x_626_; lean_object* v_bkt_627_; uint8_t v___x_628_; 
v___x_614_ = lean_array_get_size(v_buckets_610_);
v___x_615_ = l_Lean_ExprStructEq_hash(v_a_607_);
v___x_616_ = 32ULL;
v___x_617_ = lean_uint64_shift_right(v___x_615_, v___x_616_);
v_fold_618_ = lean_uint64_xor(v___x_615_, v___x_617_);
v___x_619_ = 16ULL;
v___x_620_ = lean_uint64_shift_right(v_fold_618_, v___x_619_);
v___x_621_ = lean_uint64_xor(v_fold_618_, v___x_620_);
v___x_622_ = lean_uint64_to_usize(v___x_621_);
v___x_623_ = lean_usize_of_nat(v___x_614_);
v___x_624_ = ((size_t)1ULL);
v___x_625_ = lean_usize_sub(v___x_623_, v___x_624_);
v___x_626_ = lean_usize_land(v___x_622_, v___x_625_);
v_bkt_627_ = lean_array_uget_borrowed(v_buckets_610_, v___x_626_);
v___x_628_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3___redArg(v_a_607_, v_bkt_627_);
if (v___x_628_ == 0)
{
lean_object* v___x_629_; lean_object* v_size_x27_630_; lean_object* v___x_631_; lean_object* v_buckets_x27_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; uint8_t v___x_638_; 
v___x_629_ = lean_unsigned_to_nat(1u);
v_size_x27_630_ = lean_nat_add(v_size_609_, v___x_629_);
lean_dec(v_size_609_);
lean_inc(v_bkt_627_);
v___x_631_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_631_, 0, v_a_607_);
lean_ctor_set(v___x_631_, 1, v_b_608_);
lean_ctor_set(v___x_631_, 2, v_bkt_627_);
v_buckets_x27_632_ = lean_array_uset(v_buckets_610_, v___x_626_, v___x_631_);
v___x_633_ = lean_unsigned_to_nat(4u);
v___x_634_ = lean_nat_mul(v_size_x27_630_, v___x_633_);
v___x_635_ = lean_unsigned_to_nat(3u);
v___x_636_ = lean_nat_div(v___x_634_, v___x_635_);
lean_dec(v___x_634_);
v___x_637_ = lean_array_get_size(v_buckets_x27_632_);
v___x_638_ = lean_nat_dec_le(v___x_636_, v___x_637_);
lean_dec(v___x_636_);
if (v___x_638_ == 0)
{
lean_object* v_val_639_; lean_object* v___x_641_; 
v_val_639_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4___redArg(v_buckets_x27_632_);
if (v_isShared_613_ == 0)
{
lean_ctor_set(v___x_612_, 1, v_val_639_);
lean_ctor_set(v___x_612_, 0, v_size_x27_630_);
v___x_641_ = v___x_612_;
goto v_reusejp_640_;
}
else
{
lean_object* v_reuseFailAlloc_642_; 
v_reuseFailAlloc_642_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_642_, 0, v_size_x27_630_);
lean_ctor_set(v_reuseFailAlloc_642_, 1, v_val_639_);
v___x_641_ = v_reuseFailAlloc_642_;
goto v_reusejp_640_;
}
v_reusejp_640_:
{
return v___x_641_;
}
}
else
{
lean_object* v___x_644_; 
if (v_isShared_613_ == 0)
{
lean_ctor_set(v___x_612_, 1, v_buckets_x27_632_);
lean_ctor_set(v___x_612_, 0, v_size_x27_630_);
v___x_644_ = v___x_612_;
goto v_reusejp_643_;
}
else
{
lean_object* v_reuseFailAlloc_645_; 
v_reuseFailAlloc_645_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_645_, 0, v_size_x27_630_);
lean_ctor_set(v_reuseFailAlloc_645_, 1, v_buckets_x27_632_);
v___x_644_ = v_reuseFailAlloc_645_;
goto v_reusejp_643_;
}
v_reusejp_643_:
{
return v___x_644_;
}
}
}
else
{
lean_object* v___x_646_; lean_object* v_buckets_x27_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_651_; 
lean_inc(v_bkt_627_);
v___x_646_ = lean_box(0);
v_buckets_x27_647_ = lean_array_uset(v_buckets_610_, v___x_626_, v___x_646_);
v___x_648_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__5___redArg(v_a_607_, v_b_608_, v_bkt_627_);
v___x_649_ = lean_array_uset(v_buckets_x27_647_, v___x_626_, v___x_648_);
if (v_isShared_613_ == 0)
{
lean_ctor_set(v___x_612_, 1, v___x_649_);
v___x_651_ = v___x_612_;
goto v_reusejp_650_;
}
else
{
lean_object* v_reuseFailAlloc_652_; 
v_reuseFailAlloc_652_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_652_, 0, v_size_609_);
lean_ctor_set(v_reuseFailAlloc_652_, 1, v___x_649_);
v___x_651_ = v_reuseFailAlloc_652_;
goto v_reusejp_650_;
}
v_reusejp_650_:
{
return v___x_651_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1___redArg(lean_object* v_a_654_, lean_object* v_x_655_){
_start:
{
if (!lean_is_scalar(v_x_655_))
{
lean_object* v_key_657_; lean_object* v_value_658_; lean_object* v_tail_659_; uint8_t v___x_660_; 
v_key_657_ = lean_ctor_get(v_x_655_, 0);
v_value_658_ = lean_ctor_get(v_x_655_, 1);
v_tail_659_ = lean_ctor_get(v_x_655_, 2);
v___x_660_ = l_Lean_ExprStructEq_beq(v_key_657_, v_a_654_);
if (v___x_660_ == 0)
{
v_x_655_ = v_tail_659_;
goto _start;
}
else
{
lean_object* v___x_662_; 
lean_inc(v_value_658_);
v___x_662_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_662_, 0, v_value_658_);
return v___x_662_;
}
}
else
{
lean_object* v___x_656_; 
v___x_656_ = lean_box(0);
return v___x_656_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1___redArg___boxed(lean_object* v_a_663_, lean_object* v_x_664_){
_start:
{
lean_object* v_res_665_; 
v_res_665_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1___redArg(v_a_663_, v_x_664_);
lean_dec(v_x_664_);
lean_dec_ref(v_a_663_);
return v_res_665_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0___redArg(lean_object* v_m_666_, lean_object* v_a_667_){
_start:
{
lean_object* v_buckets_668_; lean_object* v___x_669_; uint64_t v___x_670_; uint64_t v___x_671_; uint64_t v___x_672_; uint64_t v_fold_673_; uint64_t v___x_674_; uint64_t v___x_675_; uint64_t v___x_676_; size_t v___x_677_; size_t v___x_678_; size_t v___x_679_; size_t v___x_680_; size_t v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; 
v_buckets_668_ = lean_ctor_get(v_m_666_, 1);
v___x_669_ = lean_array_get_size(v_buckets_668_);
v___x_670_ = l_Lean_ExprStructEq_hash(v_a_667_);
v___x_671_ = 32ULL;
v___x_672_ = lean_uint64_shift_right(v___x_670_, v___x_671_);
v_fold_673_ = lean_uint64_xor(v___x_670_, v___x_672_);
v___x_674_ = 16ULL;
v___x_675_ = lean_uint64_shift_right(v_fold_673_, v___x_674_);
v___x_676_ = lean_uint64_xor(v_fold_673_, v___x_675_);
v___x_677_ = lean_uint64_to_usize(v___x_676_);
v___x_678_ = lean_usize_of_nat(v___x_669_);
v___x_679_ = ((size_t)1ULL);
v___x_680_ = lean_usize_sub(v___x_678_, v___x_679_);
v___x_681_ = lean_usize_land(v___x_677_, v___x_680_);
v___x_682_ = lean_array_uget_borrowed(v_buckets_668_, v___x_681_);
v___x_683_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1___redArg(v_a_667_, v___x_682_);
return v___x_683_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0___redArg___boxed(lean_object* v_m_684_, lean_object* v_a_685_){
_start:
{
lean_object* v_res_686_; 
v_res_686_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0___redArg(v_m_684_, v_a_685_);
lean_dec_ref(v_a_685_);
lean_dec_ref(v_m_684_);
return v_res_686_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___redArg(lean_object* v_xs_687_, lean_object* v_ys_688_, lean_object* v_x_689_){
_start:
{
lean_object* v_zero_690_; uint8_t v_isZero_691_; 
v_zero_690_ = lean_unsigned_to_nat(0u);
v_isZero_691_ = lean_nat_dec_eq(v_x_689_, v_zero_690_);
if (v_isZero_691_ == 1)
{
lean_dec(v_x_689_);
return v_isZero_691_;
}
else
{
lean_object* v_one_692_; lean_object* v_n_693_; lean_object* v___x_694_; lean_object* v___x_695_; uint8_t v___x_696_; 
v_one_692_ = lean_unsigned_to_nat(1u);
v_n_693_ = lean_nat_sub(v_x_689_, v_one_692_);
lean_dec(v_x_689_);
v___x_694_ = lean_array_fget_borrowed(v_xs_687_, v_n_693_);
v___x_695_ = lean_array_fget_borrowed(v_ys_688_, v_n_693_);
v___x_696_ = lean_expr_eqv(v___x_694_, v___x_695_);
if (v___x_696_ == 0)
{
lean_dec(v_n_693_);
return v___x_696_;
}
else
{
v_x_689_ = v_n_693_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___redArg___boxed(lean_object* v_xs_698_, lean_object* v_ys_699_, lean_object* v_x_700_){
_start:
{
uint8_t v_res_701_; lean_object* v_r_702_; 
v_res_701_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___redArg(v_xs_698_, v_ys_699_, v_x_700_);
lean_dec_ref(v_ys_699_);
lean_dec_ref(v_xs_698_);
v_r_702_ = lean_box(v_res_701_);
return v_r_702_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__8(lean_object* v_as_703_, size_t v_i_704_, size_t v_stop_705_){
_start:
{
uint8_t v___x_706_; 
v___x_706_ = lean_usize_dec_eq(v_i_704_, v_stop_705_);
if (v___x_706_ == 0)
{
lean_object* v___x_707_; uint8_t v___x_708_; 
v___x_707_ = lean_array_uget_borrowed(v_as_703_, v_i_704_);
v___x_708_ = l_Lean_Meta_Simp_Guarded_couldBeInstanceParam(v___x_707_);
if (v___x_708_ == 0)
{
size_t v___x_709_; size_t v___x_710_; 
v___x_709_ = ((size_t)1ULL);
v___x_710_ = lean_usize_add(v_i_704_, v___x_709_);
v_i_704_ = v___x_710_;
goto _start;
}
else
{
return v___x_708_;
}
}
else
{
uint8_t v___x_712_; 
v___x_712_ = 0;
return v___x_712_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__8___boxed(lean_object* v_as_713_, lean_object* v_i_714_, lean_object* v_stop_715_){
_start:
{
size_t v_i_boxed_716_; size_t v_stop_boxed_717_; uint8_t v_res_718_; lean_object* v_r_719_; 
v_i_boxed_716_ = lean_unbox_usize(v_i_714_);
lean_dec(v_i_714_);
v_stop_boxed_717_ = lean_unbox_usize(v_stop_715_);
lean_dec(v_stop_715_);
v_res_718_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__8(v_as_713_, v_i_boxed_716_, v_stop_boxed_717_);
lean_dec_ref(v_as_713_);
v_r_719_ = lean_box(v_res_718_);
return v_r_719_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp___lam__0(lean_object* v___x_720_, lean_object* v_infos_721_){
_start:
{
lean_object* v___x_722_; uint8_t v___x_723_; 
v___x_722_ = lean_array_get_size(v_infos_721_);
v___x_723_ = lean_nat_dec_lt(v___x_722_, v___x_720_);
if (v___x_723_ == 0)
{
lean_object* v___x_724_; uint8_t v___x_725_; 
v___x_724_ = lean_unsigned_to_nat(0u);
v___x_725_ = lean_nat_dec_lt(v___x_724_, v___x_722_);
if (v___x_725_ == 0)
{
return v___x_725_;
}
else
{
if (v___x_725_ == 0)
{
return v___x_725_;
}
else
{
size_t v___x_726_; size_t v___x_727_; uint8_t v___x_728_; 
v___x_726_ = ((size_t)0ULL);
v___x_727_ = lean_usize_of_nat(v___x_722_);
v___x_728_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__8(v_infos_721_, v___x_726_, v___x_727_);
return v___x_728_;
}
}
}
else
{
return v___x_723_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp___lam__0___boxed(lean_object* v___x_729_, lean_object* v_infos_730_){
_start:
{
uint8_t v_res_731_; lean_object* v_r_732_; 
v_res_731_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp___lam__0(v___x_729_, v_infos_730_);
lean_dec_ref(v_infos_730_);
lean_dec(v___x_729_);
v_r_732_ = lean_box(v_res_731_);
return v_r_732_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren_spec__5(lean_object* v_msg_733_){
_start:
{
lean_object* v___x_734_; lean_object* v___x_735_; 
v___x_734_ = l_Lean_instInhabitedExpr;
v___x_735_ = lean_panic_fn_borrowed(v___x_734_, v_msg_733_);
return v___x_735_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__3(void){
_start:
{
lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; 
v___x_739_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__2));
v___x_740_ = lean_unsigned_to_nat(27u);
v___x_741_ = lean_unsigned_to_nat(2085u);
v___x_742_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__1));
v___x_743_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__0));
v___x_744_ = l_mkPanicMessageWithDecl(v___x_743_, v___x_742_, v___x_741_, v___x_740_, v___x_739_);
return v___x_744_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0(lean_object* v_w_745_, lean_object* v_fvars_746_, lean_object* v_eInst_747_, lean_object* v_t_748_, lean_object* v_v_749_, lean_object* v___y_750_, lean_object* v___y_751_, lean_object* v___y_752_, lean_object* v___y_753_){
_start:
{
lean_object* v___y_756_; 
if (lean_ptr_tag(v_eInst_747_) == 8)
{
lean_object* v_declName_761_; lean_object* v_type_762_; lean_object* v_value_763_; lean_object* v_body_764_; uint8_t v_nondep_765_; lean_object* v___x_766_; size_t v___x_767_; size_t v___x_768_; uint8_t v___x_769_; 
v_declName_761_ = lean_ctor_get(v_eInst_747_, 0);
v_type_762_ = lean_ctor_get(v_eInst_747_, 1);
v_value_763_ = lean_ctor_get(v_eInst_747_, 2);
v_body_764_ = lean_ctor_get(v_eInst_747_, 3);
v_nondep_765_ = lean_ctor_get_uint8(v_eInst_747_, sizeof(void*)*4 + 8);
v___x_766_ = l_Lean_Expr_letBody_x21(v_eInst_747_);
v___x_767_ = lean_ptr_addr(v_type_762_);
v___x_768_ = lean_ptr_addr(v_t_748_);
v___x_769_ = lean_usize_dec_eq(v___x_767_, v___x_768_);
if (v___x_769_ == 0)
{
lean_object* v___x_770_; 
lean_inc(v_declName_761_);
lean_dec_ref_known(v_eInst_747_, 4);
v___x_770_ = l_Lean_Expr_letE___override(v_declName_761_, v_t_748_, v_v_749_, v___x_766_, v_nondep_765_);
v___y_756_ = v___x_770_;
goto v___jp_755_;
}
else
{
size_t v___x_771_; size_t v___x_772_; uint8_t v___x_773_; 
v___x_771_ = lean_ptr_addr(v_value_763_);
v___x_772_ = lean_ptr_addr(v_v_749_);
v___x_773_ = lean_usize_dec_eq(v___x_771_, v___x_772_);
if (v___x_773_ == 0)
{
lean_object* v___x_774_; 
lean_inc(v_declName_761_);
lean_dec_ref_known(v_eInst_747_, 4);
v___x_774_ = l_Lean_Expr_letE___override(v_declName_761_, v_t_748_, v_v_749_, v___x_766_, v_nondep_765_);
v___y_756_ = v___x_774_;
goto v___jp_755_;
}
else
{
size_t v___x_775_; size_t v___x_776_; uint8_t v___x_777_; 
v___x_775_ = lean_ptr_addr(v_body_764_);
v___x_776_ = lean_ptr_addr(v___x_766_);
v___x_777_ = lean_usize_dec_eq(v___x_775_, v___x_776_);
if (v___x_777_ == 0)
{
lean_object* v___x_778_; 
lean_inc(v_declName_761_);
lean_dec_ref_known(v_eInst_747_, 4);
v___x_778_ = l_Lean_Expr_letE___override(v_declName_761_, v_t_748_, v_v_749_, v___x_766_, v_nondep_765_);
v___y_756_ = v___x_778_;
goto v___jp_755_;
}
else
{
lean_dec_ref(v___x_766_);
lean_dec_ref(v_v_749_);
lean_dec_ref(v_t_748_);
v___y_756_ = v_eInst_747_;
goto v___jp_755_;
}
}
}
}
else
{
lean_object* v___x_779_; lean_object* v___x_780_; 
lean_dec_ref(v_v_749_);
lean_dec_ref(v_t_748_);
lean_dec_ref(v_eInst_747_);
v___x_779_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__3, &l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__3);
v___x_780_ = l_panic___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren_spec__5(v___x_779_);
v___y_756_ = v___x_780_;
goto v___jp_755_;
}
v___jp_755_:
{
uint8_t v_usedLetOnly_757_; uint8_t v___x_758_; uint8_t v___x_759_; lean_object* v___x_760_; 
v_usedLetOnly_757_ = lean_ctor_get_uint8(v_w_745_, sizeof(void*)*2);
v___x_758_ = 0;
v___x_759_ = 1;
v___x_760_ = l_Lean_Meta_mkLetFVars(v_fvars_746_, v___y_756_, v_usedLetOnly_757_, v___x_758_, v___x_759_, v___y_750_, v___y_751_, v___y_752_, v___y_753_);
return v___x_760_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___boxed(lean_object* v_w_781_, lean_object* v_fvars_782_, lean_object* v_eInst_783_, lean_object* v_t_784_, lean_object* v_v_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_){
_start:
{
lean_object* v_res_791_; 
v_res_791_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0(v_w_781_, v_fvars_782_, v_eInst_783_, v_t_784_, v_v_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_);
lean_dec(v___y_789_);
lean_dec_ref(v___y_788_);
lean_dec(v___y_787_);
lean_dec_ref(v___y_786_);
lean_dec_ref(v_fvars_782_);
lean_dec_ref(v_w_781_);
return v_res_791_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__2(lean_object* v_rebuild_792_, lean_object* v_a_793_, lean_object* v_v_794_, lean_object* v___y_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_){
_start:
{
lean_object* v___x_800_; 
lean_inc(v___y_798_);
lean_inc_ref(v___y_797_);
lean_inc(v___y_796_);
lean_inc_ref(v___y_795_);
v___x_800_ = lean_apply_7(v_rebuild_792_, v_a_793_, v_v_794_, v___y_795_, v___y_796_, v___y_797_, v___y_798_, lean_box(0));
return v___x_800_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__2___boxed(lean_object* v_rebuild_801_, lean_object* v_a_802_, lean_object* v_v_803_, lean_object* v___y_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_){
_start:
{
lean_object* v_res_809_; 
v_res_809_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__2(v_rebuild_801_, v_a_802_, v_v_803_, v___y_804_, v___y_805_, v___y_806_, v___y_807_);
lean_dec(v___y_807_);
lean_dec_ref(v___y_806_);
lean_dec(v___y_805_);
lean_dec_ref(v___y_804_);
return v_res_809_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__1(lean_object* v_rebuild_810_, lean_object* v_v_811_, lean_object* v_t_812_, lean_object* v___y_813_, lean_object* v___y_814_, lean_object* v___y_815_, lean_object* v___y_816_){
_start:
{
lean_object* v___x_818_; 
lean_inc(v___y_816_);
lean_inc_ref(v___y_815_);
lean_inc(v___y_814_);
lean_inc_ref(v___y_813_);
v___x_818_ = lean_apply_7(v_rebuild_810_, v_t_812_, v_v_811_, v___y_813_, v___y_814_, v___y_815_, v___y_816_, lean_box(0));
return v___x_818_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__1___boxed(lean_object* v_rebuild_819_, lean_object* v_v_820_, lean_object* v_t_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_){
_start:
{
lean_object* v_res_827_; 
v_res_827_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__1(v_rebuild_819_, v_v_820_, v_t_821_, v___y_822_, v___y_823_, v___y_824_, v___y_825_);
lean_dec(v___y_825_);
lean_dec_ref(v___y_824_);
lean_dec(v___y_823_);
lean_dec_ref(v___y_822_);
return v_res_827_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__4(lean_object* v_w_828_, lean_object* v_fvars_829_, lean_object* v_b_830_, lean_object* v___y_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_){
_start:
{
uint8_t v_usedLetOnly_836_; uint8_t v___x_837_; uint8_t v___x_838_; lean_object* v___x_839_; 
v_usedLetOnly_836_ = lean_ctor_get_uint8(v_w_828_, sizeof(void*)*2);
v___x_837_ = 0;
v___x_838_ = 1;
v___x_839_ = l_Lean_Meta_mkLetFVars(v_fvars_829_, v_b_830_, v_usedLetOnly_836_, v___x_837_, v___x_838_, v___y_831_, v___y_832_, v___y_833_, v___y_834_);
return v___x_839_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__4___boxed(lean_object* v_w_840_, lean_object* v_fvars_841_, lean_object* v_b_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_, lean_object* v___y_846_, lean_object* v___y_847_){
_start:
{
lean_object* v_res_848_; 
v_res_848_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__4(v_w_840_, v_fvars_841_, v_b_842_, v___y_843_, v___y_844_, v___y_845_, v___y_846_);
lean_dec(v___y_846_);
lean_dec_ref(v___y_845_);
lean_dec(v___y_844_);
lean_dec_ref(v___y_843_);
lean_dec_ref(v_fvars_841_);
lean_dec_ref(v_w_840_);
return v_res_848_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg___lam__0(lean_object* v_k_849_, lean_object* v___y_850_, lean_object* v___y_851_, lean_object* v___y_852_, lean_object* v___y_853_, lean_object* v_b_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_){
_start:
{
lean_object* v___x_860_; 
lean_inc(v___y_858_);
lean_inc_ref(v___y_857_);
lean_inc(v___y_856_);
lean_inc_ref(v___y_855_);
lean_inc(v___y_853_);
lean_inc_ref(v___y_852_);
lean_inc(v___y_851_);
lean_inc(v___y_850_);
v___x_860_ = lean_apply_10(v_k_849_, v_b_854_, v___y_850_, v___y_851_, v___y_852_, v___y_853_, v___y_855_, v___y_856_, v___y_857_, v___y_858_, lean_box(0));
return v___x_860_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg___lam__0___boxed(lean_object* v_k_861_, lean_object* v___y_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_, lean_object* v_b_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_){
_start:
{
lean_object* v_res_872_; 
v_res_872_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg___lam__0(v_k_861_, v___y_862_, v___y_863_, v___y_864_, v___y_865_, v_b_866_, v___y_867_, v___y_868_, v___y_869_, v___y_870_);
lean_dec(v___y_870_);
lean_dec_ref(v___y_869_);
lean_dec(v___y_868_);
lean_dec_ref(v___y_867_);
lean_dec(v___y_865_);
lean_dec_ref(v___y_864_);
lean_dec(v___y_863_);
lean_dec(v___y_862_);
return v_res_872_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg(lean_object* v_name_873_, lean_object* v_type_874_, lean_object* v_val_875_, lean_object* v_k_876_, uint8_t v_nondep_877_, uint8_t v_kind_878_, lean_object* v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_, lean_object* v___y_886_){
_start:
{
lean_object* v___f_888_; lean_object* v___x_889_; 
lean_inc(v___y_882_);
lean_inc_ref(v___y_881_);
lean_inc(v___y_880_);
lean_inc(v___y_879_);
v___f_888_ = lean_alloc_closure((void*)(l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg___lam__0___boxed), 11, 5);
lean_closure_set(v___f_888_, 0, v_k_876_);
lean_closure_set(v___f_888_, 1, v___y_879_);
lean_closure_set(v___f_888_, 2, v___y_880_);
lean_closure_set(v___f_888_, 3, v___y_881_);
lean_closure_set(v___f_888_, 4, v___y_882_);
v___x_889_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_873_, v_type_874_, v_val_875_, v___f_888_, v_nondep_877_, v_kind_878_, v___y_883_, v___y_884_, v___y_885_, v___y_886_);
if (lean_ptr_tag(v___x_889_) == 0)
{
return v___x_889_;
}
else
{
lean_object* v_a_890_; lean_object* v___x_892_; uint8_t v_isShared_893_; uint8_t v_isSharedCheck_897_; 
v_a_890_ = lean_ctor_get(v___x_889_, 0);
v_isSharedCheck_897_ = !lean_is_exclusive(v___x_889_);
if (v_isSharedCheck_897_ == 0)
{
v___x_892_ = v___x_889_;
v_isShared_893_ = v_isSharedCheck_897_;
goto v_resetjp_891_;
}
else
{
lean_inc(v_a_890_);
lean_dec(v___x_889_);
v___x_892_ = lean_box(0);
v_isShared_893_ = v_isSharedCheck_897_;
goto v_resetjp_891_;
}
v_resetjp_891_:
{
lean_object* v___x_895_; 
if (v_isShared_893_ == 0)
{
v___x_895_ = v___x_892_;
goto v_reusejp_894_;
}
else
{
lean_object* v_reuseFailAlloc_896_; 
v_reuseFailAlloc_896_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_896_, 0, v_a_890_);
v___x_895_ = v_reuseFailAlloc_896_;
goto v_reusejp_894_;
}
v_reusejp_894_:
{
return v___x_895_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg___boxed(lean_object* v_name_898_, lean_object* v_type_899_, lean_object* v_val_900_, lean_object* v_k_901_, lean_object* v_nondep_902_, lean_object* v_kind_903_, lean_object* v___y_904_, lean_object* v___y_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_){
_start:
{
uint8_t v_nondep_boxed_913_; uint8_t v_kind_boxed_914_; lean_object* v_res_915_; 
v_nondep_boxed_913_ = lean_unbox(v_nondep_902_);
v_kind_boxed_914_ = lean_unbox(v_kind_903_);
v_res_915_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg(v_name_898_, v_type_899_, v_val_900_, v_k_901_, v_nondep_boxed_913_, v_kind_boxed_914_, v___y_904_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_);
lean_dec(v___y_911_);
lean_dec_ref(v___y_910_);
lean_dec(v___y_909_);
lean_dec_ref(v___y_908_);
lean_dec(v___y_907_);
lean_dec_ref(v___y_906_);
lean_dec(v___y_905_);
lean_dec(v___y_904_);
return v_res_915_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__0(lean_object* v_expr_916_, lean_object* v_data_917_, lean_object* v_e_918_, lean_object* v_b_919_, lean_object* v___y_920_, lean_object* v___y_921_, lean_object* v___y_922_, lean_object* v___y_923_){
_start:
{
size_t v___x_925_; size_t v___x_926_; uint8_t v___x_927_; 
v___x_925_ = lean_ptr_addr(v_expr_916_);
v___x_926_ = lean_ptr_addr(v_b_919_);
v___x_927_ = lean_usize_dec_eq(v___x_925_, v___x_926_);
if (v___x_927_ == 0)
{
lean_object* v___x_928_; lean_object* v___x_929_; 
lean_dec_ref(v_e_918_);
v___x_928_ = l_Lean_Expr_mdata___override(v_data_917_, v_b_919_);
v___x_929_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_929_, 0, v___x_928_);
return v___x_929_;
}
else
{
lean_object* v___x_930_; 
lean_dec_ref(v_b_919_);
lean_dec(v_data_917_);
v___x_930_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_930_, 0, v_e_918_);
return v___x_930_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__0___boxed(lean_object* v_expr_931_, lean_object* v_data_932_, lean_object* v_e_933_, lean_object* v_b_934_, lean_object* v___y_935_, lean_object* v___y_936_, lean_object* v___y_937_, lean_object* v___y_938_, lean_object* v___y_939_){
_start:
{
lean_object* v_res_940_; 
v_res_940_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__0(v_expr_931_, v_data_932_, v_e_933_, v_b_934_, v___y_935_, v___y_936_, v___y_937_, v___y_938_);
lean_dec(v___y_938_);
lean_dec_ref(v___y_937_);
lean_dec(v___y_936_);
lean_dec_ref(v___y_935_);
lean_dec_ref(v_expr_931_);
return v_res_940_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__2(void){
_start:
{
lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; 
v___x_943_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__1));
v___x_944_ = lean_unsigned_to_nat(20u);
v___x_945_ = lean_unsigned_to_nat(2063u);
v___x_946_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__0));
v___x_947_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__0));
v___x_948_ = l_mkPanicMessageWithDecl(v___x_947_, v___x_946_, v___x_945_, v___x_944_, v___x_943_);
return v___x_948_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0(lean_object* v_fvars_949_, lean_object* v_eInst_950_, lean_object* v_d_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_){
_start:
{
lean_object* v___y_958_; 
if (lean_ptr_tag(v_eInst_950_) == 6)
{
lean_object* v_binderName_963_; lean_object* v_binderType_964_; lean_object* v_body_965_; uint8_t v_binderInfo_966_; lean_object* v___x_967_; size_t v___x_968_; size_t v___x_969_; uint8_t v___x_970_; 
v_binderName_963_ = lean_ctor_get(v_eInst_950_, 0);
v_binderType_964_ = lean_ctor_get(v_eInst_950_, 1);
v_body_965_ = lean_ctor_get(v_eInst_950_, 2);
v_binderInfo_966_ = lean_ctor_get_uint8(v_eInst_950_, sizeof(void*)*3 + 8);
v___x_967_ = l_Lean_Expr_bindingBody_x21(v_eInst_950_);
v___x_968_ = lean_ptr_addr(v_binderType_964_);
v___x_969_ = lean_ptr_addr(v_d_951_);
v___x_970_ = lean_usize_dec_eq(v___x_968_, v___x_969_);
if (v___x_970_ == 0)
{
lean_object* v___x_971_; 
lean_inc(v_binderName_963_);
lean_dec_ref_known(v_eInst_950_, 3);
v___x_971_ = l_Lean_Expr_lam___override(v_binderName_963_, v_d_951_, v___x_967_, v_binderInfo_966_);
v___y_958_ = v___x_971_;
goto v___jp_957_;
}
else
{
size_t v___x_972_; size_t v___x_973_; uint8_t v___x_974_; 
v___x_972_ = lean_ptr_addr(v_body_965_);
v___x_973_ = lean_ptr_addr(v___x_967_);
v___x_974_ = lean_usize_dec_eq(v___x_972_, v___x_973_);
if (v___x_974_ == 0)
{
lean_object* v___x_975_; 
lean_inc(v_binderName_963_);
lean_dec_ref_known(v_eInst_950_, 3);
v___x_975_ = l_Lean_Expr_lam___override(v_binderName_963_, v_d_951_, v___x_967_, v_binderInfo_966_);
v___y_958_ = v___x_975_;
goto v___jp_957_;
}
else
{
uint8_t v___x_976_; 
v___x_976_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_966_, v_binderInfo_966_);
if (v___x_976_ == 0)
{
lean_object* v___x_977_; 
lean_inc(v_binderName_963_);
lean_dec_ref_known(v_eInst_950_, 3);
v___x_977_ = l_Lean_Expr_lam___override(v_binderName_963_, v_d_951_, v___x_967_, v_binderInfo_966_);
v___y_958_ = v___x_977_;
goto v___jp_957_;
}
else
{
lean_dec_ref(v___x_967_);
lean_dec_ref(v_d_951_);
v___y_958_ = v_eInst_950_;
goto v___jp_957_;
}
}
}
}
else
{
lean_object* v___x_978_; lean_object* v___x_979_; 
lean_dec_ref(v_d_951_);
lean_dec_ref(v_eInst_950_);
v___x_978_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__2, &l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__2_once, _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__2);
v___x_979_ = l_panic___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren_spec__5(v___x_978_);
v___y_958_ = v___x_979_;
goto v___jp_957_;
}
v___jp_957_:
{
uint8_t v___x_959_; uint8_t v___x_960_; uint8_t v___x_961_; lean_object* v___x_962_; 
v___x_959_ = 0;
v___x_960_ = 1;
v___x_961_ = 1;
v___x_962_ = l_Lean_Meta_mkLambdaFVars(v_fvars_949_, v___y_958_, v___x_959_, v___x_960_, v___x_959_, v___x_960_, v___x_961_, v___y_952_, v___y_953_, v___y_954_, v___y_955_);
return v___x_962_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___boxed(lean_object* v_fvars_980_, lean_object* v_eInst_981_, lean_object* v_d_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_){
_start:
{
lean_object* v_res_988_; 
v_res_988_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0(v_fvars_980_, v_eInst_981_, v_d_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_);
lean_dec(v___y_986_);
lean_dec_ref(v___y_985_);
lean_dec(v___y_984_);
lean_dec_ref(v___y_983_);
lean_dec_ref(v_fvars_980_);
return v_res_988_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17___redArg(lean_object* v_name_989_, uint8_t v_bi_990_, lean_object* v_type_991_, lean_object* v_k_992_, uint8_t v_kind_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_, lean_object* v___y_1001_){
_start:
{
lean_object* v___f_1003_; lean_object* v___x_1004_; 
lean_inc(v___y_997_);
lean_inc_ref(v___y_996_);
lean_inc(v___y_995_);
lean_inc(v___y_994_);
v___f_1003_ = lean_alloc_closure((void*)(l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg___lam__0___boxed), 11, 5);
lean_closure_set(v___f_1003_, 0, v_k_992_);
lean_closure_set(v___f_1003_, 1, v___y_994_);
lean_closure_set(v___f_1003_, 2, v___y_995_);
lean_closure_set(v___f_1003_, 3, v___y_996_);
lean_closure_set(v___f_1003_, 4, v___y_997_);
v___x_1004_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_989_, v_bi_990_, v_type_991_, v___f_1003_, v_kind_993_, v___y_998_, v___y_999_, v___y_1000_, v___y_1001_);
if (lean_ptr_tag(v___x_1004_) == 0)
{
return v___x_1004_;
}
else
{
lean_object* v_a_1005_; lean_object* v___x_1007_; uint8_t v_isShared_1008_; uint8_t v_isSharedCheck_1012_; 
v_a_1005_ = lean_ctor_get(v___x_1004_, 0);
v_isSharedCheck_1012_ = !lean_is_exclusive(v___x_1004_);
if (v_isSharedCheck_1012_ == 0)
{
v___x_1007_ = v___x_1004_;
v_isShared_1008_ = v_isSharedCheck_1012_;
goto v_resetjp_1006_;
}
else
{
lean_inc(v_a_1005_);
lean_dec(v___x_1004_);
v___x_1007_ = lean_box(0);
v_isShared_1008_ = v_isSharedCheck_1012_;
goto v_resetjp_1006_;
}
v_resetjp_1006_:
{
lean_object* v___x_1010_; 
if (v_isShared_1008_ == 0)
{
v___x_1010_ = v___x_1007_;
goto v_reusejp_1009_;
}
else
{
lean_object* v_reuseFailAlloc_1011_; 
v_reuseFailAlloc_1011_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1011_, 0, v_a_1005_);
v___x_1010_ = v_reuseFailAlloc_1011_;
goto v_reusejp_1009_;
}
v_reusejp_1009_:
{
return v___x_1010_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17___redArg___boxed(lean_object* v_name_1013_, lean_object* v_bi_1014_, lean_object* v_type_1015_, lean_object* v_k_1016_, lean_object* v_kind_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_){
_start:
{
uint8_t v_bi_boxed_1027_; uint8_t v_kind_boxed_1028_; lean_object* v_res_1029_; 
v_bi_boxed_1027_ = lean_unbox(v_bi_1014_);
v_kind_boxed_1028_ = lean_unbox(v_kind_1017_);
v_res_1029_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17___redArg(v_name_1013_, v_bi_boxed_1027_, v_type_1015_, v_k_1016_, v_kind_boxed_1028_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_, v___y_1022_, v___y_1023_, v___y_1024_, v___y_1025_);
lean_dec(v___y_1025_);
lean_dec_ref(v___y_1024_);
lean_dec(v___y_1023_);
lean_dec_ref(v___y_1022_);
lean_dec(v___y_1021_);
lean_dec_ref(v___y_1020_);
lean_dec(v___y_1019_);
lean_dec(v___y_1018_);
return v_res_1029_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__2(lean_object* v_w_1030_, lean_object* v_fvars_1031_, lean_object* v_b_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_){
_start:
{
uint8_t v_usedLetOnly_1038_; uint8_t v___x_1039_; uint8_t v___x_1040_; uint8_t v___x_1041_; lean_object* v___x_1042_; 
v_usedLetOnly_1038_ = lean_ctor_get_uint8(v_w_1030_, sizeof(void*)*2);
v___x_1039_ = 0;
v___x_1040_ = 1;
v___x_1041_ = 1;
v___x_1042_ = l_Lean_Meta_mkLambdaFVars(v_fvars_1031_, v_b_1032_, v___x_1039_, v_usedLetOnly_1038_, v___x_1039_, v___x_1040_, v___x_1041_, v___y_1033_, v___y_1034_, v___y_1035_, v___y_1036_);
return v___x_1042_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__2___boxed(lean_object* v_w_1043_, lean_object* v_fvars_1044_, lean_object* v_b_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_){
_start:
{
lean_object* v_res_1051_; 
v_res_1051_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__2(v_w_1043_, v_fvars_1044_, v_b_1045_, v___y_1046_, v___y_1047_, v___y_1048_, v___y_1049_);
lean_dec(v___y_1049_);
lean_dec_ref(v___y_1048_);
lean_dec(v___y_1047_);
lean_dec_ref(v___y_1046_);
lean_dec_ref(v_fvars_1044_);
lean_dec_ref(v_w_1043_);
return v_res_1051_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__1(lean_object* v_struct_1052_, lean_object* v_typeName_1053_, lean_object* v_idx_1054_, lean_object* v_e_1055_, lean_object* v_b_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_){
_start:
{
size_t v___x_1062_; size_t v___x_1063_; uint8_t v___x_1064_; 
v___x_1062_ = lean_ptr_addr(v_struct_1052_);
v___x_1063_ = lean_ptr_addr(v_b_1056_);
v___x_1064_ = lean_usize_dec_eq(v___x_1062_, v___x_1063_);
if (v___x_1064_ == 0)
{
lean_object* v___x_1065_; lean_object* v___x_1066_; 
lean_dec_ref(v_e_1055_);
v___x_1065_ = l_Lean_Expr_proj___override(v_typeName_1053_, v_idx_1054_, v_b_1056_);
v___x_1066_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1066_, 0, v___x_1065_);
return v___x_1066_;
}
else
{
lean_object* v___x_1067_; 
lean_dec_ref(v_b_1056_);
lean_dec(v_idx_1054_);
lean_dec(v_typeName_1053_);
v___x_1067_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1067_, 0, v_e_1055_);
return v___x_1067_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__1___boxed(lean_object* v_struct_1068_, lean_object* v_typeName_1069_, lean_object* v_idx_1070_, lean_object* v_e_1071_, lean_object* v_b_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_){
_start:
{
lean_object* v_res_1078_; 
v_res_1078_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__1(v_struct_1068_, v_typeName_1069_, v_idx_1070_, v_e_1071_, v_b_1072_, v___y_1073_, v___y_1074_, v___y_1075_, v___y_1076_);
lean_dec(v___y_1076_);
lean_dec_ref(v___y_1075_);
lean_dec(v___y_1074_);
lean_dec_ref(v___y_1073_);
lean_dec_ref(v_struct_1068_);
return v_res_1078_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__2(lean_object* v_w_1079_, lean_object* v_fvars_1080_, lean_object* v_b_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_){
_start:
{
uint8_t v_usedLetOnly_1087_; uint8_t v___x_1088_; uint8_t v___x_1089_; uint8_t v___x_1090_; lean_object* v___x_1091_; 
v_usedLetOnly_1087_ = lean_ctor_get_uint8(v_w_1079_, sizeof(void*)*2);
v___x_1088_ = 0;
v___x_1089_ = 1;
v___x_1090_ = 1;
v___x_1091_ = l_Lean_Meta_mkForallFVars(v_fvars_1080_, v_b_1081_, v___x_1088_, v_usedLetOnly_1087_, v___x_1089_, v___x_1090_, v___y_1082_, v___y_1083_, v___y_1084_, v___y_1085_);
return v___x_1091_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__2___boxed(lean_object* v_w_1092_, lean_object* v_fvars_1093_, lean_object* v_b_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_){
_start:
{
lean_object* v_res_1100_; 
v_res_1100_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__2(v_w_1092_, v_fvars_1093_, v_b_1094_, v___y_1095_, v___y_1096_, v___y_1097_, v___y_1098_);
lean_dec(v___y_1098_);
lean_dec_ref(v___y_1097_);
lean_dec(v___y_1096_);
lean_dec_ref(v___y_1095_);
lean_dec_ref(v_fvars_1093_);
lean_dec_ref(v_w_1092_);
return v_res_1100_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__2(void){
_start:
{
lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; 
v___x_1103_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__1));
v___x_1104_ = lean_unsigned_to_nat(24u);
v___x_1105_ = lean_unsigned_to_nat(2043u);
v___x_1106_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__0));
v___x_1107_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__0));
v___x_1108_ = l_mkPanicMessageWithDecl(v___x_1107_, v___x_1106_, v___x_1105_, v___x_1104_, v___x_1103_);
return v___x_1108_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0(lean_object* v_fvars_1109_, lean_object* v_eInst_1110_, lean_object* v_d_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_){
_start:
{
lean_object* v___y_1118_; 
if (lean_ptr_tag(v_eInst_1110_) == 7)
{
lean_object* v_binderName_1123_; lean_object* v_binderType_1124_; lean_object* v_body_1125_; uint8_t v_binderInfo_1126_; lean_object* v___x_1127_; size_t v___x_1128_; size_t v___x_1129_; uint8_t v___x_1130_; 
v_binderName_1123_ = lean_ctor_get(v_eInst_1110_, 0);
v_binderType_1124_ = lean_ctor_get(v_eInst_1110_, 1);
v_body_1125_ = lean_ctor_get(v_eInst_1110_, 2);
v_binderInfo_1126_ = lean_ctor_get_uint8(v_eInst_1110_, sizeof(void*)*3 + 8);
v___x_1127_ = l_Lean_Expr_bindingBody_x21(v_eInst_1110_);
v___x_1128_ = lean_ptr_addr(v_binderType_1124_);
v___x_1129_ = lean_ptr_addr(v_d_1111_);
v___x_1130_ = lean_usize_dec_eq(v___x_1128_, v___x_1129_);
if (v___x_1130_ == 0)
{
lean_object* v___x_1131_; 
lean_inc(v_binderName_1123_);
lean_dec_ref_known(v_eInst_1110_, 3);
v___x_1131_ = l_Lean_Expr_forallE___override(v_binderName_1123_, v_d_1111_, v___x_1127_, v_binderInfo_1126_);
v___y_1118_ = v___x_1131_;
goto v___jp_1117_;
}
else
{
size_t v___x_1132_; size_t v___x_1133_; uint8_t v___x_1134_; 
v___x_1132_ = lean_ptr_addr(v_body_1125_);
v___x_1133_ = lean_ptr_addr(v___x_1127_);
v___x_1134_ = lean_usize_dec_eq(v___x_1132_, v___x_1133_);
if (v___x_1134_ == 0)
{
lean_object* v___x_1135_; 
lean_inc(v_binderName_1123_);
lean_dec_ref_known(v_eInst_1110_, 3);
v___x_1135_ = l_Lean_Expr_forallE___override(v_binderName_1123_, v_d_1111_, v___x_1127_, v_binderInfo_1126_);
v___y_1118_ = v___x_1135_;
goto v___jp_1117_;
}
else
{
uint8_t v___x_1136_; 
v___x_1136_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1126_, v_binderInfo_1126_);
if (v___x_1136_ == 0)
{
lean_object* v___x_1137_; 
lean_inc(v_binderName_1123_);
lean_dec_ref_known(v_eInst_1110_, 3);
v___x_1137_ = l_Lean_Expr_forallE___override(v_binderName_1123_, v_d_1111_, v___x_1127_, v_binderInfo_1126_);
v___y_1118_ = v___x_1137_;
goto v___jp_1117_;
}
else
{
lean_dec_ref(v___x_1127_);
lean_dec_ref(v_d_1111_);
v___y_1118_ = v_eInst_1110_;
goto v___jp_1117_;
}
}
}
}
else
{
lean_object* v___x_1138_; lean_object* v___x_1139_; 
lean_dec_ref(v_d_1111_);
lean_dec_ref(v_eInst_1110_);
v___x_1138_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__2, &l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__2_once, _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__2);
v___x_1139_ = l_panic___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren_spec__5(v___x_1138_);
v___y_1118_ = v___x_1139_;
goto v___jp_1117_;
}
v___jp_1117_:
{
uint8_t v___x_1119_; uint8_t v___x_1120_; uint8_t v___x_1121_; lean_object* v___x_1122_; 
v___x_1119_ = 0;
v___x_1120_ = 1;
v___x_1121_ = 1;
v___x_1122_ = l_Lean_Meta_mkForallFVars(v_fvars_1109_, v___y_1118_, v___x_1119_, v___x_1120_, v___x_1120_, v___x_1121_, v___y_1112_, v___y_1113_, v___y_1114_, v___y_1115_);
return v___x_1122_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___boxed(lean_object* v_fvars_1140_, lean_object* v_eInst_1141_, lean_object* v_d_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_){
_start:
{
lean_object* v_res_1148_; 
v_res_1148_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0(v_fvars_1140_, v_eInst_1141_, v_d_1142_, v___y_1143_, v___y_1144_, v___y_1145_, v___y_1146_);
lean_dec(v___y_1146_);
lean_dec_ref(v___y_1145_);
lean_dec(v___y_1144_);
lean_dec_ref(v___y_1143_);
lean_dec_ref(v_fvars_1140_);
return v_res_1148_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__3(void){
_start:
{
lean_object* v___x_1154_; lean_object* v___x_1155_; 
v___x_1154_ = l_Lean_maxRecDepthErrorMessage;
v___x_1155_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1155_, 0, v___x_1154_);
return v___x_1155_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__4(void){
_start:
{
lean_object* v___x_1156_; lean_object* v___x_1157_; 
v___x_1156_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__3);
v___x_1157_ = l_Lean_MessageData_ofFormat(v___x_1156_);
return v___x_1157_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__5(void){
_start:
{
lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; 
v___x_1158_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__4);
v___x_1159_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__2));
v___x_1160_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1160_, 0, v___x_1159_);
lean_ctor_set(v___x_1160_, 1, v___x_1158_);
return v___x_1160_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg(lean_object* v_ref_1161_){
_start:
{
lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; 
v___x_1163_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__5);
v___x_1164_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1164_, 0, v_ref_1161_);
lean_ctor_set(v___x_1164_, 1, v___x_1163_);
v___x_1165_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1165_, 0, v___x_1164_);
return v___x_1165_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___boxed(lean_object* v_ref_1166_, lean_object* v___y_1167_){
_start:
{
lean_object* v_res_1168_; 
v_res_1168_ = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg(v_ref_1166_);
return v_res_1168_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__1___boxed(lean_object* v_fvars_1169_, lean_object* v_w_1170_, lean_object* v_guard_x3f_1171_, lean_object* v_body_1172_, lean_object* v___x_1173_, lean_object* v_x_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_){
_start:
{
lean_object* v_res_1184_; 
v_res_1184_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__1(v_fvars_1169_, v_w_1170_, v_guard_x3f_1171_, v_body_1172_, v___x_1173_, v_x_1174_, v___y_1175_, v___y_1176_, v___y_1177_, v___y_1178_, v___y_1179_, v___y_1180_, v___y_1181_, v___y_1182_);
lean_dec(v___y_1182_);
lean_dec_ref(v___y_1181_);
lean_dec(v___y_1180_);
lean_dec_ref(v___y_1179_);
lean_dec(v___y_1178_);
lean_dec_ref(v___y_1177_);
lean_dec(v___y_1176_);
lean_dec(v___y_1175_);
lean_dec(v___x_1173_);
return v_res_1184_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___boxed(lean_object* v_w_1188_, lean_object* v_guard_x3f_1189_, lean_object* v_fvars_1190_, lean_object* v_e_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_, lean_object* v_a_1194_, lean_object* v_a_1195_, lean_object* v_a_1196_, lean_object* v_a_1197_, lean_object* v_a_1198_, lean_object* v_a_1199_, lean_object* v_a_1200_){
_start:
{
lean_object* v_res_1201_; 
v_res_1201_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda(v_w_1188_, v_guard_x3f_1189_, v_fvars_1190_, v_e_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_, v_a_1196_, v_a_1197_, v_a_1198_, v_a_1199_);
lean_dec(v_a_1199_);
lean_dec_ref(v_a_1198_);
lean_dec(v_a_1197_);
lean_dec_ref(v_a_1196_);
lean_dec(v_a_1195_);
lean_dec_ref(v_a_1194_);
lean_dec(v_a_1193_);
lean_dec(v_a_1192_);
return v_res_1201_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__1(lean_object* v_fvars_1202_, lean_object* v_w_1203_, lean_object* v_guard_x3f_1204_, lean_object* v_body_1205_, lean_object* v___x_1206_, lean_object* v_x_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_){
_start:
{
lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; 
v___x_1217_ = lean_array_push(v_fvars_1202_, v_x_1207_);
v___x_1218_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___boxed), 13, 4);
lean_closure_set(v___x_1218_, 0, v_w_1203_);
lean_closure_set(v___x_1218_, 1, v_guard_x3f_1204_);
lean_closure_set(v___x_1218_, 2, v___x_1217_);
lean_closure_set(v___x_1218_, 3, v_body_1205_);
v___x_1219_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg(v___x_1206_, v___x_1218_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_);
return v___x_1219_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__1___boxed(lean_object* v_fvars_1220_, lean_object* v_w_1221_, lean_object* v_guard_x3f_1222_, lean_object* v_body_1223_, lean_object* v___x_1224_, lean_object* v_x_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_){
_start:
{
lean_object* v_res_1235_; 
v_res_1235_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__1(v_fvars_1220_, v_w_1221_, v_guard_x3f_1222_, v_body_1223_, v___x_1224_, v_x_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_);
lean_dec(v___y_1233_);
lean_dec_ref(v___y_1232_);
lean_dec(v___y_1231_);
lean_dec_ref(v___y_1230_);
lean_dec(v___y_1229_);
lean_dec_ref(v___y_1228_);
lean_dec(v___y_1227_);
lean_dec(v___y_1226_);
lean_dec(v___x_1224_);
return v_res_1235_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(lean_object* v_w_1236_, lean_object* v_guard_x3f_1237_, lean_object* v_e_1238_, lean_object* v_a_1239_, lean_object* v_a_1240_, lean_object* v_a_1241_, lean_object* v_a_1242_, lean_object* v_a_1243_, lean_object* v_a_1244_, lean_object* v_a_1245_, lean_object* v_a_1246_){
_start:
{
lean_object* v_post_1248_; lean_object* v___x_1249_; 
v_post_1248_ = lean_ctor_get(v_w_1236_, 1);
lean_inc_ref(v_post_1248_);
lean_inc(v_a_1246_);
lean_inc_ref(v_a_1245_);
lean_inc(v_a_1244_);
lean_inc_ref(v_a_1243_);
lean_inc(v_a_1242_);
lean_inc_ref(v_a_1241_);
lean_inc(v_a_1240_);
lean_inc_ref(v_e_1238_);
lean_inc(v_guard_x3f_1237_);
v___x_1249_ = lean_apply_10(v_post_1248_, v_guard_x3f_1237_, v_e_1238_, v_a_1240_, v_a_1241_, v_a_1242_, v_a_1243_, v_a_1244_, v_a_1245_, v_a_1246_, lean_box(0));
if (lean_ptr_tag(v___x_1249_) == 0)
{
lean_object* v_a_1250_; lean_object* v___x_1252_; uint8_t v_isShared_1253_; uint8_t v_isSharedCheck_1268_; 
v_a_1250_ = lean_ctor_get(v___x_1249_, 0);
v_isSharedCheck_1268_ = !lean_is_exclusive(v___x_1249_);
if (v_isSharedCheck_1268_ == 0)
{
v___x_1252_ = v___x_1249_;
v_isShared_1253_ = v_isSharedCheck_1268_;
goto v_resetjp_1251_;
}
else
{
lean_inc(v_a_1250_);
lean_dec(v___x_1249_);
v___x_1252_ = lean_box(0);
v_isShared_1253_ = v_isSharedCheck_1268_;
goto v_resetjp_1251_;
}
v_resetjp_1251_:
{
switch(lean_obj_tag(v_a_1250_))
{
case 0:
{
lean_object* v_e_1254_; lean_object* v___x_1256_; 
lean_dec_ref(v_e_1238_);
lean_dec(v_guard_x3f_1237_);
lean_dec_ref(v_w_1236_);
v_e_1254_ = lean_ctor_get(v_a_1250_, 0);
lean_inc_ref(v_e_1254_);
lean_dec_ref_known(v_a_1250_, 1);
if (v_isShared_1253_ == 0)
{
lean_ctor_set(v___x_1252_, 0, v_e_1254_);
v___x_1256_ = v___x_1252_;
goto v_reusejp_1255_;
}
else
{
lean_object* v_reuseFailAlloc_1257_; 
v_reuseFailAlloc_1257_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1257_, 0, v_e_1254_);
v___x_1256_ = v_reuseFailAlloc_1257_;
goto v_reusejp_1255_;
}
v_reusejp_1255_:
{
return v___x_1256_;
}
}
case 1:
{
lean_object* v_e_1258_; lean_object* v___x_1259_; 
lean_del_object(v___x_1252_);
lean_dec_ref(v_e_1238_);
v_e_1258_ = lean_ctor_get(v_a_1250_, 0);
lean_inc_ref(v_e_1258_);
lean_dec_ref_known(v_a_1250_, 1);
v___x_1259_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1236_, v_guard_x3f_1237_, v_e_1258_, v_a_1239_, v_a_1240_, v_a_1241_, v_a_1242_, v_a_1243_, v_a_1244_, v_a_1245_, v_a_1246_);
return v___x_1259_;
}
case 2:
{
lean_object* v_e_x3f_1260_; 
lean_dec(v_guard_x3f_1237_);
lean_dec_ref(v_w_1236_);
v_e_x3f_1260_ = lean_ctor_get(v_a_1250_, 0);
lean_inc(v_e_x3f_1260_);
lean_dec_ref_known(v_a_1250_, 1);
if (!lean_is_scalar(v_e_x3f_1260_))
{
lean_object* v_val_1264_; lean_object* v___x_1266_; 
lean_dec_ref(v_e_1238_);
v_val_1264_ = lean_ctor_get(v_e_x3f_1260_, 0);
lean_inc(v_val_1264_);
lean_dec_ref_known(v_e_x3f_1260_, 1);
if (v_isShared_1253_ == 0)
{
lean_ctor_set(v___x_1252_, 0, v_val_1264_);
v___x_1266_ = v___x_1252_;
goto v_reusejp_1265_;
}
else
{
lean_object* v_reuseFailAlloc_1267_; 
v_reuseFailAlloc_1267_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1267_, 0, v_val_1264_);
v___x_1266_ = v_reuseFailAlloc_1267_;
goto v_reusejp_1265_;
}
v_reusejp_1265_:
{
return v___x_1266_;
}
}
else
{
lean_object* v___x_1262_; 
if (v_isShared_1253_ == 0)
{
lean_ctor_set(v___x_1252_, 0, v_e_1238_);
v___x_1262_ = v___x_1252_;
goto v_reusejp_1261_;
}
else
{
lean_object* v_reuseFailAlloc_1263_; 
v_reuseFailAlloc_1263_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1263_, 0, v_e_1238_);
v___x_1262_ = v_reuseFailAlloc_1263_;
goto v_reusejp_1261_;
}
v_reusejp_1261_:
{
return v___x_1262_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v_a_1269_; lean_object* v___x_1271_; uint8_t v_isShared_1272_; uint8_t v_isSharedCheck_1276_; 
lean_dec_ref(v_e_1238_);
lean_dec(v_guard_x3f_1237_);
lean_dec_ref(v_w_1236_);
v_a_1269_ = lean_ctor_get(v___x_1249_, 0);
v_isSharedCheck_1276_ = !lean_is_exclusive(v___x_1249_);
if (v_isSharedCheck_1276_ == 0)
{
v___x_1271_ = v___x_1249_;
v_isShared_1272_ = v_isSharedCheck_1276_;
goto v_resetjp_1270_;
}
else
{
lean_inc(v_a_1269_);
lean_dec(v___x_1249_);
v___x_1271_ = lean_box(0);
v_isShared_1272_ = v_isSharedCheck_1276_;
goto v_resetjp_1270_;
}
v_resetjp_1270_:
{
lean_object* v___x_1274_; 
if (v_isShared_1272_ == 0)
{
v___x_1274_ = v___x_1271_;
goto v_reusejp_1273_;
}
else
{
lean_object* v_reuseFailAlloc_1275_; 
v_reuseFailAlloc_1275_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1275_, 0, v_a_1269_);
v___x_1274_ = v_reuseFailAlloc_1275_;
goto v_reusejp_1273_;
}
v_reusejp_1273_:
{
return v___x_1274_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda(lean_object* v_w_1277_, lean_object* v_guard_x3f_1278_, lean_object* v_fvars_1279_, lean_object* v_e_1280_, lean_object* v_a_1281_, lean_object* v_a_1282_, lean_object* v_a_1283_, lean_object* v_a_1284_, lean_object* v_a_1285_, lean_object* v_a_1286_, lean_object* v_a_1287_, lean_object* v_a_1288_){
_start:
{
if (lean_ptr_tag(v_e_1280_) == 6)
{
lean_object* v_binderName_1290_; lean_object* v_binderType_1291_; lean_object* v_body_1292_; uint8_t v_binderInfo_1293_; lean_object* v_localInstances_1294_; lean_object* v_eInst_1295_; lean_object* v___f_1296_; lean_object* v_dGuard_x3f_1297_; lean_object* v___x_1298_; lean_object* v___f_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; 
v_binderName_1290_ = lean_ctor_get(v_e_1280_, 0);
lean_inc(v_binderName_1290_);
v_binderType_1291_ = lean_ctor_get(v_e_1280_, 1);
lean_inc_ref(v_binderType_1291_);
v_body_1292_ = lean_ctor_get(v_e_1280_, 2);
lean_inc_ref(v_body_1292_);
v_binderInfo_1293_ = lean_ctor_get_uint8(v_e_1280_, sizeof(void*)*3 + 8);
v_localInstances_1294_ = lean_ctor_get(v_a_1285_, 3);
v_eInst_1295_ = lean_expr_instantiate_rev(v_e_1280_, v_fvars_1279_);
lean_dec_ref_known(v_e_1280_, 3);
lean_inc_ref_n(v_fvars_1279_, 2);
v___f_1296_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1296_, 0, v_fvars_1279_);
lean_closure_set(v___f_1296_, 1, v_eInst_1295_);
lean_inc(v_guard_x3f_1278_);
v_dGuard_x3f_1297_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_1278_, v___f_1296_);
v___x_1298_ = lean_array_get_size(v_localInstances_1294_);
lean_inc_ref(v_w_1277_);
v___f_1299_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__1___boxed), 15, 5);
lean_closure_set(v___f_1299_, 0, v_fvars_1279_);
lean_closure_set(v___f_1299_, 1, v_w_1277_);
lean_closure_set(v___f_1299_, 2, v_guard_x3f_1278_);
lean_closure_set(v___f_1299_, 3, v_body_1292_);
lean_closure_set(v___f_1299_, 4, v___x_1298_);
v___x_1300_ = lean_expr_instantiate_rev(v_binderType_1291_, v_fvars_1279_);
lean_dec_ref(v_fvars_1279_);
lean_dec_ref(v_binderType_1291_);
v___x_1301_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1277_, v_dGuard_x3f_1297_, v___x_1300_, v_a_1281_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_);
if (lean_ptr_tag(v___x_1301_) == 0)
{
lean_object* v_a_1302_; uint8_t v___x_1303_; lean_object* v___x_1304_; 
v_a_1302_ = lean_ctor_get(v___x_1301_, 0);
lean_inc(v_a_1302_);
lean_dec_ref_known(v___x_1301_, 1);
v___x_1303_ = 0;
v___x_1304_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17___redArg(v_binderName_1290_, v_binderInfo_1293_, v_a_1302_, v___f_1299_, v___x_1303_, v_a_1281_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_);
return v___x_1304_;
}
else
{
lean_dec_ref(v___f_1299_);
lean_dec(v_binderName_1290_);
return v___x_1301_;
}
}
else
{
lean_object* v_rebuild_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; 
lean_inc_ref(v_fvars_1279_);
lean_inc_ref_n(v_w_1277_, 2);
v_rebuild_1305_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__2___boxed), 8, 2);
lean_closure_set(v_rebuild_1305_, 0, v_w_1277_);
lean_closure_set(v_rebuild_1305_, 1, v_fvars_1279_);
lean_inc(v_guard_x3f_1278_);
v___x_1306_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_1278_, v_rebuild_1305_);
v___x_1307_ = lean_expr_instantiate_rev(v_e_1280_, v_fvars_1279_);
lean_dec_ref(v_e_1280_);
v___x_1308_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1277_, v___x_1306_, v___x_1307_, v_a_1281_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_);
if (lean_ptr_tag(v___x_1308_) == 0)
{
lean_object* v_a_1309_; lean_object* v___x_1310_; 
v_a_1309_ = lean_ctor_get(v___x_1308_, 0);
lean_inc(v_a_1309_);
lean_dec_ref_known(v___x_1308_, 1);
v___x_1310_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__2(v_w_1277_, v_fvars_1279_, v_a_1309_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_);
lean_dec_ref(v_fvars_1279_);
if (lean_ptr_tag(v___x_1310_) == 0)
{
lean_object* v_a_1311_; lean_object* v___x_1312_; 
v_a_1311_ = lean_ctor_get(v___x_1310_, 0);
lean_inc(v_a_1311_);
lean_dec_ref_known(v___x_1310_, 1);
v___x_1312_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1277_, v_guard_x3f_1278_, v_a_1311_, v_a_1281_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_);
return v___x_1312_;
}
else
{
lean_dec(v_guard_x3f_1278_);
lean_dec_ref(v_w_1277_);
return v___x_1310_;
}
}
else
{
lean_dec_ref(v_fvars_1279_);
lean_dec(v_guard_x3f_1278_);
lean_dec_ref(v_w_1277_);
return v___x_1308_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___boxed(lean_object* v_w_1313_, lean_object* v_guard_x3f_1314_, lean_object* v_fvars_1315_, lean_object* v_e_1316_, lean_object* v_a_1317_, lean_object* v_a_1318_, lean_object* v_a_1319_, lean_object* v_a_1320_, lean_object* v_a_1321_, lean_object* v_a_1322_, lean_object* v_a_1323_, lean_object* v_a_1324_, lean_object* v_a_1325_){
_start:
{
lean_object* v_res_1326_; 
v_res_1326_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet(v_w_1313_, v_guard_x3f_1314_, v_fvars_1315_, v_e_1316_, v_a_1317_, v_a_1318_, v_a_1319_, v_a_1320_, v_a_1321_, v_a_1322_, v_a_1323_, v_a_1324_);
lean_dec(v_a_1324_);
lean_dec_ref(v_a_1323_);
lean_dec(v_a_1322_);
lean_dec_ref(v_a_1321_);
lean_dec(v_a_1320_);
lean_dec_ref(v_a_1319_);
lean_dec(v_a_1318_);
lean_dec(v_a_1317_);
return v_res_1326_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__3(lean_object* v_fvars_1327_, lean_object* v_w_1328_, lean_object* v_guard_x3f_1329_, lean_object* v_body_1330_, lean_object* v___x_1331_, lean_object* v_x_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_){
_start:
{
lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; 
v___x_1342_ = lean_array_push(v_fvars_1327_, v_x_1332_);
v___x_1343_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___boxed), 13, 4);
lean_closure_set(v___x_1343_, 0, v_w_1328_);
lean_closure_set(v___x_1343_, 1, v_guard_x3f_1329_);
lean_closure_set(v___x_1343_, 2, v___x_1342_);
lean_closure_set(v___x_1343_, 3, v_body_1330_);
v___x_1344_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg(v___x_1331_, v___x_1343_, v___y_1333_, v___y_1334_, v___y_1335_, v___y_1336_, v___y_1337_, v___y_1338_, v___y_1339_, v___y_1340_);
return v___x_1344_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__3___boxed(lean_object* v_fvars_1345_, lean_object* v_w_1346_, lean_object* v_guard_x3f_1347_, lean_object* v_body_1348_, lean_object* v___x_1349_, lean_object* v_x_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_){
_start:
{
lean_object* v_res_1360_; 
v_res_1360_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__3(v_fvars_1345_, v_w_1346_, v_guard_x3f_1347_, v_body_1348_, v___x_1349_, v_x_1350_, v___y_1351_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_, v___y_1358_);
lean_dec(v___y_1358_);
lean_dec_ref(v___y_1357_);
lean_dec(v___y_1356_);
lean_dec_ref(v___y_1355_);
lean_dec(v___y_1354_);
lean_dec_ref(v___y_1353_);
lean_dec(v___y_1352_);
lean_dec(v___y_1351_);
lean_dec(v___x_1349_);
return v_res_1360_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet(lean_object* v_w_1361_, lean_object* v_guard_x3f_1362_, lean_object* v_fvars_1363_, lean_object* v_e_1364_, lean_object* v_a_1365_, lean_object* v_a_1366_, lean_object* v_a_1367_, lean_object* v_a_1368_, lean_object* v_a_1369_, lean_object* v_a_1370_, lean_object* v_a_1371_, lean_object* v_a_1372_){
_start:
{
if (lean_ptr_tag(v_e_1364_) == 8)
{
lean_object* v_declName_1374_; lean_object* v_type_1375_; lean_object* v_value_1376_; lean_object* v_body_1377_; uint8_t v_nondep_1378_; lean_object* v_eInst_1379_; lean_object* v_rebuild_1380_; lean_object* v_t_1381_; lean_object* v_v_1382_; lean_object* v___f_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; 
v_declName_1374_ = lean_ctor_get(v_e_1364_, 0);
lean_inc(v_declName_1374_);
v_type_1375_ = lean_ctor_get(v_e_1364_, 1);
lean_inc_ref(v_type_1375_);
v_value_1376_ = lean_ctor_get(v_e_1364_, 2);
lean_inc_ref(v_value_1376_);
v_body_1377_ = lean_ctor_get(v_e_1364_, 3);
lean_inc_ref(v_body_1377_);
v_nondep_1378_ = lean_ctor_get_uint8(v_e_1364_, sizeof(void*)*4 + 8);
v_eInst_1379_ = lean_expr_instantiate_rev(v_e_1364_, v_fvars_1363_);
lean_dec_ref_known(v_e_1364_, 4);
lean_inc_ref(v_fvars_1363_);
lean_inc_ref_n(v_w_1361_, 2);
v_rebuild_1380_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___boxed), 10, 3);
lean_closure_set(v_rebuild_1380_, 0, v_w_1361_);
lean_closure_set(v_rebuild_1380_, 1, v_fvars_1363_);
lean_closure_set(v_rebuild_1380_, 2, v_eInst_1379_);
v_t_1381_ = lean_expr_instantiate_rev(v_type_1375_, v_fvars_1363_);
lean_dec_ref(v_type_1375_);
v_v_1382_ = lean_expr_instantiate_rev(v_value_1376_, v_fvars_1363_);
lean_dec_ref(v_value_1376_);
lean_inc_ref(v_v_1382_);
lean_inc_ref(v_rebuild_1380_);
v___f_1383_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__1___boxed), 8, 2);
lean_closure_set(v___f_1383_, 0, v_rebuild_1380_);
lean_closure_set(v___f_1383_, 1, v_v_1382_);
lean_inc(v_guard_x3f_1362_);
v___x_1384_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_1362_, v___f_1383_);
v___x_1385_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1361_, v___x_1384_, v_t_1381_, v_a_1365_, v_a_1366_, v_a_1367_, v_a_1368_, v_a_1369_, v_a_1370_, v_a_1371_, v_a_1372_);
if (lean_ptr_tag(v___x_1385_) == 0)
{
lean_object* v_a_1386_; lean_object* v___f_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; 
v_a_1386_ = lean_ctor_get(v___x_1385_, 0);
lean_inc_n(v_a_1386_, 2);
lean_dec_ref_known(v___x_1385_, 1);
v___f_1387_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__2___boxed), 8, 2);
lean_closure_set(v___f_1387_, 0, v_rebuild_1380_);
lean_closure_set(v___f_1387_, 1, v_a_1386_);
lean_inc(v_guard_x3f_1362_);
v___x_1388_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_1362_, v___f_1387_);
lean_inc_ref(v_w_1361_);
v___x_1389_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1361_, v___x_1388_, v_v_1382_, v_a_1365_, v_a_1366_, v_a_1367_, v_a_1368_, v_a_1369_, v_a_1370_, v_a_1371_, v_a_1372_);
if (lean_ptr_tag(v___x_1389_) == 0)
{
lean_object* v_a_1390_; lean_object* v_localInstances_1391_; lean_object* v___x_1392_; lean_object* v___f_1393_; uint8_t v___x_1394_; lean_object* v___x_1395_; 
v_a_1390_ = lean_ctor_get(v___x_1389_, 0);
lean_inc(v_a_1390_);
lean_dec_ref_known(v___x_1389_, 1);
v_localInstances_1391_ = lean_ctor_get(v_a_1369_, 3);
v___x_1392_ = lean_array_get_size(v_localInstances_1391_);
v___f_1393_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__3___boxed), 15, 5);
lean_closure_set(v___f_1393_, 0, v_fvars_1363_);
lean_closure_set(v___f_1393_, 1, v_w_1361_);
lean_closure_set(v___f_1393_, 2, v_guard_x3f_1362_);
lean_closure_set(v___f_1393_, 3, v_body_1377_);
lean_closure_set(v___f_1393_, 4, v___x_1392_);
v___x_1394_ = 0;
v___x_1395_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg(v_declName_1374_, v_a_1386_, v_a_1390_, v___f_1393_, v_nondep_1378_, v___x_1394_, v_a_1365_, v_a_1366_, v_a_1367_, v_a_1368_, v_a_1369_, v_a_1370_, v_a_1371_, v_a_1372_);
return v___x_1395_;
}
else
{
lean_dec(v_a_1386_);
lean_dec_ref(v_body_1377_);
lean_dec(v_declName_1374_);
lean_dec_ref(v_fvars_1363_);
lean_dec(v_guard_x3f_1362_);
lean_dec_ref(v_w_1361_);
return v___x_1389_;
}
}
else
{
lean_dec_ref(v_v_1382_);
lean_dec_ref(v_rebuild_1380_);
lean_dec_ref(v_body_1377_);
lean_dec(v_declName_1374_);
lean_dec_ref(v_fvars_1363_);
lean_dec(v_guard_x3f_1362_);
lean_dec_ref(v_w_1361_);
return v___x_1385_;
}
}
else
{
lean_object* v_rebuild_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; 
lean_inc_ref(v_fvars_1363_);
lean_inc_ref_n(v_w_1361_, 2);
v_rebuild_1396_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__4___boxed), 8, 2);
lean_closure_set(v_rebuild_1396_, 0, v_w_1361_);
lean_closure_set(v_rebuild_1396_, 1, v_fvars_1363_);
lean_inc(v_guard_x3f_1362_);
v___x_1397_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_1362_, v_rebuild_1396_);
v___x_1398_ = lean_expr_instantiate_rev(v_e_1364_, v_fvars_1363_);
lean_dec_ref(v_e_1364_);
v___x_1399_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1361_, v___x_1397_, v___x_1398_, v_a_1365_, v_a_1366_, v_a_1367_, v_a_1368_, v_a_1369_, v_a_1370_, v_a_1371_, v_a_1372_);
if (lean_ptr_tag(v___x_1399_) == 0)
{
lean_object* v_a_1400_; lean_object* v___x_1401_; 
v_a_1400_ = lean_ctor_get(v___x_1399_, 0);
lean_inc(v_a_1400_);
lean_dec_ref_known(v___x_1399_, 1);
v___x_1401_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__4(v_w_1361_, v_fvars_1363_, v_a_1400_, v_a_1369_, v_a_1370_, v_a_1371_, v_a_1372_);
lean_dec_ref(v_fvars_1363_);
if (lean_ptr_tag(v___x_1401_) == 0)
{
lean_object* v_a_1402_; lean_object* v___x_1403_; 
v_a_1402_ = lean_ctor_get(v___x_1401_, 0);
lean_inc(v_a_1402_);
lean_dec_ref_known(v___x_1401_, 1);
v___x_1403_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1361_, v_guard_x3f_1362_, v_a_1402_, v_a_1365_, v_a_1366_, v_a_1367_, v_a_1368_, v_a_1369_, v_a_1370_, v_a_1371_, v_a_1372_);
return v___x_1403_;
}
else
{
lean_dec(v_guard_x3f_1362_);
lean_dec_ref(v_w_1361_);
return v___x_1401_;
}
}
else
{
lean_dec_ref(v_fvars_1363_);
lean_dec(v_guard_x3f_1362_);
lean_dec_ref(v_w_1361_);
return v___x_1399_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12___redArg(lean_object* v_guard_x3f_1404_, lean_object* v_a_1405_, lean_object* v_w_1406_, lean_object* v___x_1407_, lean_object* v_upperBound_1408_, lean_object* v_a_1409_, lean_object* v_b_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_){
_start:
{
lean_object* v_a_1421_; uint8_t v_again_1425_; 
v_again_1425_ = lean_nat_dec_lt(v_a_1409_, v_upperBound_1408_);
if (v_again_1425_ == 0)
{
lean_object* v___x_1426_; 
lean_dec(v_a_1409_);
lean_dec_ref(v_w_1406_);
lean_dec_ref(v_a_1405_);
lean_dec(v_guard_x3f_1404_);
v___x_1426_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1426_, 0, v_b_1410_);
return v___x_1426_;
}
else
{
uint8_t v_skipInstances_1427_; lean_object* v___x_1428_; uint8_t v___y_1430_; uint8_t v___y_1455_; uint8_t v___y_1459_; 
v_skipInstances_1427_ = lean_ctor_get_uint8(v_w_1406_, sizeof(void*)*2 + 1);
v___x_1428_ = l_Lean_instInhabitedExpr;
if (v_skipInstances_1427_ == 0)
{
v___y_1459_ = v_skipInstances_1427_;
goto v___jp_1458_;
}
else
{
lean_object* v___x_1464_; uint8_t v___x_1465_; 
v___x_1464_ = lean_array_get_size(v___x_1407_);
v___x_1465_ = lean_nat_dec_lt(v_a_1409_, v___x_1464_);
if (v___x_1465_ == 0)
{
v___y_1459_ = v___x_1465_;
goto v___jp_1458_;
}
else
{
lean_object* v___x_1466_; uint8_t v_isInstance_1467_; 
v___x_1466_ = lean_array_fget_borrowed(v___x_1407_, v_a_1409_);
v_isInstance_1467_ = lean_ctor_get_uint8(v___x_1466_, sizeof(void*)*1 + 4);
if (v_isInstance_1467_ == 0)
{
v___y_1459_ = v_isInstance_1467_;
goto v___jp_1458_;
}
else
{
v_a_1421_ = v_b_1410_;
goto v___jp_1420_;
}
}
}
v___jp_1429_:
{
lean_object* v___x_1431_; lean_object* v___x_1432_; 
lean_inc(v_a_1409_);
v___x_1431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1431_, 0, v_a_1409_);
lean_inc_ref(v_b_1410_);
lean_inc_ref(v_a_1405_);
lean_inc(v_guard_x3f_1404_);
v___x_1432_ = l_Lean_Meta_Simp_Guarded_appGuard___redArg(v_guard_x3f_1404_, v_a_1405_, v_b_1410_, v___x_1431_, v___y_1430_, v___y_1415_);
if (lean_ptr_tag(v___x_1432_) == 0)
{
lean_object* v_a_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; 
v_a_1433_ = lean_ctor_get(v___x_1432_, 0);
lean_inc(v_a_1433_);
lean_dec_ref_known(v___x_1432_, 1);
v___x_1434_ = lean_array_get_borrowed(v___x_1428_, v_b_1410_, v_a_1409_);
lean_inc(v___x_1434_);
lean_inc_ref(v_w_1406_);
v___x_1435_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1406_, v_a_1433_, v___x_1434_, v___y_1411_, v___y_1412_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_, v___y_1417_, v___y_1418_);
if (lean_ptr_tag(v___x_1435_) == 0)
{
lean_object* v_a_1436_; lean_object* v___x_1437_; 
v_a_1436_ = lean_ctor_get(v___x_1435_, 0);
lean_inc(v_a_1436_);
lean_dec_ref_known(v___x_1435_, 1);
v___x_1437_ = lean_array_set(v_b_1410_, v_a_1409_, v_a_1436_);
v_a_1421_ = v___x_1437_;
goto v___jp_1420_;
}
else
{
lean_object* v_a_1438_; lean_object* v___x_1440_; uint8_t v_isShared_1441_; uint8_t v_isSharedCheck_1445_; 
lean_dec_ref(v_b_1410_);
lean_dec(v_a_1409_);
lean_dec_ref(v_w_1406_);
lean_dec_ref(v_a_1405_);
lean_dec(v_guard_x3f_1404_);
v_a_1438_ = lean_ctor_get(v___x_1435_, 0);
v_isSharedCheck_1445_ = !lean_is_exclusive(v___x_1435_);
if (v_isSharedCheck_1445_ == 0)
{
v___x_1440_ = v___x_1435_;
v_isShared_1441_ = v_isSharedCheck_1445_;
goto v_resetjp_1439_;
}
else
{
lean_inc(v_a_1438_);
lean_dec(v___x_1435_);
v___x_1440_ = lean_box(0);
v_isShared_1441_ = v_isSharedCheck_1445_;
goto v_resetjp_1439_;
}
v_resetjp_1439_:
{
lean_object* v___x_1443_; 
if (v_isShared_1441_ == 0)
{
v___x_1443_ = v___x_1440_;
goto v_reusejp_1442_;
}
else
{
lean_object* v_reuseFailAlloc_1444_; 
v_reuseFailAlloc_1444_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1444_, 0, v_a_1438_);
v___x_1443_ = v_reuseFailAlloc_1444_;
goto v_reusejp_1442_;
}
v_reusejp_1442_:
{
return v___x_1443_;
}
}
}
}
else
{
lean_object* v_a_1446_; lean_object* v___x_1448_; uint8_t v_isShared_1449_; uint8_t v_isSharedCheck_1453_; 
lean_dec_ref(v_b_1410_);
lean_dec(v_a_1409_);
lean_dec_ref(v_w_1406_);
lean_dec_ref(v_a_1405_);
lean_dec(v_guard_x3f_1404_);
v_a_1446_ = lean_ctor_get(v___x_1432_, 0);
v_isSharedCheck_1453_ = !lean_is_exclusive(v___x_1432_);
if (v_isSharedCheck_1453_ == 0)
{
v___x_1448_ = v___x_1432_;
v_isShared_1449_ = v_isSharedCheck_1453_;
goto v_resetjp_1447_;
}
else
{
lean_inc(v_a_1446_);
lean_dec(v___x_1432_);
v___x_1448_ = lean_box(0);
v_isShared_1449_ = v_isSharedCheck_1453_;
goto v_resetjp_1447_;
}
v_resetjp_1447_:
{
lean_object* v___x_1451_; 
if (v_isShared_1449_ == 0)
{
v___x_1451_ = v___x_1448_;
goto v_reusejp_1450_;
}
else
{
lean_object* v_reuseFailAlloc_1452_; 
v_reuseFailAlloc_1452_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1452_, 0, v_a_1446_);
v___x_1451_ = v_reuseFailAlloc_1452_;
goto v_reusejp_1450_;
}
v_reusejp_1450_:
{
return v___x_1451_;
}
}
}
}
v___jp_1454_:
{
if (v___y_1455_ == 0)
{
lean_object* v___x_1456_; uint8_t v___x_1457_; 
v___x_1456_ = lean_array_get_size(v_b_1410_);
v___x_1457_ = l_Lean_Meta_Simp_Guarded_couldHaveInstanceDeps(v___x_1407_, v___x_1456_, v_a_1409_);
v___y_1430_ = v___x_1457_;
goto v___jp_1429_;
}
else
{
v___y_1430_ = v_again_1425_;
goto v___jp_1429_;
}
}
v___jp_1458_:
{
lean_object* v___x_1460_; uint8_t v___x_1461_; 
v___x_1460_ = lean_array_get_size(v___x_1407_);
v___x_1461_ = lean_nat_dec_lt(v_a_1409_, v___x_1460_);
if (v___x_1461_ == 0)
{
v___y_1455_ = v___y_1459_;
goto v___jp_1454_;
}
else
{
lean_object* v___x_1462_; uint8_t v___x_1463_; 
v___x_1462_ = lean_array_fget_borrowed(v___x_1407_, v_a_1409_);
v___x_1463_ = l_Lean_Meta_Simp_Guarded_couldBeInstanceParam(v___x_1462_);
v___y_1455_ = v___x_1463_;
goto v___jp_1454_;
}
}
}
v___jp_1420_:
{
lean_object* v___x_1422_; lean_object* v___x_1423_; 
v___x_1422_ = lean_unsigned_to_nat(1u);
v___x_1423_ = lean_nat_add(v_a_1409_, v___x_1422_);
lean_dec(v_a_1409_);
v_a_1409_ = v___x_1423_;
v_b_1410_ = v_a_1421_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___redArg(lean_object* v_guard_x3f_1468_, lean_object* v_w_1469_, lean_object* v_a_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_){
_start:
{
lean_object* v_snd_1480_; lean_object* v_snd_1481_; uint8_t v___x_1482_; 
v_snd_1480_ = lean_ctor_get(v_a_1470_, 1);
lean_inc(v_snd_1480_);
v_snd_1481_ = lean_ctor_get(v_snd_1480_, 1);
lean_inc(v_snd_1481_);
v___x_1482_ = lean_unbox(v_snd_1481_);
if (v___x_1482_ == 0)
{
lean_object* v_fst_1483_; lean_object* v___x_1485_; uint8_t v_isShared_1486_; uint8_t v_isSharedCheck_1500_; 
lean_dec_ref(v_w_1469_);
lean_dec(v_guard_x3f_1468_);
v_fst_1483_ = lean_ctor_get(v_a_1470_, 0);
v_isSharedCheck_1500_ = !lean_is_exclusive(v_a_1470_);
if (v_isSharedCheck_1500_ == 0)
{
lean_object* v_unused_1501_; 
v_unused_1501_ = lean_ctor_get(v_a_1470_, 1);
lean_dec(v_unused_1501_);
v___x_1485_ = v_a_1470_;
v_isShared_1486_ = v_isSharedCheck_1500_;
goto v_resetjp_1484_;
}
else
{
lean_inc(v_fst_1483_);
lean_dec(v_a_1470_);
v___x_1485_ = lean_box(0);
v_isShared_1486_ = v_isSharedCheck_1500_;
goto v_resetjp_1484_;
}
v_resetjp_1484_:
{
lean_object* v_fst_1487_; lean_object* v___x_1489_; uint8_t v_isShared_1490_; uint8_t v_isSharedCheck_1498_; 
v_fst_1487_ = lean_ctor_get(v_snd_1480_, 0);
v_isSharedCheck_1498_ = !lean_is_exclusive(v_snd_1480_);
if (v_isSharedCheck_1498_ == 0)
{
lean_object* v_unused_1499_; 
v_unused_1499_ = lean_ctor_get(v_snd_1480_, 1);
lean_dec(v_unused_1499_);
v___x_1489_ = v_snd_1480_;
v_isShared_1490_ = v_isSharedCheck_1498_;
goto v_resetjp_1488_;
}
else
{
lean_inc(v_fst_1487_);
lean_dec(v_snd_1480_);
v___x_1489_ = lean_box(0);
v_isShared_1490_ = v_isSharedCheck_1498_;
goto v_resetjp_1488_;
}
v_resetjp_1488_:
{
lean_object* v___x_1492_; 
if (v_isShared_1490_ == 0)
{
v___x_1492_ = v___x_1489_;
goto v_reusejp_1491_;
}
else
{
lean_object* v_reuseFailAlloc_1497_; 
v_reuseFailAlloc_1497_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1497_, 0, v_fst_1487_);
lean_ctor_set(v_reuseFailAlloc_1497_, 1, v_snd_1481_);
v___x_1492_ = v_reuseFailAlloc_1497_;
goto v_reusejp_1491_;
}
v_reusejp_1491_:
{
lean_object* v___x_1494_; 
if (v_isShared_1486_ == 0)
{
lean_ctor_set(v___x_1485_, 1, v___x_1492_);
v___x_1494_ = v___x_1485_;
goto v_reusejp_1493_;
}
else
{
lean_object* v_reuseFailAlloc_1496_; 
v_reuseFailAlloc_1496_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1496_, 0, v_fst_1483_);
lean_ctor_set(v_reuseFailAlloc_1496_, 1, v___x_1492_);
v___x_1494_ = v_reuseFailAlloc_1496_;
goto v_reusejp_1493_;
}
v_reusejp_1493_:
{
lean_object* v___x_1495_; 
v___x_1495_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1495_, 0, v___x_1494_);
return v___x_1495_;
}
}
}
}
}
else
{
lean_object* v_fst_1502_; lean_object* v___x_1504_; uint8_t v_isShared_1505_; uint8_t v_isSharedCheck_1615_; 
v_fst_1502_ = lean_ctor_get(v_a_1470_, 0);
v_isSharedCheck_1615_ = !lean_is_exclusive(v_a_1470_);
if (v_isSharedCheck_1615_ == 0)
{
lean_object* v_unused_1616_; 
v_unused_1616_ = lean_ctor_get(v_a_1470_, 1);
lean_dec(v_unused_1616_);
v___x_1504_ = v_a_1470_;
v_isShared_1505_ = v_isSharedCheck_1615_;
goto v_resetjp_1503_;
}
else
{
lean_inc(v_fst_1502_);
lean_dec(v_a_1470_);
v___x_1504_ = lean_box(0);
v_isShared_1505_ = v_isSharedCheck_1615_;
goto v_resetjp_1503_;
}
v_resetjp_1503_:
{
lean_object* v_fst_1506_; lean_object* v___x_1508_; uint8_t v_isShared_1509_; uint8_t v_isSharedCheck_1613_; 
v_fst_1506_ = lean_ctor_get(v_snd_1480_, 0);
v_isSharedCheck_1613_ = !lean_is_exclusive(v_snd_1480_);
if (v_isSharedCheck_1613_ == 0)
{
lean_object* v_unused_1614_; 
v_unused_1614_ = lean_ctor_get(v_snd_1480_, 1);
lean_dec(v_unused_1614_);
v___x_1508_ = v_snd_1480_;
v_isShared_1509_ = v_isSharedCheck_1613_;
goto v_resetjp_1507_;
}
else
{
lean_inc(v_fst_1506_);
lean_dec(v_snd_1480_);
v___x_1508_ = lean_box(0);
v_isShared_1509_ = v_isSharedCheck_1613_;
goto v_resetjp_1507_;
}
v_resetjp_1507_:
{
uint8_t v_again_1510_; lean_object* v___x_1511_; lean_object* v_numRefused_1512_; lean_object* v___x_1513_; lean_object* v_refusal_x3f_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; 
v_again_1510_ = 1;
v___x_1511_ = lean_st_ref_get(v___y_1474_);
v_numRefused_1512_ = lean_ctor_get(v___x_1511_, 7);
lean_inc(v_numRefused_1512_);
lean_dec(v___x_1511_);
v___x_1513_ = lean_st_ref_get(v___y_1474_);
v_refusal_x3f_1514_ = lean_ctor_get(v___x_1513_, 8);
lean_inc(v_refusal_x3f_1514_);
lean_dec(v___x_1513_);
v___x_1515_ = lean_box(0);
lean_inc(v_fst_1506_);
lean_inc(v_fst_1502_);
lean_inc(v_guard_x3f_1468_);
v___x_1516_ = l_Lean_Meta_Simp_Guarded_appGuard___redArg(v_guard_x3f_1468_, v_fst_1502_, v_fst_1506_, v___x_1515_, v_again_1510_, v___y_1475_);
if (lean_ptr_tag(v___x_1516_) == 0)
{
lean_object* v_a_1517_; lean_object* v___x_1518_; 
v_a_1517_ = lean_ctor_get(v___x_1516_, 0);
lean_inc(v_a_1517_);
lean_dec_ref_known(v___x_1516_, 1);
lean_inc(v_fst_1502_);
lean_inc_ref(v_w_1469_);
v___x_1518_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1469_, v_a_1517_, v_fst_1502_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_, v___y_1477_, v___y_1478_);
if (lean_ptr_tag(v___x_1518_) == 0)
{
lean_object* v_a_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; 
v_a_1519_ = lean_ctor_get(v___x_1518_, 0);
lean_inc_n(v_a_1519_, 2);
lean_dec_ref_known(v___x_1518_, 1);
v___x_1520_ = lean_array_get_size(v_fst_1506_);
v___x_1521_ = l_Lean_Meta_getFunInfoNArgs(v_a_1519_, v___x_1520_, v___y_1475_, v___y_1476_, v___y_1477_, v___y_1478_);
if (lean_ptr_tag(v___x_1521_) == 0)
{
lean_object* v_a_1522_; lean_object* v_paramInfo_1523_; lean_object* v___x_1525_; uint8_t v_isShared_1526_; uint8_t v_isSharedCheck_1587_; 
v_a_1522_ = lean_ctor_get(v___x_1521_, 0);
lean_inc(v_a_1522_);
lean_dec_ref_known(v___x_1521_, 1);
v_paramInfo_1523_ = lean_ctor_get(v_a_1522_, 0);
v_isSharedCheck_1587_ = !lean_is_exclusive(v_a_1522_);
if (v_isSharedCheck_1587_ == 0)
{
lean_object* v_unused_1588_; 
v_unused_1588_ = lean_ctor_get(v_a_1522_, 1);
lean_dec(v_unused_1588_);
v___x_1525_ = v_a_1522_;
v_isShared_1526_ = v_isSharedCheck_1587_;
goto v_resetjp_1524_;
}
else
{
lean_inc(v_paramInfo_1523_);
lean_dec(v_a_1522_);
v___x_1525_ = lean_box(0);
v_isShared_1526_ = v_isSharedCheck_1587_;
goto v_resetjp_1524_;
}
v_resetjp_1524_:
{
lean_object* v___x_1527_; lean_object* v___x_1528_; 
v___x_1527_ = lean_unsigned_to_nat(0u);
lean_inc(v_fst_1506_);
lean_inc_ref(v_w_1469_);
lean_inc(v_a_1519_);
lean_inc(v_guard_x3f_1468_);
v___x_1528_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12___redArg(v_guard_x3f_1468_, v_a_1519_, v_w_1469_, v_paramInfo_1523_, v___x_1520_, v___x_1527_, v_fst_1506_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_, v___y_1477_, v___y_1478_);
lean_dec_ref(v_paramInfo_1523_);
if (lean_ptr_tag(v___x_1528_) == 0)
{
lean_object* v_a_1529_; lean_object* v___x_1530_; uint8_t v___y_1532_; uint8_t v___y_1563_; lean_object* v_numRefused_1570_; uint8_t v___x_1571_; 
v_a_1529_ = lean_ctor_get(v___x_1528_, 0);
lean_inc(v_a_1529_);
lean_dec_ref_known(v___x_1528_, 1);
v___x_1530_ = lean_st_ref_get(v___y_1474_);
v_numRefused_1570_ = lean_ctor_get(v___x_1530_, 7);
lean_inc(v_numRefused_1570_);
lean_dec(v___x_1530_);
v___x_1571_ = lean_nat_dec_lt(v_numRefused_1512_, v_numRefused_1570_);
lean_dec(v_numRefused_1570_);
lean_dec(v_numRefused_1512_);
if (v___x_1571_ == 0)
{
lean_dec(v_refusal_x3f_1514_);
lean_del_object(v___x_1508_);
lean_dec(v_fst_1506_);
lean_del_object(v___x_1504_);
lean_dec(v_fst_1502_);
lean_dec(v_snd_1481_);
v___y_1563_ = v___x_1571_;
goto v___jp_1562_;
}
else
{
uint8_t v___x_1572_; 
v___x_1572_ = lean_expr_eqv(v_a_1519_, v_fst_1502_);
lean_dec(v_fst_1502_);
if (v___x_1572_ == 0)
{
lean_del_object(v___x_1525_);
lean_dec(v_fst_1506_);
lean_dec(v_snd_1481_);
v___y_1532_ = v_again_1510_;
goto v___jp_1531_;
}
else
{
lean_object* v___x_1573_; uint8_t v___x_1574_; 
v___x_1573_ = lean_array_get_size(v_a_1529_);
v___x_1574_ = lean_nat_dec_eq(v___x_1573_, v___x_1520_);
if (v___x_1574_ == 0)
{
uint8_t v___x_1575_; 
lean_del_object(v___x_1525_);
lean_dec(v_fst_1506_);
v___x_1575_ = lean_unbox(v_snd_1481_);
lean_dec(v_snd_1481_);
v___y_1532_ = v___x_1575_;
goto v___jp_1531_;
}
else
{
uint8_t v___x_1576_; 
v___x_1576_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___redArg(v_a_1529_, v_fst_1506_, v___x_1573_);
lean_dec(v_fst_1506_);
if (v___x_1576_ == 0)
{
uint8_t v___x_1577_; 
lean_del_object(v___x_1525_);
v___x_1577_ = lean_unbox(v_snd_1481_);
lean_dec(v_snd_1481_);
v___y_1532_ = v___x_1577_;
goto v___jp_1531_;
}
else
{
uint8_t v___x_1578_; 
lean_dec(v_refusal_x3f_1514_);
lean_del_object(v___x_1508_);
lean_del_object(v___x_1504_);
lean_dec(v_snd_1481_);
v___x_1578_ = 0;
v___y_1563_ = v___x_1578_;
goto v___jp_1562_;
}
}
}
}
v___jp_1531_:
{
lean_object* v___x_1533_; lean_object* v_cache_1534_; lean_object* v_hypCache_1535_; lean_object* v_congrCache_1536_; lean_object* v_dsimpCache_1537_; lean_object* v_usedTheorems_1538_; lean_object* v_numSteps_1539_; lean_object* v_diag_1540_; lean_object* v_numRefused_1541_; lean_object* v_resumeRewrite_x3f_1542_; lean_object* v_lastRewrite_x3f_1543_; lean_object* v_nextGuard_x3f_1544_; lean_object* v___x_1546_; uint8_t v_isShared_1547_; uint8_t v_isSharedCheck_1560_; 
v___x_1533_ = lean_st_ref_take(v___y_1474_);
v_cache_1534_ = lean_ctor_get(v___x_1533_, 0);
v_hypCache_1535_ = lean_ctor_get(v___x_1533_, 1);
v_congrCache_1536_ = lean_ctor_get(v___x_1533_, 2);
v_dsimpCache_1537_ = lean_ctor_get(v___x_1533_, 3);
v_usedTheorems_1538_ = lean_ctor_get(v___x_1533_, 4);
v_numSteps_1539_ = lean_ctor_get(v___x_1533_, 5);
v_diag_1540_ = lean_ctor_get(v___x_1533_, 6);
v_numRefused_1541_ = lean_ctor_get(v___x_1533_, 7);
v_resumeRewrite_x3f_1542_ = lean_ctor_get(v___x_1533_, 9);
v_lastRewrite_x3f_1543_ = lean_ctor_get(v___x_1533_, 10);
v_nextGuard_x3f_1544_ = lean_ctor_get(v___x_1533_, 11);
v_isSharedCheck_1560_ = !lean_is_exclusive(v___x_1533_);
if (v_isSharedCheck_1560_ == 0)
{
lean_object* v_unused_1561_; 
v_unused_1561_ = lean_ctor_get(v___x_1533_, 8);
lean_dec(v_unused_1561_);
v___x_1546_ = v___x_1533_;
v_isShared_1547_ = v_isSharedCheck_1560_;
goto v_resetjp_1545_;
}
else
{
lean_inc(v_nextGuard_x3f_1544_);
lean_inc(v_lastRewrite_x3f_1543_);
lean_inc(v_resumeRewrite_x3f_1542_);
lean_inc(v_numRefused_1541_);
lean_inc(v_diag_1540_);
lean_inc(v_numSteps_1539_);
lean_inc(v_usedTheorems_1538_);
lean_inc(v_dsimpCache_1537_);
lean_inc(v_congrCache_1536_);
lean_inc(v_hypCache_1535_);
lean_inc(v_cache_1534_);
lean_dec(v___x_1533_);
v___x_1546_ = lean_box(0);
v_isShared_1547_ = v_isSharedCheck_1560_;
goto v_resetjp_1545_;
}
v_resetjp_1545_:
{
lean_object* v___x_1549_; 
if (v_isShared_1547_ == 0)
{
lean_ctor_set(v___x_1546_, 8, v_refusal_x3f_1514_);
v___x_1549_ = v___x_1546_;
goto v_reusejp_1548_;
}
else
{
lean_object* v_reuseFailAlloc_1559_; 
v_reuseFailAlloc_1559_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_1559_, 0, v_cache_1534_);
lean_ctor_set(v_reuseFailAlloc_1559_, 1, v_hypCache_1535_);
lean_ctor_set(v_reuseFailAlloc_1559_, 2, v_congrCache_1536_);
lean_ctor_set(v_reuseFailAlloc_1559_, 3, v_dsimpCache_1537_);
lean_ctor_set(v_reuseFailAlloc_1559_, 4, v_usedTheorems_1538_);
lean_ctor_set(v_reuseFailAlloc_1559_, 5, v_numSteps_1539_);
lean_ctor_set(v_reuseFailAlloc_1559_, 6, v_diag_1540_);
lean_ctor_set(v_reuseFailAlloc_1559_, 7, v_numRefused_1541_);
lean_ctor_set(v_reuseFailAlloc_1559_, 8, v_refusal_x3f_1514_);
lean_ctor_set(v_reuseFailAlloc_1559_, 9, v_resumeRewrite_x3f_1542_);
lean_ctor_set(v_reuseFailAlloc_1559_, 10, v_lastRewrite_x3f_1543_);
lean_ctor_set(v_reuseFailAlloc_1559_, 11, v_nextGuard_x3f_1544_);
v___x_1549_ = v_reuseFailAlloc_1559_;
goto v_reusejp_1548_;
}
v_reusejp_1548_:
{
lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1553_; 
v___x_1550_ = lean_st_ref_put(v___y_1474_, v___x_1549_);
v___x_1551_ = lean_box(v___y_1532_);
if (v_isShared_1509_ == 0)
{
lean_ctor_set(v___x_1508_, 1, v___x_1551_);
lean_ctor_set(v___x_1508_, 0, v_a_1529_);
v___x_1553_ = v___x_1508_;
goto v_reusejp_1552_;
}
else
{
lean_object* v_reuseFailAlloc_1558_; 
v_reuseFailAlloc_1558_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1558_, 0, v_a_1529_);
lean_ctor_set(v_reuseFailAlloc_1558_, 1, v___x_1551_);
v___x_1553_ = v_reuseFailAlloc_1558_;
goto v_reusejp_1552_;
}
v_reusejp_1552_:
{
lean_object* v___x_1555_; 
if (v_isShared_1505_ == 0)
{
lean_ctor_set(v___x_1504_, 1, v___x_1553_);
lean_ctor_set(v___x_1504_, 0, v_a_1519_);
v___x_1555_ = v___x_1504_;
goto v_reusejp_1554_;
}
else
{
lean_object* v_reuseFailAlloc_1557_; 
v_reuseFailAlloc_1557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1557_, 0, v_a_1519_);
lean_ctor_set(v_reuseFailAlloc_1557_, 1, v___x_1553_);
v___x_1555_ = v_reuseFailAlloc_1557_;
goto v_reusejp_1554_;
}
v_reusejp_1554_:
{
v_a_1470_ = v___x_1555_;
goto _start;
}
}
}
}
}
v___jp_1562_:
{
lean_object* v___x_1564_; lean_object* v___x_1566_; 
v___x_1564_ = lean_box(v___y_1563_);
if (v_isShared_1526_ == 0)
{
lean_ctor_set(v___x_1525_, 1, v___x_1564_);
lean_ctor_set(v___x_1525_, 0, v_a_1529_);
v___x_1566_ = v___x_1525_;
goto v_reusejp_1565_;
}
else
{
lean_object* v_reuseFailAlloc_1569_; 
v_reuseFailAlloc_1569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1569_, 0, v_a_1529_);
lean_ctor_set(v_reuseFailAlloc_1569_, 1, v___x_1564_);
v___x_1566_ = v_reuseFailAlloc_1569_;
goto v_reusejp_1565_;
}
v_reusejp_1565_:
{
lean_object* v___x_1567_; 
v___x_1567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1567_, 0, v_a_1519_);
lean_ctor_set(v___x_1567_, 1, v___x_1566_);
v_a_1470_ = v___x_1567_;
goto _start;
}
}
}
else
{
lean_object* v_a_1579_; lean_object* v___x_1581_; uint8_t v_isShared_1582_; uint8_t v_isSharedCheck_1586_; 
lean_del_object(v___x_1525_);
lean_dec(v_a_1519_);
lean_dec(v_refusal_x3f_1514_);
lean_dec(v_numRefused_1512_);
lean_del_object(v___x_1508_);
lean_dec(v_fst_1506_);
lean_del_object(v___x_1504_);
lean_dec(v_fst_1502_);
lean_dec(v_snd_1481_);
lean_dec_ref(v_w_1469_);
lean_dec(v_guard_x3f_1468_);
v_a_1579_ = lean_ctor_get(v___x_1528_, 0);
v_isSharedCheck_1586_ = !lean_is_exclusive(v___x_1528_);
if (v_isSharedCheck_1586_ == 0)
{
v___x_1581_ = v___x_1528_;
v_isShared_1582_ = v_isSharedCheck_1586_;
goto v_resetjp_1580_;
}
else
{
lean_inc(v_a_1579_);
lean_dec(v___x_1528_);
v___x_1581_ = lean_box(0);
v_isShared_1582_ = v_isSharedCheck_1586_;
goto v_resetjp_1580_;
}
v_resetjp_1580_:
{
lean_object* v___x_1584_; 
if (v_isShared_1582_ == 0)
{
v___x_1584_ = v___x_1581_;
goto v_reusejp_1583_;
}
else
{
lean_object* v_reuseFailAlloc_1585_; 
v_reuseFailAlloc_1585_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1585_, 0, v_a_1579_);
v___x_1584_ = v_reuseFailAlloc_1585_;
goto v_reusejp_1583_;
}
v_reusejp_1583_:
{
return v___x_1584_;
}
}
}
}
}
else
{
lean_object* v_a_1589_; lean_object* v___x_1591_; uint8_t v_isShared_1592_; uint8_t v_isSharedCheck_1596_; 
lean_dec(v_a_1519_);
lean_dec(v_refusal_x3f_1514_);
lean_dec(v_numRefused_1512_);
lean_del_object(v___x_1508_);
lean_dec(v_fst_1506_);
lean_del_object(v___x_1504_);
lean_dec(v_fst_1502_);
lean_dec(v_snd_1481_);
lean_dec_ref(v_w_1469_);
lean_dec(v_guard_x3f_1468_);
v_a_1589_ = lean_ctor_get(v___x_1521_, 0);
v_isSharedCheck_1596_ = !lean_is_exclusive(v___x_1521_);
if (v_isSharedCheck_1596_ == 0)
{
v___x_1591_ = v___x_1521_;
v_isShared_1592_ = v_isSharedCheck_1596_;
goto v_resetjp_1590_;
}
else
{
lean_inc(v_a_1589_);
lean_dec(v___x_1521_);
v___x_1591_ = lean_box(0);
v_isShared_1592_ = v_isSharedCheck_1596_;
goto v_resetjp_1590_;
}
v_resetjp_1590_:
{
lean_object* v___x_1594_; 
if (v_isShared_1592_ == 0)
{
v___x_1594_ = v___x_1591_;
goto v_reusejp_1593_;
}
else
{
lean_object* v_reuseFailAlloc_1595_; 
v_reuseFailAlloc_1595_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1595_, 0, v_a_1589_);
v___x_1594_ = v_reuseFailAlloc_1595_;
goto v_reusejp_1593_;
}
v_reusejp_1593_:
{
return v___x_1594_;
}
}
}
}
else
{
lean_object* v_a_1597_; lean_object* v___x_1599_; uint8_t v_isShared_1600_; uint8_t v_isSharedCheck_1604_; 
lean_dec(v_refusal_x3f_1514_);
lean_dec(v_numRefused_1512_);
lean_del_object(v___x_1508_);
lean_dec(v_fst_1506_);
lean_del_object(v___x_1504_);
lean_dec(v_fst_1502_);
lean_dec(v_snd_1481_);
lean_dec_ref(v_w_1469_);
lean_dec(v_guard_x3f_1468_);
v_a_1597_ = lean_ctor_get(v___x_1518_, 0);
v_isSharedCheck_1604_ = !lean_is_exclusive(v___x_1518_);
if (v_isSharedCheck_1604_ == 0)
{
v___x_1599_ = v___x_1518_;
v_isShared_1600_ = v_isSharedCheck_1604_;
goto v_resetjp_1598_;
}
else
{
lean_inc(v_a_1597_);
lean_dec(v___x_1518_);
v___x_1599_ = lean_box(0);
v_isShared_1600_ = v_isSharedCheck_1604_;
goto v_resetjp_1598_;
}
v_resetjp_1598_:
{
lean_object* v___x_1602_; 
if (v_isShared_1600_ == 0)
{
v___x_1602_ = v___x_1599_;
goto v_reusejp_1601_;
}
else
{
lean_object* v_reuseFailAlloc_1603_; 
v_reuseFailAlloc_1603_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1603_, 0, v_a_1597_);
v___x_1602_ = v_reuseFailAlloc_1603_;
goto v_reusejp_1601_;
}
v_reusejp_1601_:
{
return v___x_1602_;
}
}
}
}
else
{
lean_object* v_a_1605_; lean_object* v___x_1607_; uint8_t v_isShared_1608_; uint8_t v_isSharedCheck_1612_; 
lean_dec(v_refusal_x3f_1514_);
lean_dec(v_numRefused_1512_);
lean_del_object(v___x_1508_);
lean_dec(v_fst_1506_);
lean_del_object(v___x_1504_);
lean_dec(v_fst_1502_);
lean_dec(v_snd_1481_);
lean_dec_ref(v_w_1469_);
lean_dec(v_guard_x3f_1468_);
v_a_1605_ = lean_ctor_get(v___x_1516_, 0);
v_isSharedCheck_1612_ = !lean_is_exclusive(v___x_1516_);
if (v_isSharedCheck_1612_ == 0)
{
v___x_1607_ = v___x_1516_;
v_isShared_1608_ = v_isSharedCheck_1612_;
goto v_resetjp_1606_;
}
else
{
lean_inc(v_a_1605_);
lean_dec(v___x_1516_);
v___x_1607_ = lean_box(0);
v_isShared_1608_ = v_isSharedCheck_1612_;
goto v_resetjp_1606_;
}
v_resetjp_1606_:
{
lean_object* v___x_1610_; 
if (v_isShared_1608_ == 0)
{
v___x_1610_ = v___x_1607_;
goto v_reusejp_1609_;
}
else
{
lean_object* v_reuseFailAlloc_1611_; 
v_reuseFailAlloc_1611_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1611_, 0, v_a_1605_);
v___x_1610_ = v_reuseFailAlloc_1611_;
goto v_reusejp_1609_;
}
v_reusejp_1609_:
{
return v___x_1610_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded(lean_object* v_w_1617_, lean_object* v_guard_x3f_1618_, lean_object* v_f_1619_, lean_object* v_args_1620_, lean_object* v_a_1621_, lean_object* v_a_1622_, lean_object* v_a_1623_, lean_object* v_a_1624_, lean_object* v_a_1625_, lean_object* v_a_1626_, lean_object* v_a_1627_, lean_object* v_a_1628_){
_start:
{
uint8_t v_again_1630_; lean_object* v___x_1631_; lean_object* v___x_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; 
v_again_1630_ = 1;
v___x_1631_ = lean_box(v_again_1630_);
v___x_1632_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1632_, 0, v_args_1620_);
lean_ctor_set(v___x_1632_, 1, v___x_1631_);
v___x_1633_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1633_, 0, v_f_1619_);
lean_ctor_set(v___x_1633_, 1, v___x_1632_);
v___x_1634_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___redArg(v_guard_x3f_1618_, v_w_1617_, v___x_1633_, v_a_1621_, v_a_1622_, v_a_1623_, v_a_1624_, v_a_1625_, v_a_1626_, v_a_1627_, v_a_1628_);
if (lean_ptr_tag(v___x_1634_) == 0)
{
lean_object* v_a_1635_; lean_object* v___x_1637_; uint8_t v_isShared_1638_; uint8_t v_isSharedCheck_1653_; 
v_a_1635_ = lean_ctor_get(v___x_1634_, 0);
v_isSharedCheck_1653_ = !lean_is_exclusive(v___x_1634_);
if (v_isSharedCheck_1653_ == 0)
{
v___x_1637_ = v___x_1634_;
v_isShared_1638_ = v_isSharedCheck_1653_;
goto v_resetjp_1636_;
}
else
{
lean_inc(v_a_1635_);
lean_dec(v___x_1634_);
v___x_1637_ = lean_box(0);
v_isShared_1638_ = v_isSharedCheck_1653_;
goto v_resetjp_1636_;
}
v_resetjp_1636_:
{
lean_object* v_snd_1639_; lean_object* v_fst_1640_; lean_object* v_fst_1641_; lean_object* v___x_1643_; uint8_t v_isShared_1644_; uint8_t v_isSharedCheck_1651_; 
v_snd_1639_ = lean_ctor_get(v_a_1635_, 1);
lean_inc(v_snd_1639_);
v_fst_1640_ = lean_ctor_get(v_a_1635_, 0);
lean_inc(v_fst_1640_);
lean_dec(v_a_1635_);
v_fst_1641_ = lean_ctor_get(v_snd_1639_, 0);
v_isSharedCheck_1651_ = !lean_is_exclusive(v_snd_1639_);
if (v_isSharedCheck_1651_ == 0)
{
lean_object* v_unused_1652_; 
v_unused_1652_ = lean_ctor_get(v_snd_1639_, 1);
lean_dec(v_unused_1652_);
v___x_1643_ = v_snd_1639_;
v_isShared_1644_ = v_isSharedCheck_1651_;
goto v_resetjp_1642_;
}
else
{
lean_inc(v_fst_1641_);
lean_dec(v_snd_1639_);
v___x_1643_ = lean_box(0);
v_isShared_1644_ = v_isSharedCheck_1651_;
goto v_resetjp_1642_;
}
v_resetjp_1642_:
{
lean_object* v___x_1646_; 
if (v_isShared_1644_ == 0)
{
lean_ctor_set(v___x_1643_, 1, v_fst_1641_);
lean_ctor_set(v___x_1643_, 0, v_fst_1640_);
v___x_1646_ = v___x_1643_;
goto v_reusejp_1645_;
}
else
{
lean_object* v_reuseFailAlloc_1650_; 
v_reuseFailAlloc_1650_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1650_, 0, v_fst_1640_);
lean_ctor_set(v_reuseFailAlloc_1650_, 1, v_fst_1641_);
v___x_1646_ = v_reuseFailAlloc_1650_;
goto v_reusejp_1645_;
}
v_reusejp_1645_:
{
lean_object* v___x_1648_; 
if (v_isShared_1638_ == 0)
{
lean_ctor_set(v___x_1637_, 0, v___x_1646_);
v___x_1648_ = v___x_1637_;
goto v_reusejp_1647_;
}
else
{
lean_object* v_reuseFailAlloc_1649_; 
v_reuseFailAlloc_1649_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1649_, 0, v___x_1646_);
v___x_1648_ = v_reuseFailAlloc_1649_;
goto v_reusejp_1647_;
}
v_reusejp_1647_:
{
return v___x_1648_;
}
}
}
}
}
else
{
lean_object* v_a_1654_; lean_object* v___x_1656_; uint8_t v_isShared_1657_; uint8_t v_isSharedCheck_1661_; 
v_a_1654_ = lean_ctor_get(v___x_1634_, 0);
v_isSharedCheck_1661_ = !lean_is_exclusive(v___x_1634_);
if (v_isSharedCheck_1661_ == 0)
{
v___x_1656_ = v___x_1634_;
v_isShared_1657_ = v_isSharedCheck_1661_;
goto v_resetjp_1655_;
}
else
{
lean_inc(v_a_1654_);
lean_dec(v___x_1634_);
v___x_1656_ = lean_box(0);
v_isShared_1657_ = v_isSharedCheck_1661_;
goto v_resetjp_1655_;
}
v_resetjp_1655_:
{
lean_object* v___x_1659_; 
if (v_isShared_1657_ == 0)
{
v___x_1659_ = v___x_1656_;
goto v_reusejp_1658_;
}
else
{
lean_object* v_reuseFailAlloc_1660_; 
v_reuseFailAlloc_1660_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1660_, 0, v_a_1654_);
v___x_1659_ = v_reuseFailAlloc_1660_;
goto v_reusejp_1658_;
}
v_reusejp_1658_:
{
return v___x_1659_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___redArg(lean_object* v_guard_x3f_1662_, lean_object* v_a_1663_, lean_object* v_args_1664_, lean_object* v_w_1665_, lean_object* v_upperBound_1666_, lean_object* v_infosNew_1667_, lean_object* v_a_1668_, lean_object* v_b_1669_, lean_object* v___y_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_){
_start:
{
lean_object* v_a_1680_; uint8_t v___x_1684_; 
v___x_1684_ = lean_nat_dec_lt(v_a_1668_, v_upperBound_1666_);
if (v___x_1684_ == 0)
{
lean_object* v___x_1685_; 
lean_dec(v_a_1668_);
lean_dec_ref(v_w_1665_);
lean_dec_ref(v_a_1663_);
lean_dec(v_guard_x3f_1662_);
v___x_1685_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1685_, 0, v_b_1669_);
return v___x_1685_;
}
else
{
uint8_t v_skipInstances_1686_; uint8_t v___x_1687_; lean_object* v___x_1688_; 
v_skipInstances_1686_ = lean_ctor_get_uint8(v_w_1665_, sizeof(void*)*2 + 1);
v___x_1687_ = 0;
v___x_1688_ = l_Lean_instInhabitedExpr;
if (v_skipInstances_1686_ == 0)
{
goto v___jp_1689_;
}
else
{
lean_object* v___x_1713_; uint8_t v___x_1714_; 
v___x_1713_ = lean_array_get_size(v_infosNew_1667_);
v___x_1714_ = lean_nat_dec_lt(v_a_1668_, v___x_1713_);
if (v___x_1714_ == 0)
{
goto v___jp_1689_;
}
else
{
lean_object* v___x_1715_; uint8_t v_isInstance_1716_; 
v___x_1715_ = lean_array_fget_borrowed(v_infosNew_1667_, v_a_1668_);
v_isInstance_1716_ = lean_ctor_get_uint8(v___x_1715_, sizeof(void*)*1 + 4);
if (v_isInstance_1716_ == 0)
{
goto v___jp_1689_;
}
else
{
v_a_1680_ = v_b_1669_;
goto v___jp_1679_;
}
}
}
v___jp_1689_:
{
lean_object* v___x_1690_; lean_object* v___x_1691_; 
lean_inc(v_a_1668_);
v___x_1690_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1690_, 0, v_a_1668_);
lean_inc_ref(v_b_1669_);
lean_inc_ref(v_a_1663_);
lean_inc(v_guard_x3f_1662_);
v___x_1691_ = l_Lean_Meta_Simp_Guarded_appGuard___redArg(v_guard_x3f_1662_, v_a_1663_, v_b_1669_, v___x_1690_, v___x_1687_, v___y_1674_);
if (lean_ptr_tag(v___x_1691_) == 0)
{
lean_object* v_a_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; 
v_a_1692_ = lean_ctor_get(v___x_1691_, 0);
lean_inc(v_a_1692_);
lean_dec_ref_known(v___x_1691_, 1);
v___x_1693_ = lean_array_get_borrowed(v___x_1688_, v_args_1664_, v_a_1668_);
lean_inc(v___x_1693_);
lean_inc_ref(v_w_1665_);
v___x_1694_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1665_, v_a_1692_, v___x_1693_, v___y_1670_, v___y_1671_, v___y_1672_, v___y_1673_, v___y_1674_, v___y_1675_, v___y_1676_, v___y_1677_);
if (lean_ptr_tag(v___x_1694_) == 0)
{
lean_object* v_a_1695_; lean_object* v___x_1696_; 
v_a_1695_ = lean_ctor_get(v___x_1694_, 0);
lean_inc(v_a_1695_);
lean_dec_ref_known(v___x_1694_, 1);
v___x_1696_ = lean_array_set(v_b_1669_, v_a_1668_, v_a_1695_);
v_a_1680_ = v___x_1696_;
goto v___jp_1679_;
}
else
{
lean_object* v_a_1697_; lean_object* v___x_1699_; uint8_t v_isShared_1700_; uint8_t v_isSharedCheck_1704_; 
lean_dec_ref(v_b_1669_);
lean_dec(v_a_1668_);
lean_dec_ref(v_w_1665_);
lean_dec_ref(v_a_1663_);
lean_dec(v_guard_x3f_1662_);
v_a_1697_ = lean_ctor_get(v___x_1694_, 0);
v_isSharedCheck_1704_ = !lean_is_exclusive(v___x_1694_);
if (v_isSharedCheck_1704_ == 0)
{
v___x_1699_ = v___x_1694_;
v_isShared_1700_ = v_isSharedCheck_1704_;
goto v_resetjp_1698_;
}
else
{
lean_inc(v_a_1697_);
lean_dec(v___x_1694_);
v___x_1699_ = lean_box(0);
v_isShared_1700_ = v_isSharedCheck_1704_;
goto v_resetjp_1698_;
}
v_resetjp_1698_:
{
lean_object* v___x_1702_; 
if (v_isShared_1700_ == 0)
{
v___x_1702_ = v___x_1699_;
goto v_reusejp_1701_;
}
else
{
lean_object* v_reuseFailAlloc_1703_; 
v_reuseFailAlloc_1703_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1703_, 0, v_a_1697_);
v___x_1702_ = v_reuseFailAlloc_1703_;
goto v_reusejp_1701_;
}
v_reusejp_1701_:
{
return v___x_1702_;
}
}
}
}
else
{
lean_object* v_a_1705_; lean_object* v___x_1707_; uint8_t v_isShared_1708_; uint8_t v_isSharedCheck_1712_; 
lean_dec_ref(v_b_1669_);
lean_dec(v_a_1668_);
lean_dec_ref(v_w_1665_);
lean_dec_ref(v_a_1663_);
lean_dec(v_guard_x3f_1662_);
v_a_1705_ = lean_ctor_get(v___x_1691_, 0);
v_isSharedCheck_1712_ = !lean_is_exclusive(v___x_1691_);
if (v_isSharedCheck_1712_ == 0)
{
v___x_1707_ = v___x_1691_;
v_isShared_1708_ = v_isSharedCheck_1712_;
goto v_resetjp_1706_;
}
else
{
lean_inc(v_a_1705_);
lean_dec(v___x_1691_);
v___x_1707_ = lean_box(0);
v_isShared_1708_ = v_isSharedCheck_1712_;
goto v_resetjp_1706_;
}
v_resetjp_1706_:
{
lean_object* v___x_1710_; 
if (v_isShared_1708_ == 0)
{
v___x_1710_ = v___x_1707_;
goto v_reusejp_1709_;
}
else
{
lean_object* v_reuseFailAlloc_1711_; 
v_reuseFailAlloc_1711_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1711_, 0, v_a_1705_);
v___x_1710_ = v_reuseFailAlloc_1711_;
goto v_reusejp_1709_;
}
v_reusejp_1709_:
{
return v___x_1710_;
}
}
}
}
}
v___jp_1679_:
{
lean_object* v___x_1681_; lean_object* v___x_1682_; 
v___x_1681_ = lean_unsigned_to_nat(1u);
v___x_1682_ = lean_nat_add(v_a_1668_, v___x_1681_);
lean_dec(v_a_1668_);
v_a_1668_ = v___x_1682_;
v_b_1669_ = v_a_1680_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp(lean_object* v_w_1717_, lean_object* v_guard_x3f_1718_, lean_object* v_e_1719_, lean_object* v_a_1720_, lean_object* v_a_1721_, lean_object* v_a_1722_, lean_object* v_a_1723_, lean_object* v_a_1724_, lean_object* v_a_1725_, lean_object* v_a_1726_, lean_object* v_a_1727_){
_start:
{
lean_object* v___y_1730_; lean_object* v___y_1731_; lean_object* v___y_1732_; lean_object* v___y_1733_; lean_object* v___y_1734_; lean_object* v___y_1735_; lean_object* v___y_1736_; lean_object* v___y_1737_; lean_object* v___y_1738_; lean_object* v___y_1739_; lean_object* v___y_1743_; lean_object* v___y_1744_; lean_object* v___y_1745_; lean_object* v___y_1746_; lean_object* v___y_1747_; lean_object* v___y_1748_; lean_object* v___y_1749_; lean_object* v___y_1750_; lean_object* v___y_1751_; lean_object* v___y_1752_; lean_object* v___y_1753_; lean_object* v___y_1754_; lean_object* v___y_1755_; lean_object* v___y_1756_; lean_object* v___y_1793_; lean_object* v___y_1794_; lean_object* v___y_1795_; lean_object* v___y_1796_; lean_object* v___y_1797_; lean_object* v___y_1798_; lean_object* v___y_1799_; lean_object* v___y_1800_; lean_object* v___y_1801_; lean_object* v___y_1802_; lean_object* v___y_1803_; lean_object* v___y_1804_; lean_object* v___y_1805_; lean_object* v___y_1806_; lean_object* v___y_1822_; lean_object* v___y_1823_; lean_object* v___y_1824_; lean_object* v___y_1825_; lean_object* v___y_1826_; lean_object* v___y_1827_; lean_object* v___y_1828_; lean_object* v_infosNew_1829_; lean_object* v___y_1830_; lean_object* v___y_1831_; lean_object* v___y_1832_; lean_object* v___y_1833_; lean_object* v___y_1834_; lean_object* v___y_1835_; lean_object* v___y_1836_; lean_object* v___y_1837_; lean_object* v_f_1856_; lean_object* v_args_1857_; lean_object* v___y_1858_; lean_object* v___y_1859_; lean_object* v___y_1860_; lean_object* v___y_1861_; lean_object* v___y_1862_; lean_object* v___y_1863_; lean_object* v___y_1864_; lean_object* v___y_1865_; lean_object* v___x_1907_; uint8_t v___x_1908_; 
v___x_1907_ = l_Lean_Expr_getAppFn(v_e_1719_);
v___x_1908_ = l_Lean_Expr_isApp(v_e_1719_);
if (v___x_1908_ == 0)
{
lean_object* v___x_1909_; 
v___x_1909_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___closed__0));
v_f_1856_ = v___x_1907_;
v_args_1857_ = v___x_1909_;
v___y_1858_ = v_a_1720_;
v___y_1859_ = v_a_1721_;
v___y_1860_ = v_a_1722_;
v___y_1861_ = v_a_1723_;
v___y_1862_ = v_a_1724_;
v___y_1863_ = v_a_1725_;
v___y_1864_ = v_a_1726_;
v___y_1865_ = v_a_1727_;
goto v___jp_1855_;
}
else
{
lean_object* v___x_1910_; lean_object* v___x_1911_; 
v___x_1910_ = l_Lean_Expr_getAppNumArgs(v_e_1719_);
v___x_1911_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1910_, v_e_1719_);
lean_dec(v___x_1910_);
v_f_1856_ = v___x_1907_;
v_args_1857_ = v___x_1911_;
v___y_1858_ = v_a_1720_;
v___y_1859_ = v_a_1721_;
v___y_1860_ = v_a_1722_;
v___y_1861_ = v_a_1723_;
v___y_1862_ = v_a_1724_;
v___y_1863_ = v_a_1725_;
v___y_1864_ = v_a_1726_;
v___y_1865_ = v_a_1727_;
goto v___jp_1855_;
}
v___jp_1729_:
{
lean_object* v___x_1740_; lean_object* v___x_1741_; 
v___x_1740_ = l_Lean_mkAppN(v___y_1732_, v___y_1737_);
lean_dec_ref(v___y_1737_);
v___x_1741_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1717_, v_guard_x3f_1718_, v___x_1740_, v___y_1734_, v___y_1733_, v___y_1736_, v___y_1731_, v___y_1730_, v___y_1735_, v___y_1739_, v___y_1738_);
return v___x_1741_;
}
v___jp_1742_:
{
if (!lean_is_scalar(v___y_1755_))
{
lean_object* v___x_1757_; lean_object* v_cache_1758_; lean_object* v_hypCache_1759_; lean_object* v_congrCache_1760_; lean_object* v_dsimpCache_1761_; lean_object* v_usedTheorems_1762_; lean_object* v_numSteps_1763_; lean_object* v_diag_1764_; lean_object* v_numRefused_1765_; lean_object* v_resumeRewrite_x3f_1766_; lean_object* v_lastRewrite_x3f_1767_; lean_object* v_nextGuard_x3f_1768_; lean_object* v___x_1770_; uint8_t v_isShared_1771_; uint8_t v_isSharedCheck_1790_; 
lean_dec_ref_known(v___y_1755_, 1);
lean_dec_ref(v___y_1754_);
lean_dec_ref(v___y_1750_);
v___x_1757_ = lean_st_ref_take(v___y_1749_);
v_cache_1758_ = lean_ctor_get(v___x_1757_, 0);
v_hypCache_1759_ = lean_ctor_get(v___x_1757_, 1);
v_congrCache_1760_ = lean_ctor_get(v___x_1757_, 2);
v_dsimpCache_1761_ = lean_ctor_get(v___x_1757_, 3);
v_usedTheorems_1762_ = lean_ctor_get(v___x_1757_, 4);
v_numSteps_1763_ = lean_ctor_get(v___x_1757_, 5);
v_diag_1764_ = lean_ctor_get(v___x_1757_, 6);
v_numRefused_1765_ = lean_ctor_get(v___x_1757_, 7);
v_resumeRewrite_x3f_1766_ = lean_ctor_get(v___x_1757_, 9);
v_lastRewrite_x3f_1767_ = lean_ctor_get(v___x_1757_, 10);
v_nextGuard_x3f_1768_ = lean_ctor_get(v___x_1757_, 11);
v_isSharedCheck_1790_ = !lean_is_exclusive(v___x_1757_);
if (v_isSharedCheck_1790_ == 0)
{
lean_object* v_unused_1791_; 
v_unused_1791_ = lean_ctor_get(v___x_1757_, 8);
lean_dec(v_unused_1791_);
v___x_1770_ = v___x_1757_;
v_isShared_1771_ = v_isSharedCheck_1790_;
goto v_resetjp_1769_;
}
else
{
lean_inc(v_nextGuard_x3f_1768_);
lean_inc(v_lastRewrite_x3f_1767_);
lean_inc(v_resumeRewrite_x3f_1766_);
lean_inc(v_numRefused_1765_);
lean_inc(v_diag_1764_);
lean_inc(v_numSteps_1763_);
lean_inc(v_usedTheorems_1762_);
lean_inc(v_dsimpCache_1761_);
lean_inc(v_congrCache_1760_);
lean_inc(v_hypCache_1759_);
lean_inc(v_cache_1758_);
lean_dec(v___x_1757_);
v___x_1770_ = lean_box(0);
v_isShared_1771_ = v_isSharedCheck_1790_;
goto v_resetjp_1769_;
}
v_resetjp_1769_:
{
lean_object* v___x_1773_; 
if (v_isShared_1771_ == 0)
{
lean_ctor_set(v___x_1770_, 8, v___y_1746_);
v___x_1773_ = v___x_1770_;
goto v_reusejp_1772_;
}
else
{
lean_object* v_reuseFailAlloc_1789_; 
v_reuseFailAlloc_1789_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_1789_, 0, v_cache_1758_);
lean_ctor_set(v_reuseFailAlloc_1789_, 1, v_hypCache_1759_);
lean_ctor_set(v_reuseFailAlloc_1789_, 2, v_congrCache_1760_);
lean_ctor_set(v_reuseFailAlloc_1789_, 3, v_dsimpCache_1761_);
lean_ctor_set(v_reuseFailAlloc_1789_, 4, v_usedTheorems_1762_);
lean_ctor_set(v_reuseFailAlloc_1789_, 5, v_numSteps_1763_);
lean_ctor_set(v_reuseFailAlloc_1789_, 6, v_diag_1764_);
lean_ctor_set(v_reuseFailAlloc_1789_, 7, v_numRefused_1765_);
lean_ctor_set(v_reuseFailAlloc_1789_, 8, v___y_1746_);
lean_ctor_set(v_reuseFailAlloc_1789_, 9, v_resumeRewrite_x3f_1766_);
lean_ctor_set(v_reuseFailAlloc_1789_, 10, v_lastRewrite_x3f_1767_);
lean_ctor_set(v_reuseFailAlloc_1789_, 11, v_nextGuard_x3f_1768_);
v___x_1773_ = v_reuseFailAlloc_1789_;
goto v_reusejp_1772_;
}
v_reusejp_1772_:
{
lean_object* v___x_1774_; lean_object* v___x_1775_; 
v___x_1774_ = lean_st_ref_put(v___y_1749_, v___x_1773_);
lean_inc(v_guard_x3f_1718_);
lean_inc_ref(v_w_1717_);
v___x_1775_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded(v_w_1717_, v_guard_x3f_1718_, v___y_1745_, v___y_1743_, v___y_1752_, v___y_1751_, v___y_1753_, v___y_1749_, v___y_1748_, v___y_1744_, v___y_1747_, v___y_1756_);
if (lean_ptr_tag(v___x_1775_) == 0)
{
lean_object* v_a_1776_; lean_object* v_fst_1777_; lean_object* v_snd_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; 
v_a_1776_ = lean_ctor_get(v___x_1775_, 0);
lean_inc(v_a_1776_);
lean_dec_ref_known(v___x_1775_, 1);
v_fst_1777_ = lean_ctor_get(v_a_1776_, 0);
lean_inc(v_fst_1777_);
v_snd_1778_ = lean_ctor_get(v_a_1776_, 1);
lean_inc(v_snd_1778_);
lean_dec(v_a_1776_);
v___x_1779_ = l_Lean_mkAppN(v_fst_1777_, v_snd_1778_);
lean_dec(v_snd_1778_);
v___x_1780_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1717_, v_guard_x3f_1718_, v___x_1779_, v___y_1752_, v___y_1751_, v___y_1753_, v___y_1749_, v___y_1748_, v___y_1744_, v___y_1747_, v___y_1756_);
return v___x_1780_;
}
else
{
lean_object* v_a_1781_; lean_object* v___x_1783_; uint8_t v_isShared_1784_; uint8_t v_isSharedCheck_1788_; 
lean_dec(v_guard_x3f_1718_);
lean_dec_ref(v_w_1717_);
v_a_1781_ = lean_ctor_get(v___x_1775_, 0);
v_isSharedCheck_1788_ = !lean_is_exclusive(v___x_1775_);
if (v_isSharedCheck_1788_ == 0)
{
v___x_1783_ = v___x_1775_;
v_isShared_1784_ = v_isSharedCheck_1788_;
goto v_resetjp_1782_;
}
else
{
lean_inc(v_a_1781_);
lean_dec(v___x_1775_);
v___x_1783_ = lean_box(0);
v_isShared_1784_ = v_isSharedCheck_1788_;
goto v_resetjp_1782_;
}
v_resetjp_1782_:
{
lean_object* v___x_1786_; 
if (v_isShared_1784_ == 0)
{
v___x_1786_ = v___x_1783_;
goto v_reusejp_1785_;
}
else
{
lean_object* v_reuseFailAlloc_1787_; 
v_reuseFailAlloc_1787_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1787_, 0, v_a_1781_);
v___x_1786_ = v_reuseFailAlloc_1787_;
goto v_reusejp_1785_;
}
v_reusejp_1785_:
{
return v___x_1786_;
}
}
}
}
}
}
else
{
lean_dec(v___y_1746_);
lean_dec_ref(v___y_1745_);
lean_dec_ref(v___y_1743_);
v___y_1730_ = v___y_1748_;
v___y_1731_ = v___y_1749_;
v___y_1732_ = v___y_1750_;
v___y_1733_ = v___y_1751_;
v___y_1734_ = v___y_1752_;
v___y_1735_ = v___y_1744_;
v___y_1736_ = v___y_1753_;
v___y_1737_ = v___y_1754_;
v___y_1738_ = v___y_1756_;
v___y_1739_ = v___y_1747_;
goto v___jp_1729_;
}
}
v___jp_1792_:
{
lean_object* v___x_1807_; 
lean_inc_ref(v___y_1805_);
lean_inc_ref(v___y_1801_);
lean_inc_ref(v___y_1793_);
lean_inc_ref(v___y_1795_);
v___x_1807_ = l_Lean_Meta_Simp_Guarded_checkInstanceArgs(v___y_1795_, v___y_1793_, v___y_1801_, v___y_1805_, v___y_1799_, v___y_1794_, v___y_1797_, v___y_1806_);
if (lean_ptr_tag(v___x_1807_) == 0)
{
lean_object* v_a_1808_; uint8_t v___x_1809_; 
v_a_1808_ = lean_ctor_get(v___x_1807_, 0);
lean_inc(v_a_1808_);
lean_dec_ref_known(v___x_1807_, 1);
v___x_1809_ = lean_expr_eqv(v___y_1801_, v___y_1795_);
if (v___x_1809_ == 0)
{
lean_dec(v___y_1798_);
v___y_1743_ = v___y_1793_;
v___y_1744_ = v___y_1794_;
v___y_1745_ = v___y_1795_;
v___y_1746_ = v___y_1796_;
v___y_1747_ = v___y_1797_;
v___y_1748_ = v___y_1799_;
v___y_1749_ = v___y_1800_;
v___y_1750_ = v___y_1801_;
v___y_1751_ = v___y_1802_;
v___y_1752_ = v___y_1803_;
v___y_1753_ = v___y_1804_;
v___y_1754_ = v___y_1805_;
v___y_1755_ = v_a_1808_;
v___y_1756_ = v___y_1806_;
goto v___jp_1742_;
}
else
{
lean_object* v___x_1810_; uint8_t v___x_1811_; 
v___x_1810_ = lean_array_get_size(v___y_1805_);
v___x_1811_ = lean_nat_dec_eq(v___x_1810_, v___y_1798_);
lean_dec(v___y_1798_);
if (v___x_1811_ == 0)
{
v___y_1743_ = v___y_1793_;
v___y_1744_ = v___y_1794_;
v___y_1745_ = v___y_1795_;
v___y_1746_ = v___y_1796_;
v___y_1747_ = v___y_1797_;
v___y_1748_ = v___y_1799_;
v___y_1749_ = v___y_1800_;
v___y_1750_ = v___y_1801_;
v___y_1751_ = v___y_1802_;
v___y_1752_ = v___y_1803_;
v___y_1753_ = v___y_1804_;
v___y_1754_ = v___y_1805_;
v___y_1755_ = v_a_1808_;
v___y_1756_ = v___y_1806_;
goto v___jp_1742_;
}
else
{
uint8_t v___x_1812_; 
v___x_1812_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___redArg(v___y_1805_, v___y_1793_, v___x_1810_);
if (v___x_1812_ == 0)
{
v___y_1743_ = v___y_1793_;
v___y_1744_ = v___y_1794_;
v___y_1745_ = v___y_1795_;
v___y_1746_ = v___y_1796_;
v___y_1747_ = v___y_1797_;
v___y_1748_ = v___y_1799_;
v___y_1749_ = v___y_1800_;
v___y_1750_ = v___y_1801_;
v___y_1751_ = v___y_1802_;
v___y_1752_ = v___y_1803_;
v___y_1753_ = v___y_1804_;
v___y_1754_ = v___y_1805_;
v___y_1755_ = v_a_1808_;
v___y_1756_ = v___y_1806_;
goto v___jp_1742_;
}
else
{
lean_dec(v_a_1808_);
lean_dec(v___y_1796_);
lean_dec_ref(v___y_1795_);
lean_dec_ref(v___y_1793_);
v___y_1730_ = v___y_1799_;
v___y_1731_ = v___y_1800_;
v___y_1732_ = v___y_1801_;
v___y_1733_ = v___y_1802_;
v___y_1734_ = v___y_1803_;
v___y_1735_ = v___y_1794_;
v___y_1736_ = v___y_1804_;
v___y_1737_ = v___y_1805_;
v___y_1738_ = v___y_1806_;
v___y_1739_ = v___y_1797_;
goto v___jp_1729_;
}
}
}
}
else
{
lean_object* v_a_1813_; lean_object* v___x_1815_; uint8_t v_isShared_1816_; uint8_t v_isSharedCheck_1820_; 
lean_dec_ref(v___y_1805_);
lean_dec_ref(v___y_1801_);
lean_dec(v___y_1798_);
lean_dec(v___y_1796_);
lean_dec_ref(v___y_1795_);
lean_dec_ref(v___y_1793_);
lean_dec(v_guard_x3f_1718_);
lean_dec_ref(v_w_1717_);
v_a_1813_ = lean_ctor_get(v___x_1807_, 0);
v_isSharedCheck_1820_ = !lean_is_exclusive(v___x_1807_);
if (v_isSharedCheck_1820_ == 0)
{
v___x_1815_ = v___x_1807_;
v_isShared_1816_ = v_isSharedCheck_1820_;
goto v_resetjp_1814_;
}
else
{
lean_inc(v_a_1813_);
lean_dec(v___x_1807_);
v___x_1815_ = lean_box(0);
v_isShared_1816_ = v_isSharedCheck_1820_;
goto v_resetjp_1814_;
}
v_resetjp_1814_:
{
lean_object* v___x_1818_; 
if (v_isShared_1816_ == 0)
{
v___x_1818_ = v___x_1815_;
goto v_reusejp_1817_;
}
else
{
lean_object* v_reuseFailAlloc_1819_; 
v_reuseFailAlloc_1819_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1819_, 0, v_a_1813_);
v___x_1818_ = v_reuseFailAlloc_1819_;
goto v_reusejp_1817_;
}
v_reusejp_1817_:
{
return v___x_1818_;
}
}
}
}
v___jp_1821_:
{
lean_object* v___x_1838_; lean_object* v___x_1839_; 
v___x_1838_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_w_1717_);
lean_inc_ref(v___y_1824_);
lean_inc_ref(v___y_1825_);
lean_inc(v_guard_x3f_1718_);
v___x_1839_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___redArg(v_guard_x3f_1718_, v___y_1825_, v___y_1824_, v_w_1717_, v___y_1823_, v_infosNew_1829_, v___x_1838_, v___y_1824_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_, v___y_1834_, v___y_1835_, v___y_1836_, v___y_1837_);
if (lean_ptr_tag(v___x_1839_) == 0)
{
lean_object* v_a_1840_; lean_object* v___x_1841_; uint8_t v___x_1842_; 
v_a_1840_ = lean_ctor_get(v___x_1839_, 0);
lean_inc(v_a_1840_);
lean_dec_ref_known(v___x_1839_, 1);
lean_inc_ref(v___y_1828_);
v___x_1841_ = lean_apply_1(v___y_1828_, v___y_1822_);
v___x_1842_ = lean_unbox(v___x_1841_);
if (v___x_1842_ == 0)
{
lean_object* v___x_1843_; uint8_t v___x_1844_; 
v___x_1843_ = lean_apply_1(v___y_1828_, v_infosNew_1829_);
v___x_1844_ = lean_unbox(v___x_1843_);
if (v___x_1844_ == 0)
{
lean_object* v___x_1845_; lean_object* v___x_1846_; 
lean_dec(v___y_1827_);
lean_dec_ref(v___y_1826_);
lean_dec_ref(v___y_1824_);
lean_dec(v___y_1823_);
v___x_1845_ = l_Lean_mkAppN(v___y_1825_, v_a_1840_);
lean_dec(v_a_1840_);
v___x_1846_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1717_, v_guard_x3f_1718_, v___x_1845_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_, v___y_1834_, v___y_1835_, v___y_1836_, v___y_1837_);
return v___x_1846_;
}
else
{
v___y_1793_ = v___y_1824_;
v___y_1794_ = v___y_1835_;
v___y_1795_ = v___y_1826_;
v___y_1796_ = v___y_1827_;
v___y_1797_ = v___y_1836_;
v___y_1798_ = v___y_1823_;
v___y_1799_ = v___y_1834_;
v___y_1800_ = v___y_1833_;
v___y_1801_ = v___y_1825_;
v___y_1802_ = v___y_1831_;
v___y_1803_ = v___y_1830_;
v___y_1804_ = v___y_1832_;
v___y_1805_ = v_a_1840_;
v___y_1806_ = v___y_1837_;
goto v___jp_1792_;
}
}
else
{
lean_dec_ref(v_infosNew_1829_);
lean_dec_ref(v___y_1828_);
v___y_1793_ = v___y_1824_;
v___y_1794_ = v___y_1835_;
v___y_1795_ = v___y_1826_;
v___y_1796_ = v___y_1827_;
v___y_1797_ = v___y_1836_;
v___y_1798_ = v___y_1823_;
v___y_1799_ = v___y_1834_;
v___y_1800_ = v___y_1833_;
v___y_1801_ = v___y_1825_;
v___y_1802_ = v___y_1831_;
v___y_1803_ = v___y_1830_;
v___y_1804_ = v___y_1832_;
v___y_1805_ = v_a_1840_;
v___y_1806_ = v___y_1837_;
goto v___jp_1792_;
}
}
else
{
lean_object* v_a_1847_; lean_object* v___x_1849_; uint8_t v_isShared_1850_; uint8_t v_isSharedCheck_1854_; 
lean_dec_ref(v_infosNew_1829_);
lean_dec_ref(v___y_1828_);
lean_dec(v___y_1827_);
lean_dec_ref(v___y_1826_);
lean_dec_ref(v___y_1825_);
lean_dec_ref(v___y_1824_);
lean_dec(v___y_1823_);
lean_dec_ref(v___y_1822_);
lean_dec(v_guard_x3f_1718_);
lean_dec_ref(v_w_1717_);
v_a_1847_ = lean_ctor_get(v___x_1839_, 0);
v_isSharedCheck_1854_ = !lean_is_exclusive(v___x_1839_);
if (v_isSharedCheck_1854_ == 0)
{
v___x_1849_ = v___x_1839_;
v_isShared_1850_ = v_isSharedCheck_1854_;
goto v_resetjp_1848_;
}
else
{
lean_inc(v_a_1847_);
lean_dec(v___x_1839_);
v___x_1849_ = lean_box(0);
v_isShared_1850_ = v_isSharedCheck_1854_;
goto v_resetjp_1848_;
}
v_resetjp_1848_:
{
lean_object* v___x_1852_; 
if (v_isShared_1850_ == 0)
{
v___x_1852_ = v___x_1849_;
goto v_reusejp_1851_;
}
else
{
lean_object* v_reuseFailAlloc_1853_; 
v_reuseFailAlloc_1853_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1853_, 0, v_a_1847_);
v___x_1852_ = v_reuseFailAlloc_1853_;
goto v_reusejp_1851_;
}
v_reusejp_1851_:
{
return v___x_1852_;
}
}
}
}
v___jp_1855_:
{
lean_object* v___x_1866_; lean_object* v___f_1867_; lean_object* v___x_1868_; 
v___x_1866_ = lean_array_get_size(v_args_1857_);
v___f_1867_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1867_, 0, v___x_1866_);
lean_inc_ref(v_f_1856_);
v___x_1868_ = l_Lean_Meta_getFunInfoNArgs(v_f_1856_, v___x_1866_, v___y_1862_, v___y_1863_, v___y_1864_, v___y_1865_);
if (lean_ptr_tag(v___x_1868_) == 0)
{
lean_object* v_a_1869_; lean_object* v_paramInfo_1870_; lean_object* v___x_1871_; lean_object* v_refusal_x3f_1872_; lean_object* v___x_1873_; uint8_t v___x_1874_; lean_object* v___x_1875_; 
v_a_1869_ = lean_ctor_get(v___x_1868_, 0);
lean_inc(v_a_1869_);
lean_dec_ref_known(v___x_1868_, 1);
v_paramInfo_1870_ = lean_ctor_get(v_a_1869_, 0);
lean_inc_ref(v_paramInfo_1870_);
lean_dec(v_a_1869_);
v___x_1871_ = lean_st_ref_get(v___y_1861_);
v_refusal_x3f_1872_ = lean_ctor_get(v___x_1871_, 8);
lean_inc(v_refusal_x3f_1872_);
lean_dec(v___x_1871_);
v___x_1873_ = lean_box(0);
v___x_1874_ = 0;
lean_inc_ref(v_args_1857_);
lean_inc_ref(v_f_1856_);
lean_inc(v_guard_x3f_1718_);
v___x_1875_ = l_Lean_Meta_Simp_Guarded_appGuard___redArg(v_guard_x3f_1718_, v_f_1856_, v_args_1857_, v___x_1873_, v___x_1874_, v___y_1862_);
if (lean_ptr_tag(v___x_1875_) == 0)
{
lean_object* v_a_1876_; lean_object* v___x_1877_; 
v_a_1876_ = lean_ctor_get(v___x_1875_, 0);
lean_inc(v_a_1876_);
lean_dec_ref_known(v___x_1875_, 1);
lean_inc_ref(v_f_1856_);
lean_inc_ref(v_w_1717_);
v___x_1877_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1717_, v_a_1876_, v_f_1856_, v___y_1858_, v___y_1859_, v___y_1860_, v___y_1861_, v___y_1862_, v___y_1863_, v___y_1864_, v___y_1865_);
if (lean_ptr_tag(v___x_1877_) == 0)
{
lean_object* v_a_1878_; uint8_t v___x_1879_; 
v_a_1878_ = lean_ctor_get(v___x_1877_, 0);
lean_inc(v_a_1878_);
lean_dec_ref_known(v___x_1877_, 1);
v___x_1879_ = lean_expr_eqv(v_a_1878_, v_f_1856_);
if (v___x_1879_ == 0)
{
lean_object* v___x_1880_; 
lean_inc(v_a_1878_);
v___x_1880_ = l_Lean_Meta_getFunInfoNArgs(v_a_1878_, v___x_1866_, v___y_1862_, v___y_1863_, v___y_1864_, v___y_1865_);
if (lean_ptr_tag(v___x_1880_) == 0)
{
lean_object* v_a_1881_; lean_object* v_paramInfo_1882_; 
v_a_1881_ = lean_ctor_get(v___x_1880_, 0);
lean_inc(v_a_1881_);
lean_dec_ref_known(v___x_1880_, 1);
v_paramInfo_1882_ = lean_ctor_get(v_a_1881_, 0);
lean_inc_ref(v_paramInfo_1882_);
lean_dec(v_a_1881_);
v___y_1822_ = v_paramInfo_1870_;
v___y_1823_ = v___x_1866_;
v___y_1824_ = v_args_1857_;
v___y_1825_ = v_a_1878_;
v___y_1826_ = v_f_1856_;
v___y_1827_ = v_refusal_x3f_1872_;
v___y_1828_ = v___f_1867_;
v_infosNew_1829_ = v_paramInfo_1882_;
v___y_1830_ = v___y_1858_;
v___y_1831_ = v___y_1859_;
v___y_1832_ = v___y_1860_;
v___y_1833_ = v___y_1861_;
v___y_1834_ = v___y_1862_;
v___y_1835_ = v___y_1863_;
v___y_1836_ = v___y_1864_;
v___y_1837_ = v___y_1865_;
goto v___jp_1821_;
}
else
{
lean_object* v_a_1883_; lean_object* v___x_1885_; uint8_t v_isShared_1886_; uint8_t v_isSharedCheck_1890_; 
lean_dec(v_a_1878_);
lean_dec(v_refusal_x3f_1872_);
lean_dec_ref(v_paramInfo_1870_);
lean_dec_ref(v___f_1867_);
lean_dec_ref(v_args_1857_);
lean_dec_ref(v_f_1856_);
lean_dec(v_guard_x3f_1718_);
lean_dec_ref(v_w_1717_);
v_a_1883_ = lean_ctor_get(v___x_1880_, 0);
v_isSharedCheck_1890_ = !lean_is_exclusive(v___x_1880_);
if (v_isSharedCheck_1890_ == 0)
{
v___x_1885_ = v___x_1880_;
v_isShared_1886_ = v_isSharedCheck_1890_;
goto v_resetjp_1884_;
}
else
{
lean_inc(v_a_1883_);
lean_dec(v___x_1880_);
v___x_1885_ = lean_box(0);
v_isShared_1886_ = v_isSharedCheck_1890_;
goto v_resetjp_1884_;
}
v_resetjp_1884_:
{
lean_object* v___x_1888_; 
if (v_isShared_1886_ == 0)
{
v___x_1888_ = v___x_1885_;
goto v_reusejp_1887_;
}
else
{
lean_object* v_reuseFailAlloc_1889_; 
v_reuseFailAlloc_1889_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1889_, 0, v_a_1883_);
v___x_1888_ = v_reuseFailAlloc_1889_;
goto v_reusejp_1887_;
}
v_reusejp_1887_:
{
return v___x_1888_;
}
}
}
}
else
{
lean_inc_ref(v_paramInfo_1870_);
v___y_1822_ = v_paramInfo_1870_;
v___y_1823_ = v___x_1866_;
v___y_1824_ = v_args_1857_;
v___y_1825_ = v_a_1878_;
v___y_1826_ = v_f_1856_;
v___y_1827_ = v_refusal_x3f_1872_;
v___y_1828_ = v___f_1867_;
v_infosNew_1829_ = v_paramInfo_1870_;
v___y_1830_ = v___y_1858_;
v___y_1831_ = v___y_1859_;
v___y_1832_ = v___y_1860_;
v___y_1833_ = v___y_1861_;
v___y_1834_ = v___y_1862_;
v___y_1835_ = v___y_1863_;
v___y_1836_ = v___y_1864_;
v___y_1837_ = v___y_1865_;
goto v___jp_1821_;
}
}
else
{
lean_dec(v_refusal_x3f_1872_);
lean_dec_ref(v_paramInfo_1870_);
lean_dec_ref(v___f_1867_);
lean_dec_ref(v_args_1857_);
lean_dec_ref(v_f_1856_);
lean_dec(v_guard_x3f_1718_);
lean_dec_ref(v_w_1717_);
return v___x_1877_;
}
}
else
{
lean_object* v_a_1891_; lean_object* v___x_1893_; uint8_t v_isShared_1894_; uint8_t v_isSharedCheck_1898_; 
lean_dec(v_refusal_x3f_1872_);
lean_dec_ref(v_paramInfo_1870_);
lean_dec_ref(v___f_1867_);
lean_dec_ref(v_args_1857_);
lean_dec_ref(v_f_1856_);
lean_dec(v_guard_x3f_1718_);
lean_dec_ref(v_w_1717_);
v_a_1891_ = lean_ctor_get(v___x_1875_, 0);
v_isSharedCheck_1898_ = !lean_is_exclusive(v___x_1875_);
if (v_isSharedCheck_1898_ == 0)
{
v___x_1893_ = v___x_1875_;
v_isShared_1894_ = v_isSharedCheck_1898_;
goto v_resetjp_1892_;
}
else
{
lean_inc(v_a_1891_);
lean_dec(v___x_1875_);
v___x_1893_ = lean_box(0);
v_isShared_1894_ = v_isSharedCheck_1898_;
goto v_resetjp_1892_;
}
v_resetjp_1892_:
{
lean_object* v___x_1896_; 
if (v_isShared_1894_ == 0)
{
v___x_1896_ = v___x_1893_;
goto v_reusejp_1895_;
}
else
{
lean_object* v_reuseFailAlloc_1897_; 
v_reuseFailAlloc_1897_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1897_, 0, v_a_1891_);
v___x_1896_ = v_reuseFailAlloc_1897_;
goto v_reusejp_1895_;
}
v_reusejp_1895_:
{
return v___x_1896_;
}
}
}
}
else
{
lean_object* v_a_1899_; lean_object* v___x_1901_; uint8_t v_isShared_1902_; uint8_t v_isSharedCheck_1906_; 
lean_dec_ref(v___f_1867_);
lean_dec_ref(v_args_1857_);
lean_dec_ref(v_f_1856_);
lean_dec(v_guard_x3f_1718_);
lean_dec_ref(v_w_1717_);
v_a_1899_ = lean_ctor_get(v___x_1868_, 0);
v_isSharedCheck_1906_ = !lean_is_exclusive(v___x_1868_);
if (v_isSharedCheck_1906_ == 0)
{
v___x_1901_ = v___x_1868_;
v_isShared_1902_ = v_isSharedCheck_1906_;
goto v_resetjp_1900_;
}
else
{
lean_inc(v_a_1899_);
lean_dec(v___x_1868_);
v___x_1901_ = lean_box(0);
v_isShared_1902_ = v_isSharedCheck_1906_;
goto v_resetjp_1900_;
}
v_resetjp_1900_:
{
lean_object* v___x_1904_; 
if (v_isShared_1902_ == 0)
{
v___x_1904_ = v___x_1901_;
goto v_reusejp_1903_;
}
else
{
lean_object* v_reuseFailAlloc_1905_; 
v_reuseFailAlloc_1905_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1905_, 0, v_a_1899_);
v___x_1904_ = v_reuseFailAlloc_1905_;
goto v_reusejp_1903_;
}
v_reusejp_1903_:
{
return v___x_1904_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren(lean_object* v_w_1912_, lean_object* v_guard_x3f_1913_, lean_object* v_e_1914_, lean_object* v_a_1915_, lean_object* v_a_1916_, lean_object* v_a_1917_, lean_object* v_a_1918_, lean_object* v_a_1919_, lean_object* v_a_1920_, lean_object* v_a_1921_, lean_object* v_a_1922_){
_start:
{
switch(lean_ptr_tag(v_e_1914_))
{
case 7:
{
lean_object* v___x_1924_; lean_object* v___x_1925_; 
v___x_1924_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___closed__0));
v___x_1925_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall(v_w_1912_, v_guard_x3f_1913_, v___x_1924_, v_e_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_, v_a_1922_);
return v___x_1925_;
}
case 6:
{
lean_object* v___x_1926_; lean_object* v___x_1927_; 
v___x_1926_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___closed__0));
v___x_1927_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda(v_w_1912_, v_guard_x3f_1913_, v___x_1926_, v_e_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_, v_a_1922_);
return v___x_1927_;
}
case 8:
{
lean_object* v___x_1928_; lean_object* v___x_1929_; 
v___x_1928_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___closed__0));
v___x_1929_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet(v_w_1912_, v_guard_x3f_1913_, v___x_1928_, v_e_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_, v_a_1922_);
return v___x_1929_;
}
case 5:
{
lean_object* v___x_1930_; 
v___x_1930_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp(v_w_1912_, v_guard_x3f_1913_, v_e_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_, v_a_1922_);
lean_dec_ref_known(v_e_1914_, 2);
return v___x_1930_;
}
case 10:
{
lean_object* v_data_1931_; lean_object* v_expr_1932_; lean_object* v___f_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; 
v_data_1931_ = lean_ctor_get(v_e_1914_, 0);
v_expr_1932_ = lean_ctor_get(v_e_1914_, 1);
lean_inc_ref(v_e_1914_);
lean_inc(v_data_1931_);
lean_inc_ref_n(v_expr_1932_, 2);
v___f_1933_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__0___boxed), 9, 3);
lean_closure_set(v___f_1933_, 0, v_expr_1932_);
lean_closure_set(v___f_1933_, 1, v_data_1931_);
lean_closure_set(v___f_1933_, 2, v_e_1914_);
lean_inc(v_guard_x3f_1913_);
v___x_1934_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_1913_, v___f_1933_);
lean_inc_ref(v_w_1912_);
v___x_1935_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1912_, v___x_1934_, v_expr_1932_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_, v_a_1922_);
if (lean_ptr_tag(v___x_1935_) == 0)
{
lean_object* v_a_1936_; size_t v___x_1937_; size_t v___x_1938_; uint8_t v___x_1939_; 
v_a_1936_ = lean_ctor_get(v___x_1935_, 0);
lean_inc(v_a_1936_);
lean_dec_ref_known(v___x_1935_, 1);
v___x_1937_ = lean_ptr_addr(v_expr_1932_);
v___x_1938_ = lean_ptr_addr(v_a_1936_);
v___x_1939_ = lean_usize_dec_eq(v___x_1937_, v___x_1938_);
if (v___x_1939_ == 0)
{
lean_object* v___x_1940_; lean_object* v___x_1941_; 
lean_inc(v_data_1931_);
lean_dec_ref_known(v_e_1914_, 2);
v___x_1940_ = l_Lean_Expr_mdata___override(v_data_1931_, v_a_1936_);
v___x_1941_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1912_, v_guard_x3f_1913_, v___x_1940_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_, v_a_1922_);
return v___x_1941_;
}
else
{
lean_object* v___x_1942_; 
lean_dec(v_a_1936_);
v___x_1942_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1912_, v_guard_x3f_1913_, v_e_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_, v_a_1922_);
return v___x_1942_;
}
}
else
{
lean_dec_ref_known(v_e_1914_, 2);
lean_dec(v_guard_x3f_1913_);
lean_dec_ref(v_w_1912_);
return v___x_1935_;
}
}
case 11:
{
lean_object* v_typeName_1943_; lean_object* v_idx_1944_; lean_object* v_struct_1945_; lean_object* v___f_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; 
v_typeName_1943_ = lean_ctor_get(v_e_1914_, 0);
v_idx_1944_ = lean_ctor_get(v_e_1914_, 1);
v_struct_1945_ = lean_ctor_get(v_e_1914_, 2);
lean_inc_ref(v_e_1914_);
lean_inc(v_idx_1944_);
lean_inc(v_typeName_1943_);
lean_inc_ref_n(v_struct_1945_, 2);
v___f_1946_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__1___boxed), 10, 4);
lean_closure_set(v___f_1946_, 0, v_struct_1945_);
lean_closure_set(v___f_1946_, 1, v_typeName_1943_);
lean_closure_set(v___f_1946_, 2, v_idx_1944_);
lean_closure_set(v___f_1946_, 3, v_e_1914_);
lean_inc(v_guard_x3f_1913_);
v___x_1947_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_1913_, v___f_1946_);
lean_inc_ref(v_w_1912_);
v___x_1948_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1912_, v___x_1947_, v_struct_1945_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_, v_a_1922_);
if (lean_ptr_tag(v___x_1948_) == 0)
{
lean_object* v_a_1949_; size_t v___x_1950_; size_t v___x_1951_; uint8_t v___x_1952_; 
v_a_1949_ = lean_ctor_get(v___x_1948_, 0);
lean_inc(v_a_1949_);
lean_dec_ref_known(v___x_1948_, 1);
v___x_1950_ = lean_ptr_addr(v_struct_1945_);
v___x_1951_ = lean_ptr_addr(v_a_1949_);
v___x_1952_ = lean_usize_dec_eq(v___x_1950_, v___x_1951_);
if (v___x_1952_ == 0)
{
lean_object* v___x_1953_; lean_object* v___x_1954_; 
lean_inc(v_idx_1944_);
lean_inc(v_typeName_1943_);
lean_dec_ref_known(v_e_1914_, 3);
v___x_1953_ = l_Lean_Expr_proj___override(v_typeName_1943_, v_idx_1944_, v_a_1949_);
v___x_1954_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1912_, v_guard_x3f_1913_, v___x_1953_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_, v_a_1922_);
return v___x_1954_;
}
else
{
lean_object* v___x_1955_; 
lean_dec(v_a_1949_);
v___x_1955_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1912_, v_guard_x3f_1913_, v_e_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_, v_a_1922_);
return v___x_1955_;
}
}
else
{
lean_dec_ref_known(v_e_1914_, 3);
lean_dec(v_guard_x3f_1913_);
lean_dec_ref(v_w_1912_);
return v___x_1948_;
}
}
default: 
{
lean_object* v___x_1956_; 
v___x_1956_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1912_, v_guard_x3f_1913_, v_e_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_, v_a_1922_);
return v___x_1956_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps(lean_object* v_w_1957_, lean_object* v_guard_x3f_1958_, lean_object* v_e_1959_, lean_object* v_a_1960_, lean_object* v_a_1961_, lean_object* v_a_1962_, lean_object* v_a_1963_, lean_object* v_a_1964_, lean_object* v_a_1965_, lean_object* v_a_1966_, lean_object* v_a_1967_){
_start:
{
lean_object* v_toCold_1969_; lean_object* v_currRecDepth_1970_; lean_object* v_ref_1971_; uint16_t v_optionFlags_1972_; uint8_t v_suppressElabErrors_1973_; uint8_t v_checkDeprecated_1974_; uint8_t v_isRecordingDeps_1975_; lean_object* v_maxRecDepth_1976_; lean_object* v___x_1977_; lean_object* v___x_2016_; uint8_t v___x_2017_; 
v_toCold_1969_ = lean_ctor_get(v_a_1966_, 0);
v_currRecDepth_1970_ = lean_ctor_get(v_a_1966_, 1);
v_ref_1971_ = lean_ctor_get(v_a_1966_, 2);
v_optionFlags_1972_ = lean_ctor_get_uint16(v_a_1966_, sizeof(void*)*3);
v_suppressElabErrors_1973_ = lean_ctor_get_uint8(v_a_1966_, sizeof(void*)*3 + 2);
v_checkDeprecated_1974_ = lean_ctor_get_uint8(v_a_1966_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1975_ = lean_ctor_get_uint8(v_a_1966_, sizeof(void*)*3 + 4);
v_maxRecDepth_1976_ = lean_ctor_get(v_toCold_1969_, 3);
v___x_1977_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps___closed__0));
v___x_2016_ = lean_unsigned_to_nat(0u);
v___x_2017_ = lean_nat_dec_eq(v_maxRecDepth_1976_, v___x_2016_);
if (v___x_2017_ == 0)
{
uint8_t v___x_2018_; 
v___x_2018_ = lean_nat_dec_eq(v_currRecDepth_1970_, v_maxRecDepth_1976_);
if (v___x_2018_ == 0)
{
goto v___jp_1978_;
}
else
{
lean_object* v___x_2019_; 
lean_dec_ref(v_e_1959_);
lean_dec(v_guard_x3f_1958_);
lean_dec_ref(v_w_1957_);
lean_inc(v_ref_1971_);
v___x_2019_ = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg(v_ref_1971_);
return v___x_2019_;
}
}
else
{
goto v___jp_1978_;
}
v___jp_1978_:
{
lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; 
v___x_1979_ = lean_unsigned_to_nat(1u);
v___x_1980_ = lean_nat_add(v_currRecDepth_1970_, v___x_1979_);
lean_inc(v_ref_1971_);
lean_inc_ref(v_toCold_1969_);
v___x_1981_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1981_, 0, v_toCold_1969_);
lean_ctor_set(v___x_1981_, 1, v___x_1980_);
lean_ctor_set(v___x_1981_, 2, v_ref_1971_);
lean_ctor_set_uint16(v___x_1981_, sizeof(void*)*3, v_optionFlags_1972_);
lean_ctor_set_uint8(v___x_1981_, sizeof(void*)*3 + 2, v_suppressElabErrors_1973_);
lean_ctor_set_uint8(v___x_1981_, sizeof(void*)*3 + 3, v_checkDeprecated_1974_);
lean_ctor_set_uint8(v___x_1981_, sizeof(void*)*3 + 4, v_isRecordingDeps_1975_);
v___x_1982_ = l_Lean_Core_checkSystem(v___x_1977_, v___x_1981_, v_a_1967_);
if (lean_ptr_tag(v___x_1982_) == 0)
{
lean_object* v_pre_1983_; lean_object* v___x_1984_; 
lean_dec_ref_known(v___x_1982_, 1);
v_pre_1983_ = lean_ctor_get(v_w_1957_, 0);
lean_inc_ref(v_pre_1983_);
lean_inc(v_a_1967_);
lean_inc_ref(v___x_1981_);
lean_inc(v_a_1965_);
lean_inc_ref(v_a_1964_);
lean_inc(v_a_1963_);
lean_inc_ref(v_a_1962_);
lean_inc(v_a_1961_);
lean_inc_ref(v_e_1959_);
lean_inc(v_guard_x3f_1958_);
v___x_1984_ = lean_apply_10(v_pre_1983_, v_guard_x3f_1958_, v_e_1959_, v_a_1961_, v_a_1962_, v_a_1963_, v_a_1964_, v_a_1965_, v___x_1981_, v_a_1967_, lean_box(0));
if (lean_ptr_tag(v___x_1984_) == 0)
{
lean_object* v_a_1985_; lean_object* v___x_1987_; uint8_t v_isShared_1988_; uint8_t v_isSharedCheck_1999_; 
v_a_1985_ = lean_ctor_get(v___x_1984_, 0);
v_isSharedCheck_1999_ = !lean_is_exclusive(v___x_1984_);
if (v_isSharedCheck_1999_ == 0)
{
v___x_1987_ = v___x_1984_;
v_isShared_1988_ = v_isSharedCheck_1999_;
goto v_resetjp_1986_;
}
else
{
lean_inc(v_a_1985_);
lean_dec(v___x_1984_);
v___x_1987_ = lean_box(0);
v_isShared_1988_ = v_isSharedCheck_1999_;
goto v_resetjp_1986_;
}
v_resetjp_1986_:
{
switch(lean_obj_tag(v_a_1985_))
{
case 0:
{
lean_object* v_e_1989_; lean_object* v___x_1991_; 
lean_dec_ref_known(v___x_1981_, 3);
lean_dec_ref(v_e_1959_);
lean_dec(v_guard_x3f_1958_);
lean_dec_ref(v_w_1957_);
v_e_1989_ = lean_ctor_get(v_a_1985_, 0);
lean_inc_ref(v_e_1989_);
lean_dec_ref_known(v_a_1985_, 1);
if (v_isShared_1988_ == 0)
{
lean_ctor_set(v___x_1987_, 0, v_e_1989_);
v___x_1991_ = v___x_1987_;
goto v_reusejp_1990_;
}
else
{
lean_object* v_reuseFailAlloc_1992_; 
v_reuseFailAlloc_1992_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1992_, 0, v_e_1989_);
v___x_1991_ = v_reuseFailAlloc_1992_;
goto v_reusejp_1990_;
}
v_reusejp_1990_:
{
return v___x_1991_;
}
}
case 1:
{
lean_object* v_e_1993_; lean_object* v___x_1994_; 
lean_del_object(v___x_1987_);
lean_dec_ref(v_e_1959_);
v_e_1993_ = lean_ctor_get(v_a_1985_, 0);
lean_inc_ref(v_e_1993_);
lean_dec_ref_known(v_a_1985_, 1);
v___x_1994_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1957_, v_guard_x3f_1958_, v_e_1993_, v_a_1960_, v_a_1961_, v_a_1962_, v_a_1963_, v_a_1964_, v_a_1965_, v___x_1981_, v_a_1967_);
lean_dec_ref_known(v___x_1981_, 3);
return v___x_1994_;
}
case 2:
{
lean_object* v_e_x3f_1995_; 
lean_del_object(v___x_1987_);
v_e_x3f_1995_ = lean_ctor_get(v_a_1985_, 0);
lean_inc(v_e_x3f_1995_);
lean_dec_ref_known(v_a_1985_, 1);
if (!lean_is_scalar(v_e_x3f_1995_))
{
lean_object* v_val_1997_; lean_object* v___x_1998_; 
lean_dec_ref(v_e_1959_);
v_val_1997_ = lean_ctor_get(v_e_x3f_1995_, 0);
lean_inc(v_val_1997_);
lean_dec_ref_known(v_e_x3f_1995_, 1);
v___x_1998_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren(v_w_1957_, v_guard_x3f_1958_, v_val_1997_, v_a_1960_, v_a_1961_, v_a_1962_, v_a_1963_, v_a_1964_, v_a_1965_, v___x_1981_, v_a_1967_);
lean_dec_ref_known(v___x_1981_, 3);
return v___x_1998_;
}
else
{
lean_object* v___x_1996_; 
v___x_1996_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren(v_w_1957_, v_guard_x3f_1958_, v_e_1959_, v_a_1960_, v_a_1961_, v_a_1962_, v_a_1963_, v_a_1964_, v_a_1965_, v___x_1981_, v_a_1967_);
lean_dec_ref_known(v___x_1981_, 3);
return v___x_1996_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v_a_2000_; lean_object* v___x_2002_; uint8_t v_isShared_2003_; uint8_t v_isSharedCheck_2007_; 
lean_dec_ref_known(v___x_1981_, 3);
lean_dec_ref(v_e_1959_);
lean_dec(v_guard_x3f_1958_);
lean_dec_ref(v_w_1957_);
v_a_2000_ = lean_ctor_get(v___x_1984_, 0);
v_isSharedCheck_2007_ = !lean_is_exclusive(v___x_1984_);
if (v_isSharedCheck_2007_ == 0)
{
v___x_2002_ = v___x_1984_;
v_isShared_2003_ = v_isSharedCheck_2007_;
goto v_resetjp_2001_;
}
else
{
lean_inc(v_a_2000_);
lean_dec(v___x_1984_);
v___x_2002_ = lean_box(0);
v_isShared_2003_ = v_isSharedCheck_2007_;
goto v_resetjp_2001_;
}
v_resetjp_2001_:
{
lean_object* v___x_2005_; 
if (v_isShared_2003_ == 0)
{
v___x_2005_ = v___x_2002_;
goto v_reusejp_2004_;
}
else
{
lean_object* v_reuseFailAlloc_2006_; 
v_reuseFailAlloc_2006_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2006_, 0, v_a_2000_);
v___x_2005_ = v_reuseFailAlloc_2006_;
goto v_reusejp_2004_;
}
v_reusejp_2004_:
{
return v___x_2005_;
}
}
}
}
else
{
lean_object* v_a_2008_; lean_object* v___x_2010_; uint8_t v_isShared_2011_; uint8_t v_isSharedCheck_2015_; 
lean_dec_ref_known(v___x_1981_, 3);
lean_dec_ref(v_e_1959_);
lean_dec(v_guard_x3f_1958_);
lean_dec_ref(v_w_1957_);
v_a_2008_ = lean_ctor_get(v___x_1982_, 0);
v_isSharedCheck_2015_ = !lean_is_exclusive(v___x_1982_);
if (v_isSharedCheck_2015_ == 0)
{
v___x_2010_ = v___x_1982_;
v_isShared_2011_ = v_isSharedCheck_2015_;
goto v_resetjp_2009_;
}
else
{
lean_inc(v_a_2008_);
lean_dec(v___x_1982_);
v___x_2010_ = lean_box(0);
v_isShared_2011_ = v_isSharedCheck_2015_;
goto v_resetjp_2009_;
}
v_resetjp_2009_:
{
lean_object* v___x_2013_; 
if (v_isShared_2011_ == 0)
{
v___x_2013_ = v___x_2010_;
goto v_reusejp_2012_;
}
else
{
lean_object* v_reuseFailAlloc_2014_; 
v_reuseFailAlloc_2014_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2014_, 0, v_a_2008_);
v___x_2013_ = v_reuseFailAlloc_2014_;
goto v_reusejp_2012_;
}
v_reusejp_2012_:
{
return v___x_2013_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(lean_object* v_w_2020_, lean_object* v_guard_x3f_2021_, lean_object* v_e_2022_, lean_object* v_a_2023_, lean_object* v_a_2024_, lean_object* v_a_2025_, lean_object* v_a_2026_, lean_object* v_a_2027_, lean_object* v_a_2028_, lean_object* v_a_2029_, lean_object* v_a_2030_){
_start:
{
if (lean_obj_tag(v_guard_x3f_2021_) == 1)
{
lean_object* v_val_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; 
v_val_2032_ = lean_ctor_get(v_guard_x3f_2021_, 0);
v___x_2033_ = lean_box(0);
lean_inc_ref(v_e_2022_);
lean_inc_ref(v_w_2020_);
v___x_2034_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_2020_, v___x_2033_, v_e_2022_, v_a_2023_, v_a_2024_, v_a_2025_, v_a_2026_, v_a_2027_, v_a_2028_, v_a_2029_, v_a_2030_);
if (lean_ptr_tag(v___x_2034_) == 0)
{
lean_object* v_a_2035_; lean_object* v___x_2037_; uint8_t v_isShared_2038_; uint8_t v_isSharedCheck_2061_; 
v_a_2035_ = lean_ctor_get(v___x_2034_, 0);
v_isSharedCheck_2061_ = !lean_is_exclusive(v___x_2034_);
if (v_isSharedCheck_2061_ == 0)
{
v___x_2037_ = v___x_2034_;
v_isShared_2038_ = v_isSharedCheck_2061_;
goto v_resetjp_2036_;
}
else
{
lean_inc(v_a_2035_);
lean_dec(v___x_2034_);
v___x_2037_ = lean_box(0);
v_isShared_2038_ = v_isSharedCheck_2061_;
goto v_resetjp_2036_;
}
v_resetjp_2036_:
{
uint8_t v___x_2039_; 
v___x_2039_ = lean_expr_eqv(v_a_2035_, v_e_2022_);
if (v___x_2039_ == 0)
{
lean_object* v___x_2040_; 
lean_del_object(v___x_2037_);
lean_inc(v_val_2032_);
lean_inc(v_a_2030_);
lean_inc_ref(v_a_2029_);
lean_inc(v_a_2028_);
lean_inc_ref(v_a_2027_);
lean_inc(v_a_2035_);
v___x_2040_ = lean_apply_6(v_val_2032_, v_a_2035_, v_a_2027_, v_a_2028_, v_a_2029_, v_a_2030_, lean_box(0));
if (lean_ptr_tag(v___x_2040_) == 0)
{
lean_object* v_a_2041_; lean_object* v___x_2043_; uint8_t v_isShared_2044_; uint8_t v_isSharedCheck_2049_; 
v_a_2041_ = lean_ctor_get(v___x_2040_, 0);
v_isSharedCheck_2049_ = !lean_is_exclusive(v___x_2040_);
if (v_isSharedCheck_2049_ == 0)
{
v___x_2043_ = v___x_2040_;
v_isShared_2044_ = v_isSharedCheck_2049_;
goto v_resetjp_2042_;
}
else
{
lean_inc(v_a_2041_);
lean_dec(v___x_2040_);
v___x_2043_ = lean_box(0);
v_isShared_2044_ = v_isSharedCheck_2049_;
goto v_resetjp_2042_;
}
v_resetjp_2042_:
{
if (!lean_is_scalar(v_a_2041_))
{
lean_object* v___x_2048_; 
lean_dec_ref_known(v_a_2041_, 1);
lean_del_object(v___x_2043_);
lean_dec(v_a_2035_);
v___x_2048_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps(v_w_2020_, v_guard_x3f_2021_, v_e_2022_, v_a_2023_, v_a_2024_, v_a_2025_, v_a_2026_, v_a_2027_, v_a_2028_, v_a_2029_, v_a_2030_);
return v___x_2048_;
}
else
{
lean_object* v___x_2046_; 
lean_dec_ref_known(v_guard_x3f_2021_, 1);
lean_dec_ref(v_e_2022_);
lean_dec_ref(v_w_2020_);
if (v_isShared_2044_ == 0)
{
lean_ctor_set(v___x_2043_, 0, v_a_2035_);
v___x_2046_ = v___x_2043_;
goto v_reusejp_2045_;
}
else
{
lean_object* v_reuseFailAlloc_2047_; 
v_reuseFailAlloc_2047_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2047_, 0, v_a_2035_);
v___x_2046_ = v_reuseFailAlloc_2047_;
goto v_reusejp_2045_;
}
v_reusejp_2045_:
{
return v___x_2046_;
}
}
}
}
else
{
lean_object* v_a_2050_; lean_object* v___x_2052_; uint8_t v_isShared_2053_; uint8_t v_isSharedCheck_2057_; 
lean_dec(v_a_2035_);
lean_dec_ref_known(v_guard_x3f_2021_, 1);
lean_dec_ref(v_e_2022_);
lean_dec_ref(v_w_2020_);
v_a_2050_ = lean_ctor_get(v___x_2040_, 0);
v_isSharedCheck_2057_ = !lean_is_exclusive(v___x_2040_);
if (v_isSharedCheck_2057_ == 0)
{
v___x_2052_ = v___x_2040_;
v_isShared_2053_ = v_isSharedCheck_2057_;
goto v_resetjp_2051_;
}
else
{
lean_inc(v_a_2050_);
lean_dec(v___x_2040_);
v___x_2052_ = lean_box(0);
v_isShared_2053_ = v_isSharedCheck_2057_;
goto v_resetjp_2051_;
}
v_resetjp_2051_:
{
lean_object* v___x_2055_; 
if (v_isShared_2053_ == 0)
{
v___x_2055_ = v___x_2052_;
goto v_reusejp_2054_;
}
else
{
lean_object* v_reuseFailAlloc_2056_; 
v_reuseFailAlloc_2056_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2056_, 0, v_a_2050_);
v___x_2055_ = v_reuseFailAlloc_2056_;
goto v_reusejp_2054_;
}
v_reusejp_2054_:
{
return v___x_2055_;
}
}
}
}
else
{
lean_object* v___x_2059_; 
lean_dec(v_a_2035_);
lean_dec_ref_known(v_guard_x3f_2021_, 1);
lean_dec_ref(v_w_2020_);
if (v_isShared_2038_ == 0)
{
lean_ctor_set(v___x_2037_, 0, v_e_2022_);
v___x_2059_ = v___x_2037_;
goto v_reusejp_2058_;
}
else
{
lean_object* v_reuseFailAlloc_2060_; 
v_reuseFailAlloc_2060_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2060_, 0, v_e_2022_);
v___x_2059_ = v_reuseFailAlloc_2060_;
goto v_reusejp_2058_;
}
v_reusejp_2058_:
{
return v___x_2059_;
}
}
}
}
else
{
lean_dec_ref_known(v_guard_x3f_2021_, 1);
lean_dec_ref(v_e_2022_);
lean_dec_ref(v_w_2020_);
return v___x_2034_;
}
}
else
{
lean_object* v___x_2062_; lean_object* v___x_2063_; 
lean_dec(v_guard_x3f_2021_);
v___x_2062_ = lean_st_ref_get(v_a_2023_);
v___x_2063_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0___redArg(v___x_2062_, v_e_2022_);
lean_dec(v___x_2062_);
if (!lean_is_scalar(v___x_2063_))
{
lean_object* v_val_2077_; lean_object* v___x_2079_; uint8_t v_isShared_2080_; uint8_t v_isSharedCheck_2084_; 
lean_dec_ref(v_e_2022_);
lean_dec_ref(v_w_2020_);
v_val_2077_ = lean_ctor_get(v___x_2063_, 0);
v_isSharedCheck_2084_ = !lean_is_exclusive(v___x_2063_);
if (v_isSharedCheck_2084_ == 0)
{
v___x_2079_ = v___x_2063_;
v_isShared_2080_ = v_isSharedCheck_2084_;
goto v_resetjp_2078_;
}
else
{
lean_inc(v_val_2077_);
lean_dec(v___x_2063_);
v___x_2079_ = lean_box(0);
v_isShared_2080_ = v_isSharedCheck_2084_;
goto v_resetjp_2078_;
}
v_resetjp_2078_:
{
lean_object* v___x_2082_; 
if (v_isShared_2080_ == 0)
{
lean_ctor_set_tag(v___x_2079_, 0);
v___x_2082_ = v___x_2079_;
goto v_reusejp_2081_;
}
else
{
lean_object* v_reuseFailAlloc_2083_; 
v_reuseFailAlloc_2083_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2083_, 0, v_val_2077_);
v___x_2082_ = v_reuseFailAlloc_2083_;
goto v_reusejp_2081_;
}
v_reusejp_2081_:
{
return v___x_2082_;
}
}
}
else
{
lean_object* v___x_2064_; lean_object* v___x_2065_; 
v___x_2064_ = lean_box(0);
lean_inc_ref(v_e_2022_);
v___x_2065_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps(v_w_2020_, v___x_2064_, v_e_2022_, v_a_2023_, v_a_2024_, v_a_2025_, v_a_2026_, v_a_2027_, v_a_2028_, v_a_2029_, v_a_2030_);
if (lean_ptr_tag(v___x_2065_) == 0)
{
lean_object* v_a_2066_; lean_object* v___x_2068_; uint8_t v_isShared_2069_; uint8_t v_isSharedCheck_2076_; 
v_a_2066_ = lean_ctor_get(v___x_2065_, 0);
v_isSharedCheck_2076_ = !lean_is_exclusive(v___x_2065_);
if (v_isSharedCheck_2076_ == 0)
{
v___x_2068_ = v___x_2065_;
v_isShared_2069_ = v_isSharedCheck_2076_;
goto v_resetjp_2067_;
}
else
{
lean_inc(v_a_2066_);
lean_dec(v___x_2065_);
v___x_2068_ = lean_box(0);
v_isShared_2069_ = v_isSharedCheck_2076_;
goto v_resetjp_2067_;
}
v_resetjp_2067_:
{
lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2074_; 
v___x_2070_ = lean_st_ref_take(v_a_2023_);
lean_inc(v_a_2066_);
v___x_2071_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1___redArg(v___x_2070_, v_e_2022_, v_a_2066_);
v___x_2072_ = lean_st_ref_put(v_a_2023_, v___x_2071_);
if (v_isShared_2069_ == 0)
{
v___x_2074_ = v___x_2068_;
goto v_reusejp_2073_;
}
else
{
lean_object* v_reuseFailAlloc_2075_; 
v_reuseFailAlloc_2075_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2075_, 0, v_a_2066_);
v___x_2074_ = v_reuseFailAlloc_2075_;
goto v_reusejp_2073_;
}
v_reusejp_2073_:
{
return v___x_2074_;
}
}
}
else
{
lean_dec_ref(v_e_2022_);
return v___x_2065_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall(lean_object* v_w_2085_, lean_object* v_guard_x3f_2086_, lean_object* v_fvars_2087_, lean_object* v_e_2088_, lean_object* v_a_2089_, lean_object* v_a_2090_, lean_object* v_a_2091_, lean_object* v_a_2092_, lean_object* v_a_2093_, lean_object* v_a_2094_, lean_object* v_a_2095_, lean_object* v_a_2096_){
_start:
{
if (lean_ptr_tag(v_e_2088_) == 7)
{
lean_object* v_binderName_2098_; lean_object* v_binderType_2099_; lean_object* v_body_2100_; uint8_t v_binderInfo_2101_; lean_object* v_localInstances_2102_; lean_object* v_eInst_2103_; lean_object* v___f_2104_; lean_object* v_dGuard_x3f_2105_; lean_object* v___x_2106_; lean_object* v___f_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; 
v_binderName_2098_ = lean_ctor_get(v_e_2088_, 0);
lean_inc(v_binderName_2098_);
v_binderType_2099_ = lean_ctor_get(v_e_2088_, 1);
lean_inc_ref(v_binderType_2099_);
v_body_2100_ = lean_ctor_get(v_e_2088_, 2);
lean_inc_ref(v_body_2100_);
v_binderInfo_2101_ = lean_ctor_get_uint8(v_e_2088_, sizeof(void*)*3 + 8);
v_localInstances_2102_ = lean_ctor_get(v_a_2093_, 3);
v_eInst_2103_ = lean_expr_instantiate_rev(v_e_2088_, v_fvars_2087_);
lean_dec_ref_known(v_e_2088_, 3);
lean_inc_ref_n(v_fvars_2087_, 2);
v___f_2104_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___boxed), 8, 2);
lean_closure_set(v___f_2104_, 0, v_fvars_2087_);
lean_closure_set(v___f_2104_, 1, v_eInst_2103_);
lean_inc(v_guard_x3f_2086_);
v_dGuard_x3f_2105_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_2086_, v___f_2104_);
v___x_2106_ = lean_array_get_size(v_localInstances_2102_);
lean_inc_ref(v_w_2085_);
v___f_2107_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__1___boxed), 15, 5);
lean_closure_set(v___f_2107_, 0, v_fvars_2087_);
lean_closure_set(v___f_2107_, 1, v_w_2085_);
lean_closure_set(v___f_2107_, 2, v_guard_x3f_2086_);
lean_closure_set(v___f_2107_, 3, v_body_2100_);
lean_closure_set(v___f_2107_, 4, v___x_2106_);
v___x_2108_ = lean_expr_instantiate_rev(v_binderType_2099_, v_fvars_2087_);
lean_dec_ref(v_fvars_2087_);
lean_dec_ref(v_binderType_2099_);
v___x_2109_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_2085_, v_dGuard_x3f_2105_, v___x_2108_, v_a_2089_, v_a_2090_, v_a_2091_, v_a_2092_, v_a_2093_, v_a_2094_, v_a_2095_, v_a_2096_);
if (lean_ptr_tag(v___x_2109_) == 0)
{
lean_object* v_a_2110_; uint8_t v___x_2111_; lean_object* v___x_2112_; 
v_a_2110_ = lean_ctor_get(v___x_2109_, 0);
lean_inc(v_a_2110_);
lean_dec_ref_known(v___x_2109_, 1);
v___x_2111_ = 0;
v___x_2112_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17___redArg(v_binderName_2098_, v_binderInfo_2101_, v_a_2110_, v___f_2107_, v___x_2111_, v_a_2089_, v_a_2090_, v_a_2091_, v_a_2092_, v_a_2093_, v_a_2094_, v_a_2095_, v_a_2096_);
return v___x_2112_;
}
else
{
lean_dec_ref(v___f_2107_);
lean_dec(v_binderName_2098_);
return v___x_2109_;
}
}
else
{
lean_object* v_rebuild_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; 
lean_inc_ref(v_fvars_2087_);
lean_inc_ref_n(v_w_2085_, 2);
v_rebuild_2113_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__2___boxed), 8, 2);
lean_closure_set(v_rebuild_2113_, 0, v_w_2085_);
lean_closure_set(v_rebuild_2113_, 1, v_fvars_2087_);
lean_inc(v_guard_x3f_2086_);
v___x_2114_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_2086_, v_rebuild_2113_);
v___x_2115_ = lean_expr_instantiate_rev(v_e_2088_, v_fvars_2087_);
lean_dec_ref(v_e_2088_);
v___x_2116_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_2085_, v___x_2114_, v___x_2115_, v_a_2089_, v_a_2090_, v_a_2091_, v_a_2092_, v_a_2093_, v_a_2094_, v_a_2095_, v_a_2096_);
if (lean_ptr_tag(v___x_2116_) == 0)
{
lean_object* v_a_2117_; lean_object* v___x_2118_; 
v_a_2117_ = lean_ctor_get(v___x_2116_, 0);
lean_inc(v_a_2117_);
lean_dec_ref_known(v___x_2116_, 1);
v___x_2118_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__2(v_w_2085_, v_fvars_2087_, v_a_2117_, v_a_2093_, v_a_2094_, v_a_2095_, v_a_2096_);
lean_dec_ref(v_fvars_2087_);
if (lean_ptr_tag(v___x_2118_) == 0)
{
lean_object* v_a_2119_; lean_object* v___x_2120_; 
v_a_2119_ = lean_ctor_get(v___x_2118_, 0);
lean_inc(v_a_2119_);
lean_dec_ref_known(v___x_2118_, 1);
v___x_2120_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_2085_, v_guard_x3f_2086_, v_a_2119_, v_a_2089_, v_a_2090_, v_a_2091_, v_a_2092_, v_a_2093_, v_a_2094_, v_a_2095_, v_a_2096_);
return v___x_2120_;
}
else
{
lean_dec(v_guard_x3f_2086_);
lean_dec_ref(v_w_2085_);
return v___x_2118_;
}
}
else
{
lean_dec_ref(v_fvars_2087_);
lean_dec(v_guard_x3f_2086_);
lean_dec_ref(v_w_2085_);
return v___x_2116_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___boxed(lean_object* v_w_2121_, lean_object* v_guard_x3f_2122_, lean_object* v_fvars_2123_, lean_object* v_e_2124_, lean_object* v_a_2125_, lean_object* v_a_2126_, lean_object* v_a_2127_, lean_object* v_a_2128_, lean_object* v_a_2129_, lean_object* v_a_2130_, lean_object* v_a_2131_, lean_object* v_a_2132_, lean_object* v_a_2133_){
_start:
{
lean_object* v_res_2134_; 
v_res_2134_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall(v_w_2121_, v_guard_x3f_2122_, v_fvars_2123_, v_e_2124_, v_a_2125_, v_a_2126_, v_a_2127_, v_a_2128_, v_a_2129_, v_a_2130_, v_a_2131_, v_a_2132_);
lean_dec(v_a_2132_);
lean_dec_ref(v_a_2131_);
lean_dec(v_a_2130_);
lean_dec_ref(v_a_2129_);
lean_dec(v_a_2128_);
lean_dec_ref(v_a_2127_);
lean_dec(v_a_2126_);
lean_dec(v_a_2125_);
return v_res_2134_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__1(lean_object* v_fvars_2135_, lean_object* v_w_2136_, lean_object* v_guard_x3f_2137_, lean_object* v_body_2138_, lean_object* v___x_2139_, lean_object* v_x_2140_, lean_object* v___y_2141_, lean_object* v___y_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_, lean_object* v___y_2148_){
_start:
{
lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; 
v___x_2150_ = lean_array_push(v_fvars_2135_, v_x_2140_);
v___x_2151_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___boxed), 13, 4);
lean_closure_set(v___x_2151_, 0, v_w_2136_);
lean_closure_set(v___x_2151_, 1, v_guard_x3f_2137_);
lean_closure_set(v___x_2151_, 2, v___x_2150_);
lean_closure_set(v___x_2151_, 3, v_body_2138_);
v___x_2152_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg(v___x_2139_, v___x_2151_, v___y_2141_, v___y_2142_, v___y_2143_, v___y_2144_, v___y_2145_, v___y_2146_, v___y_2147_, v___y_2148_);
return v___x_2152_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded___boxed(lean_object* v_w_2153_, lean_object* v_guard_x3f_2154_, lean_object* v_f_2155_, lean_object* v_args_2156_, lean_object* v_a_2157_, lean_object* v_a_2158_, lean_object* v_a_2159_, lean_object* v_a_2160_, lean_object* v_a_2161_, lean_object* v_a_2162_, lean_object* v_a_2163_, lean_object* v_a_2164_, lean_object* v_a_2165_){
_start:
{
lean_object* v_res_2166_; 
v_res_2166_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded(v_w_2153_, v_guard_x3f_2154_, v_f_2155_, v_args_2156_, v_a_2157_, v_a_2158_, v_a_2159_, v_a_2160_, v_a_2161_, v_a_2162_, v_a_2163_, v_a_2164_);
lean_dec(v_a_2164_);
lean_dec_ref(v_a_2163_);
lean_dec(v_a_2162_);
lean_dec_ref(v_a_2161_);
lean_dec(v_a_2160_);
lean_dec_ref(v_a_2159_);
lean_dec(v_a_2158_);
lean_dec(v_a_2157_);
return v_res_2166_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost___boxed(lean_object* v_w_2167_, lean_object* v_guard_x3f_2168_, lean_object* v_e_2169_, lean_object* v_a_2170_, lean_object* v_a_2171_, lean_object* v_a_2172_, lean_object* v_a_2173_, lean_object* v_a_2174_, lean_object* v_a_2175_, lean_object* v_a_2176_, lean_object* v_a_2177_, lean_object* v_a_2178_){
_start:
{
lean_object* v_res_2179_; 
v_res_2179_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_2167_, v_guard_x3f_2168_, v_e_2169_, v_a_2170_, v_a_2171_, v_a_2172_, v_a_2173_, v_a_2174_, v_a_2175_, v_a_2176_, v_a_2177_);
lean_dec(v_a_2177_);
lean_dec_ref(v_a_2176_);
lean_dec(v_a_2175_);
lean_dec_ref(v_a_2174_);
lean_dec(v_a_2173_);
lean_dec_ref(v_a_2172_);
lean_dec(v_a_2171_);
lean_dec(v_a_2170_);
return v_res_2179_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps___boxed(lean_object* v_w_2180_, lean_object* v_guard_x3f_2181_, lean_object* v_e_2182_, lean_object* v_a_2183_, lean_object* v_a_2184_, lean_object* v_a_2185_, lean_object* v_a_2186_, lean_object* v_a_2187_, lean_object* v_a_2188_, lean_object* v_a_2189_, lean_object* v_a_2190_, lean_object* v_a_2191_){
_start:
{
lean_object* v_res_2192_; 
v_res_2192_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps(v_w_2180_, v_guard_x3f_2181_, v_e_2182_, v_a_2183_, v_a_2184_, v_a_2185_, v_a_2186_, v_a_2187_, v_a_2188_, v_a_2189_, v_a_2190_);
lean_dec(v_a_2190_);
lean_dec_ref(v_a_2189_);
lean_dec(v_a_2188_);
lean_dec_ref(v_a_2187_);
lean_dec(v_a_2186_);
lean_dec_ref(v_a_2185_);
lean_dec(v_a_2184_);
lean_dec(v_a_2183_);
return v_res_2192_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___redArg___boxed(lean_object** _args){
lean_object* v_guard_x3f_2193_ = _args[0];
lean_object* v_a_2194_ = _args[1];
lean_object* v_args_2195_ = _args[2];
lean_object* v_w_2196_ = _args[3];
lean_object* v_upperBound_2197_ = _args[4];
lean_object* v_infosNew_2198_ = _args[5];
lean_object* v_a_2199_ = _args[6];
lean_object* v_b_2200_ = _args[7];
lean_object* v___y_2201_ = _args[8];
lean_object* v___y_2202_ = _args[9];
lean_object* v___y_2203_ = _args[10];
lean_object* v___y_2204_ = _args[11];
lean_object* v___y_2205_ = _args[12];
lean_object* v___y_2206_ = _args[13];
lean_object* v___y_2207_ = _args[14];
lean_object* v___y_2208_ = _args[15];
lean_object* v___y_2209_ = _args[16];
_start:
{
lean_object* v_res_2210_; 
v_res_2210_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___redArg(v_guard_x3f_2193_, v_a_2194_, v_args_2195_, v_w_2196_, v_upperBound_2197_, v_infosNew_2198_, v_a_2199_, v_b_2200_, v___y_2201_, v___y_2202_, v___y_2203_, v___y_2204_, v___y_2205_, v___y_2206_, v___y_2207_, v___y_2208_);
lean_dec(v___y_2208_);
lean_dec_ref(v___y_2207_);
lean_dec(v___y_2206_);
lean_dec_ref(v___y_2205_);
lean_dec(v___y_2204_);
lean_dec_ref(v___y_2203_);
lean_dec(v___y_2202_);
lean_dec(v___y_2201_);
lean_dec_ref(v_infosNew_2198_);
lean_dec(v_upperBound_2197_);
lean_dec_ref(v_args_2195_);
return v_res_2210_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit___boxed(lean_object* v_w_2211_, lean_object* v_guard_x3f_2212_, lean_object* v_e_2213_, lean_object* v_a_2214_, lean_object* v_a_2215_, lean_object* v_a_2216_, lean_object* v_a_2217_, lean_object* v_a_2218_, lean_object* v_a_2219_, lean_object* v_a_2220_, lean_object* v_a_2221_, lean_object* v_a_2222_){
_start:
{
lean_object* v_res_2223_; 
v_res_2223_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_2211_, v_guard_x3f_2212_, v_e_2213_, v_a_2214_, v_a_2215_, v_a_2216_, v_a_2217_, v_a_2218_, v_a_2219_, v_a_2220_, v_a_2221_);
lean_dec(v_a_2221_);
lean_dec_ref(v_a_2220_);
lean_dec(v_a_2219_);
lean_dec_ref(v_a_2218_);
lean_dec(v_a_2217_);
lean_dec_ref(v_a_2216_);
lean_dec(v_a_2215_);
lean_dec(v_a_2214_);
return v_res_2223_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___boxed(lean_object* v_w_2224_, lean_object* v_guard_x3f_2225_, lean_object* v_e_2226_, lean_object* v_a_2227_, lean_object* v_a_2228_, lean_object* v_a_2229_, lean_object* v_a_2230_, lean_object* v_a_2231_, lean_object* v_a_2232_, lean_object* v_a_2233_, lean_object* v_a_2234_, lean_object* v_a_2235_){
_start:
{
lean_object* v_res_2236_; 
v_res_2236_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren(v_w_2224_, v_guard_x3f_2225_, v_e_2226_, v_a_2227_, v_a_2228_, v_a_2229_, v_a_2230_, v_a_2231_, v_a_2232_, v_a_2233_, v_a_2234_);
lean_dec(v_a_2234_);
lean_dec_ref(v_a_2233_);
lean_dec(v_a_2232_);
lean_dec_ref(v_a_2231_);
lean_dec(v_a_2230_);
lean_dec_ref(v_a_2229_);
lean_dec(v_a_2228_);
lean_dec(v_a_2227_);
return v_res_2236_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12___redArg___boxed(lean_object* v_guard_x3f_2237_, lean_object* v_a_2238_, lean_object* v_w_2239_, lean_object* v___x_2240_, lean_object* v_upperBound_2241_, lean_object* v_a_2242_, lean_object* v_b_2243_, lean_object* v___y_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_){
_start:
{
lean_object* v_res_2253_; 
v_res_2253_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12___redArg(v_guard_x3f_2237_, v_a_2238_, v_w_2239_, v___x_2240_, v_upperBound_2241_, v_a_2242_, v_b_2243_, v___y_2244_, v___y_2245_, v___y_2246_, v___y_2247_, v___y_2248_, v___y_2249_, v___y_2250_, v___y_2251_);
lean_dec(v___y_2251_);
lean_dec_ref(v___y_2250_);
lean_dec(v___y_2249_);
lean_dec_ref(v___y_2248_);
lean_dec(v___y_2247_);
lean_dec_ref(v___y_2246_);
lean_dec(v___y_2245_);
lean_dec(v___y_2244_);
lean_dec(v_upperBound_2241_);
lean_dec_ref(v___x_2240_);
return v_res_2253_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___redArg___boxed(lean_object* v_guard_x3f_2254_, lean_object* v_w_2255_, lean_object* v_a_2256_, lean_object* v___y_2257_, lean_object* v___y_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_, lean_object* v___y_2261_, lean_object* v___y_2262_, lean_object* v___y_2263_, lean_object* v___y_2264_, lean_object* v___y_2265_){
_start:
{
lean_object* v_res_2266_; 
v_res_2266_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___redArg(v_guard_x3f_2254_, v_w_2255_, v_a_2256_, v___y_2257_, v___y_2258_, v___y_2259_, v___y_2260_, v___y_2261_, v___y_2262_, v___y_2263_, v___y_2264_);
lean_dec(v___y_2264_);
lean_dec_ref(v___y_2263_);
lean_dec(v___y_2262_);
lean_dec_ref(v___y_2261_);
lean_dec(v___y_2260_);
lean_dec_ref(v___y_2259_);
lean_dec(v___y_2258_);
lean_dec(v___y_2257_);
return v_res_2266_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp___boxed(lean_object* v_w_2267_, lean_object* v_guard_x3f_2268_, lean_object* v_e_2269_, lean_object* v_a_2270_, lean_object* v_a_2271_, lean_object* v_a_2272_, lean_object* v_a_2273_, lean_object* v_a_2274_, lean_object* v_a_2275_, lean_object* v_a_2276_, lean_object* v_a_2277_, lean_object* v_a_2278_){
_start:
{
lean_object* v_res_2279_; 
v_res_2279_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp(v_w_2267_, v_guard_x3f_2268_, v_e_2269_, v_a_2270_, v_a_2271_, v_a_2272_, v_a_2273_, v_a_2274_, v_a_2275_, v_a_2276_, v_a_2277_);
lean_dec(v_a_2277_);
lean_dec_ref(v_a_2276_);
lean_dec(v_a_2275_);
lean_dec_ref(v_a_2274_);
lean_dec(v_a_2273_);
lean_dec_ref(v_a_2272_);
lean_dec(v_a_2271_);
lean_dec(v_a_2270_);
lean_dec_ref(v_e_2269_);
return v_res_2279_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3(lean_object* v_00_u03b1_2280_, lean_object* v_ref_2281_, lean_object* v___y_2282_, lean_object* v___y_2283_, lean_object* v___y_2284_, lean_object* v___y_2285_, lean_object* v___y_2286_, lean_object* v___y_2287_, lean_object* v___y_2288_, lean_object* v___y_2289_){
_start:
{
lean_object* v___x_2291_; 
v___x_2291_ = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg(v_ref_2281_);
return v___x_2291_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___boxed(lean_object* v_00_u03b1_2292_, lean_object* v_ref_2293_, lean_object* v___y_2294_, lean_object* v___y_2295_, lean_object* v___y_2296_, lean_object* v___y_2297_, lean_object* v___y_2298_, lean_object* v___y_2299_, lean_object* v___y_2300_, lean_object* v___y_2301_, lean_object* v___y_2302_){
_start:
{
lean_object* v_res_2303_; 
v_res_2303_ = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3(v_00_u03b1_2292_, v_ref_2293_, v___y_2294_, v___y_2295_, v___y_2296_, v___y_2297_, v___y_2298_, v___y_2299_, v___y_2300_, v___y_2301_);
lean_dec(v___y_2301_);
lean_dec_ref(v___y_2300_);
lean_dec(v___y_2299_);
lean_dec_ref(v___y_2298_);
lean_dec(v___y_2297_);
lean_dec_ref(v___y_2296_);
lean_dec(v___y_2295_);
lean_dec(v___y_2294_);
return v_res_2303_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15(lean_object* v_00_u03b1_2304_, lean_object* v_name_2305_, lean_object* v_type_2306_, lean_object* v_val_2307_, lean_object* v_k_2308_, uint8_t v_nondep_2309_, uint8_t v_kind_2310_, lean_object* v___y_2311_, lean_object* v___y_2312_, lean_object* v___y_2313_, lean_object* v___y_2314_, lean_object* v___y_2315_, lean_object* v___y_2316_, lean_object* v___y_2317_, lean_object* v___y_2318_){
_start:
{
lean_object* v___x_2320_; 
v___x_2320_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg(v_name_2305_, v_type_2306_, v_val_2307_, v_k_2308_, v_nondep_2309_, v_kind_2310_, v___y_2311_, v___y_2312_, v___y_2313_, v___y_2314_, v___y_2315_, v___y_2316_, v___y_2317_, v___y_2318_);
return v___x_2320_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___boxed(lean_object* v_00_u03b1_2321_, lean_object* v_name_2322_, lean_object* v_type_2323_, lean_object* v_val_2324_, lean_object* v_k_2325_, lean_object* v_nondep_2326_, lean_object* v_kind_2327_, lean_object* v___y_2328_, lean_object* v___y_2329_, lean_object* v___y_2330_, lean_object* v___y_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_, lean_object* v___y_2334_, lean_object* v___y_2335_, lean_object* v___y_2336_){
_start:
{
uint8_t v_nondep_boxed_2337_; uint8_t v_kind_boxed_2338_; lean_object* v_res_2339_; 
v_nondep_boxed_2337_ = lean_unbox(v_nondep_2326_);
v_kind_boxed_2338_ = lean_unbox(v_kind_2327_);
v_res_2339_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15(v_00_u03b1_2321_, v_name_2322_, v_type_2323_, v_val_2324_, v_k_2325_, v_nondep_boxed_2337_, v_kind_boxed_2338_, v___y_2328_, v___y_2329_, v___y_2330_, v___y_2331_, v___y_2332_, v___y_2333_, v___y_2334_, v___y_2335_);
lean_dec(v___y_2335_);
lean_dec_ref(v___y_2334_);
lean_dec(v___y_2333_);
lean_dec_ref(v___y_2332_);
lean_dec(v___y_2331_);
lean_dec_ref(v___y_2330_);
lean_dec(v___y_2329_);
lean_dec(v___y_2328_);
return v_res_2339_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17(lean_object* v_00_u03b1_2340_, lean_object* v_name_2341_, uint8_t v_bi_2342_, lean_object* v_type_2343_, lean_object* v_k_2344_, uint8_t v_kind_2345_, lean_object* v___y_2346_, lean_object* v___y_2347_, lean_object* v___y_2348_, lean_object* v___y_2349_, lean_object* v___y_2350_, lean_object* v___y_2351_, lean_object* v___y_2352_, lean_object* v___y_2353_){
_start:
{
lean_object* v___x_2355_; 
v___x_2355_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17___redArg(v_name_2341_, v_bi_2342_, v_type_2343_, v_k_2344_, v_kind_2345_, v___y_2346_, v___y_2347_, v___y_2348_, v___y_2349_, v___y_2350_, v___y_2351_, v___y_2352_, v___y_2353_);
return v___x_2355_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17___boxed(lean_object* v_00_u03b1_2356_, lean_object* v_name_2357_, lean_object* v_bi_2358_, lean_object* v_type_2359_, lean_object* v_k_2360_, lean_object* v_kind_2361_, lean_object* v___y_2362_, lean_object* v___y_2363_, lean_object* v___y_2364_, lean_object* v___y_2365_, lean_object* v___y_2366_, lean_object* v___y_2367_, lean_object* v___y_2368_, lean_object* v___y_2369_, lean_object* v___y_2370_){
_start:
{
uint8_t v_bi_boxed_2371_; uint8_t v_kind_boxed_2372_; lean_object* v_res_2373_; 
v_bi_boxed_2371_ = lean_unbox(v_bi_2358_);
v_kind_boxed_2372_ = lean_unbox(v_kind_2361_);
v_res_2373_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17(v_00_u03b1_2356_, v_name_2357_, v_bi_boxed_2371_, v_type_2359_, v_k_2360_, v_kind_boxed_2372_, v___y_2362_, v___y_2363_, v___y_2364_, v___y_2365_, v___y_2366_, v___y_2367_, v___y_2368_, v___y_2369_);
lean_dec(v___y_2369_);
lean_dec_ref(v___y_2368_);
lean_dec(v___y_2367_);
lean_dec_ref(v___y_2366_);
lean_dec(v___y_2365_);
lean_dec_ref(v___y_2364_);
lean_dec(v___y_2363_);
lean_dec(v___y_2362_);
return v_res_2373_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0(lean_object* v_00_u03b2_2374_, lean_object* v_m_2375_, lean_object* v_a_2376_){
_start:
{
lean_object* v___x_2377_; 
v___x_2377_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0___redArg(v_m_2375_, v_a_2376_);
return v___x_2377_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0___boxed(lean_object* v_00_u03b2_2378_, lean_object* v_m_2379_, lean_object* v_a_2380_){
_start:
{
lean_object* v_res_2381_; 
v_res_2381_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0(v_00_u03b2_2378_, v_m_2379_, v_a_2380_);
lean_dec_ref(v_a_2380_);
lean_dec_ref(v_m_2379_);
return v_res_2381_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1(lean_object* v_00_u03b2_2382_, lean_object* v_m_2383_, lean_object* v_a_2384_, lean_object* v_b_2385_){
_start:
{
lean_object* v___x_2386_; 
v___x_2386_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1___redArg(v_m_2383_, v_a_2384_, v_b_2385_);
return v___x_2386_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9(lean_object* v_xs_2387_, lean_object* v_ys_2388_, lean_object* v_hsz_2389_, lean_object* v_x_2390_, lean_object* v_x_2391_){
_start:
{
uint8_t v___x_2392_; 
v___x_2392_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___redArg(v_xs_2387_, v_ys_2388_, v_x_2390_);
return v___x_2392_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___boxed(lean_object* v_xs_2393_, lean_object* v_ys_2394_, lean_object* v_hsz_2395_, lean_object* v_x_2396_, lean_object* v_x_2397_){
_start:
{
uint8_t v_res_2398_; lean_object* v_r_2399_; 
v_res_2398_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9(v_xs_2393_, v_ys_2394_, v_hsz_2395_, v_x_2396_, v_x_2397_);
lean_dec_ref(v_ys_2394_);
lean_dec_ref(v_xs_2393_);
v_r_2399_ = lean_box(v_res_2398_);
return v_r_2399_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10(lean_object* v_guard_x3f_2400_, lean_object* v_a_2401_, lean_object* v_args_2402_, lean_object* v_w_2403_, lean_object* v_upperBound_2404_, lean_object* v_infosNew_2405_, lean_object* v_inst_2406_, lean_object* v_R_2407_, lean_object* v_a_2408_, lean_object* v_b_2409_, lean_object* v_c_2410_, lean_object* v___y_2411_, lean_object* v___y_2412_, lean_object* v___y_2413_, lean_object* v___y_2414_, lean_object* v___y_2415_, lean_object* v___y_2416_, lean_object* v___y_2417_, lean_object* v___y_2418_){
_start:
{
lean_object* v___x_2420_; 
v___x_2420_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___redArg(v_guard_x3f_2400_, v_a_2401_, v_args_2402_, v_w_2403_, v_upperBound_2404_, v_infosNew_2405_, v_a_2408_, v_b_2409_, v___y_2411_, v___y_2412_, v___y_2413_, v___y_2414_, v___y_2415_, v___y_2416_, v___y_2417_, v___y_2418_);
return v___x_2420_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___boxed(lean_object** _args){
lean_object* v_guard_x3f_2421_ = _args[0];
lean_object* v_a_2422_ = _args[1];
lean_object* v_args_2423_ = _args[2];
lean_object* v_w_2424_ = _args[3];
lean_object* v_upperBound_2425_ = _args[4];
lean_object* v_infosNew_2426_ = _args[5];
lean_object* v_inst_2427_ = _args[6];
lean_object* v_R_2428_ = _args[7];
lean_object* v_a_2429_ = _args[8];
lean_object* v_b_2430_ = _args[9];
lean_object* v_c_2431_ = _args[10];
lean_object* v___y_2432_ = _args[11];
lean_object* v___y_2433_ = _args[12];
lean_object* v___y_2434_ = _args[13];
lean_object* v___y_2435_ = _args[14];
lean_object* v___y_2436_ = _args[15];
lean_object* v___y_2437_ = _args[16];
lean_object* v___y_2438_ = _args[17];
lean_object* v___y_2439_ = _args[18];
lean_object* v___y_2440_ = _args[19];
_start:
{
lean_object* v_res_2441_; 
v_res_2441_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10(v_guard_x3f_2421_, v_a_2422_, v_args_2423_, v_w_2424_, v_upperBound_2425_, v_infosNew_2426_, v_inst_2427_, v_R_2428_, v_a_2429_, v_b_2430_, v_c_2431_, v___y_2432_, v___y_2433_, v___y_2434_, v___y_2435_, v___y_2436_, v___y_2437_, v___y_2438_, v___y_2439_);
lean_dec(v___y_2439_);
lean_dec_ref(v___y_2438_);
lean_dec(v___y_2437_);
lean_dec_ref(v___y_2436_);
lean_dec(v___y_2435_);
lean_dec_ref(v___y_2434_);
lean_dec(v___y_2433_);
lean_dec(v___y_2432_);
lean_dec_ref(v_infosNew_2426_);
lean_dec(v_upperBound_2425_);
lean_dec_ref(v_args_2423_);
return v_res_2441_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12(lean_object* v_guard_x3f_2442_, lean_object* v_a_2443_, lean_object* v_w_2444_, lean_object* v___x_2445_, lean_object* v_upperBound_2446_, lean_object* v_inst_2447_, lean_object* v_R_2448_, lean_object* v_a_2449_, lean_object* v_b_2450_, lean_object* v_c_2451_, lean_object* v___y_2452_, lean_object* v___y_2453_, lean_object* v___y_2454_, lean_object* v___y_2455_, lean_object* v___y_2456_, lean_object* v___y_2457_, lean_object* v___y_2458_, lean_object* v___y_2459_){
_start:
{
lean_object* v___x_2461_; 
v___x_2461_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12___redArg(v_guard_x3f_2442_, v_a_2443_, v_w_2444_, v___x_2445_, v_upperBound_2446_, v_a_2449_, v_b_2450_, v___y_2452_, v___y_2453_, v___y_2454_, v___y_2455_, v___y_2456_, v___y_2457_, v___y_2458_, v___y_2459_);
return v___x_2461_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12___boxed(lean_object** _args){
lean_object* v_guard_x3f_2462_ = _args[0];
lean_object* v_a_2463_ = _args[1];
lean_object* v_w_2464_ = _args[2];
lean_object* v___x_2465_ = _args[3];
lean_object* v_upperBound_2466_ = _args[4];
lean_object* v_inst_2467_ = _args[5];
lean_object* v_R_2468_ = _args[6];
lean_object* v_a_2469_ = _args[7];
lean_object* v_b_2470_ = _args[8];
lean_object* v_c_2471_ = _args[9];
lean_object* v___y_2472_ = _args[10];
lean_object* v___y_2473_ = _args[11];
lean_object* v___y_2474_ = _args[12];
lean_object* v___y_2475_ = _args[13];
lean_object* v___y_2476_ = _args[14];
lean_object* v___y_2477_ = _args[15];
lean_object* v___y_2478_ = _args[16];
lean_object* v___y_2479_ = _args[17];
lean_object* v___y_2480_ = _args[18];
_start:
{
lean_object* v_res_2481_; 
v_res_2481_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12(v_guard_x3f_2462_, v_a_2463_, v_w_2464_, v___x_2465_, v_upperBound_2466_, v_inst_2467_, v_R_2468_, v_a_2469_, v_b_2470_, v_c_2471_, v___y_2472_, v___y_2473_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_, v___y_2478_, v___y_2479_);
lean_dec(v___y_2479_);
lean_dec_ref(v___y_2478_);
lean_dec(v___y_2477_);
lean_dec_ref(v___y_2476_);
lean_dec(v___y_2475_);
lean_dec_ref(v___y_2474_);
lean_dec(v___y_2473_);
lean_dec(v___y_2472_);
lean_dec(v_upperBound_2466_);
lean_dec_ref(v___x_2465_);
return v_res_2481_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13(lean_object* v_guard_x3f_2482_, lean_object* v_w_2483_, lean_object* v_inst_2484_, lean_object* v_a_2485_, lean_object* v___y_2486_, lean_object* v___y_2487_, lean_object* v___y_2488_, lean_object* v___y_2489_, lean_object* v___y_2490_, lean_object* v___y_2491_, lean_object* v___y_2492_, lean_object* v___y_2493_){
_start:
{
lean_object* v___x_2495_; 
v___x_2495_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___redArg(v_guard_x3f_2482_, v_w_2483_, v_a_2485_, v___y_2486_, v___y_2487_, v___y_2488_, v___y_2489_, v___y_2490_, v___y_2491_, v___y_2492_, v___y_2493_);
return v___x_2495_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___boxed(lean_object* v_guard_x3f_2496_, lean_object* v_w_2497_, lean_object* v_inst_2498_, lean_object* v_a_2499_, lean_object* v___y_2500_, lean_object* v___y_2501_, lean_object* v___y_2502_, lean_object* v___y_2503_, lean_object* v___y_2504_, lean_object* v___y_2505_, lean_object* v___y_2506_, lean_object* v___y_2507_, lean_object* v___y_2508_){
_start:
{
lean_object* v_res_2509_; 
v_res_2509_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13(v_guard_x3f_2496_, v_w_2497_, v_inst_2498_, v_a_2499_, v___y_2500_, v___y_2501_, v___y_2502_, v___y_2503_, v___y_2504_, v___y_2505_, v___y_2506_, v___y_2507_);
lean_dec(v___y_2507_);
lean_dec_ref(v___y_2506_);
lean_dec(v___y_2505_);
lean_dec_ref(v___y_2504_);
lean_dec(v___y_2503_);
lean_dec_ref(v___y_2502_);
lean_dec(v___y_2501_);
lean_dec(v___y_2500_);
return v_res_2509_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1(lean_object* v_00_u03b2_2510_, lean_object* v_a_2511_, lean_object* v_x_2512_){
_start:
{
lean_object* v___x_2513_; 
v___x_2513_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1___redArg(v_a_2511_, v_x_2512_);
return v___x_2513_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1___boxed(lean_object* v_00_u03b2_2514_, lean_object* v_a_2515_, lean_object* v_x_2516_){
_start:
{
lean_object* v_res_2517_; 
v_res_2517_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1(v_00_u03b2_2514_, v_a_2515_, v_x_2516_);
lean_dec(v_x_2516_);
lean_dec_ref(v_a_2515_);
return v_res_2517_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3(lean_object* v_00_u03b2_2518_, lean_object* v_a_2519_, lean_object* v_x_2520_){
_start:
{
uint8_t v___x_2521_; 
v___x_2521_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3___redArg(v_a_2519_, v_x_2520_);
return v___x_2521_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3___boxed(lean_object* v_00_u03b2_2522_, lean_object* v_a_2523_, lean_object* v_x_2524_){
_start:
{
uint8_t v_res_2525_; lean_object* v_r_2526_; 
v_res_2525_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3(v_00_u03b2_2522_, v_a_2523_, v_x_2524_);
lean_dec(v_x_2524_);
lean_dec_ref(v_a_2523_);
v_r_2526_ = lean_box(v_res_2525_);
return v_r_2526_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4(lean_object* v_00_u03b2_2527_, lean_object* v_data_2528_){
_start:
{
lean_object* v___x_2529_; 
v___x_2529_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4___redArg(v_data_2528_);
return v___x_2529_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__5(lean_object* v_00_u03b2_2530_, lean_object* v_a_2531_, lean_object* v_b_2532_, lean_object* v_x_2533_){
_start:
{
lean_object* v___x_2534_; 
v___x_2534_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__5___redArg(v_a_2531_, v_b_2532_, v_x_2533_);
return v___x_2534_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16(lean_object* v_00_u03b2_2535_, lean_object* v_i_2536_, lean_object* v_source_2537_, lean_object* v_target_2538_){
_start:
{
lean_object* v___x_2539_; 
v___x_2539_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16___redArg(v_i_2536_, v_source_2537_, v_target_2538_);
return v___x_2539_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16_spec__22(lean_object* v_00_u03b2_2540_, lean_object* v_x_2541_, lean_object* v_x_2542_){
_start:
{
lean_object* v___x_2543_; 
v___x_2543_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16_spec__22___redArg(v_x_2541_, v_x_2542_);
return v___x_2543_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_guardedTransformWithCache(lean_object* v_input_2544_, lean_object* v_cache_2545_, lean_object* v_pre_2546_, lean_object* v_post_2547_, lean_object* v_guard_x3f_2548_, uint8_t v_usedLetOnly_2549_, uint8_t v_skipInstances_2550_, lean_object* v_a_2551_, lean_object* v_a_2552_, lean_object* v_a_2553_, lean_object* v_a_2554_, lean_object* v_a_2555_, lean_object* v_a_2556_, lean_object* v_a_2557_){
_start:
{
lean_object* v___x_2559_; lean_object* v___x_2560_; lean_object* v___x_2561_; 
v___x_2559_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_2559_, 0, v_pre_2546_);
lean_ctor_set(v___x_2559_, 1, v_post_2547_);
lean_ctor_set_uint8(v___x_2559_, sizeof(void*)*2, v_usedLetOnly_2549_);
lean_ctor_set_uint8(v___x_2559_, sizeof(void*)*2 + 1, v_skipInstances_2550_);
v___x_2560_ = lean_st_mk_ref(v_cache_2545_);
v___x_2561_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v___x_2559_, v_guard_x3f_2548_, v_input_2544_, v___x_2560_, v_a_2551_, v_a_2552_, v_a_2553_, v_a_2554_, v_a_2555_, v_a_2556_, v_a_2557_);
if (lean_ptr_tag(v___x_2561_) == 0)
{
lean_object* v_a_2562_; lean_object* v___x_2564_; uint8_t v_isShared_2565_; uint8_t v_isSharedCheck_2571_; 
v_a_2562_ = lean_ctor_get(v___x_2561_, 0);
v_isSharedCheck_2571_ = !lean_is_exclusive(v___x_2561_);
if (v_isSharedCheck_2571_ == 0)
{
v___x_2564_ = v___x_2561_;
v_isShared_2565_ = v_isSharedCheck_2571_;
goto v_resetjp_2563_;
}
else
{
lean_inc(v_a_2562_);
lean_dec(v___x_2561_);
v___x_2564_ = lean_box(0);
v_isShared_2565_ = v_isSharedCheck_2571_;
goto v_resetjp_2563_;
}
v_resetjp_2563_:
{
lean_object* v___x_2566_; lean_object* v___x_2567_; lean_object* v___x_2569_; 
v___x_2566_ = lean_st_ref_get(v___x_2560_);
lean_dec(v___x_2560_);
v___x_2567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2567_, 0, v_a_2562_);
lean_ctor_set(v___x_2567_, 1, v___x_2566_);
if (v_isShared_2565_ == 0)
{
lean_ctor_set(v___x_2564_, 0, v___x_2567_);
v___x_2569_ = v___x_2564_;
goto v_reusejp_2568_;
}
else
{
lean_object* v_reuseFailAlloc_2570_; 
v_reuseFailAlloc_2570_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2570_, 0, v___x_2567_);
v___x_2569_ = v_reuseFailAlloc_2570_;
goto v_reusejp_2568_;
}
v_reusejp_2568_:
{
return v___x_2569_;
}
}
}
else
{
lean_object* v_a_2572_; lean_object* v___x_2574_; uint8_t v_isShared_2575_; uint8_t v_isSharedCheck_2579_; 
lean_dec(v___x_2560_);
v_a_2572_ = lean_ctor_get(v___x_2561_, 0);
v_isSharedCheck_2579_ = !lean_is_exclusive(v___x_2561_);
if (v_isSharedCheck_2579_ == 0)
{
v___x_2574_ = v___x_2561_;
v_isShared_2575_ = v_isSharedCheck_2579_;
goto v_resetjp_2573_;
}
else
{
lean_inc(v_a_2572_);
lean_dec(v___x_2561_);
v___x_2574_ = lean_box(0);
v_isShared_2575_ = v_isSharedCheck_2579_;
goto v_resetjp_2573_;
}
v_resetjp_2573_:
{
lean_object* v___x_2577_; 
if (v_isShared_2575_ == 0)
{
v___x_2577_ = v___x_2574_;
goto v_reusejp_2576_;
}
else
{
lean_object* v_reuseFailAlloc_2578_; 
v_reuseFailAlloc_2578_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2578_, 0, v_a_2572_);
v___x_2577_ = v_reuseFailAlloc_2578_;
goto v_reusejp_2576_;
}
v_reusejp_2576_:
{
return v___x_2577_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_guardedTransformWithCache___boxed(lean_object* v_input_2580_, lean_object* v_cache_2581_, lean_object* v_pre_2582_, lean_object* v_post_2583_, lean_object* v_guard_x3f_2584_, lean_object* v_usedLetOnly_2585_, lean_object* v_skipInstances_2586_, lean_object* v_a_2587_, lean_object* v_a_2588_, lean_object* v_a_2589_, lean_object* v_a_2590_, lean_object* v_a_2591_, lean_object* v_a_2592_, lean_object* v_a_2593_, lean_object* v_a_2594_){
_start:
{
uint8_t v_usedLetOnly_boxed_2595_; uint8_t v_skipInstances_boxed_2596_; lean_object* v_res_2597_; 
v_usedLetOnly_boxed_2595_ = lean_unbox(v_usedLetOnly_2585_);
v_skipInstances_boxed_2596_ = lean_unbox(v_skipInstances_2586_);
v_res_2597_ = l_Lean_Meta_Simp_Guarded_guardedTransformWithCache(v_input_2580_, v_cache_2581_, v_pre_2582_, v_post_2583_, v_guard_x3f_2584_, v_usedLetOnly_boxed_2595_, v_skipInstances_boxed_2596_, v_a_2587_, v_a_2588_, v_a_2589_, v_a_2590_, v_a_2591_, v_a_2592_, v_a_2593_);
lean_dec(v_a_2593_);
lean_dec_ref(v_a_2592_);
lean_dec(v_a_2591_);
lean_dec_ref(v_a_2590_);
lean_dec(v_a_2589_);
lean_dec_ref(v_a_2588_);
lean_dec(v_a_2587_);
return v_res_2597_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Types(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_GuardedDSimp(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Simp_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Simp_GuardedDSimp(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Simp_Types(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Simp_GuardedDSimp(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Simp_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_GuardedDSimp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Simp_GuardedDSimp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Simp_GuardedDSimp(builtin);
}
#ifdef __cplusplus
}
#endif
