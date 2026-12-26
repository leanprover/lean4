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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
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
switch(lean_obj_tag(v_x_10_))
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
default: 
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
if (lean_obj_tag(v___x_92_) == 0)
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
if (lean_obj_tag(v_snd_81_) == 0)
{
lean_del_object(v___x_95_);
goto v___jp_118_;
}
else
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
if (lean_obj_tag(v___y_196_) == 0)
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
if (lean_obj_tag(v___x_238_) == 0)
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
if (lean_obj_tag(v_e_x3f_307_) == 0)
{
lean_inc_ref(v_e_184_);
v___y_262_ = v_e_184_;
goto v___jp_261_;
}
else
{
lean_object* v_val_308_; 
v_val_308_ = lean_ctor_get(v_e_x3f_307_, 0);
lean_inc(v_val_308_);
v___y_262_ = v_val_308_;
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
if (lean_obj_tag(v_lastRewrite_x3f_265_) == 0)
{
lean_object* v___x_266_; lean_object* v___x_267_; 
v___x_266_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__1, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__1_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__1);
lean_inc_ref(v_e_184_);
lean_inc_ref(v_val_185_);
v___x_267_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0(v_val_185_, v_e_184_, v___y_262_, v_lastRewrite_x3f_265_, v_resume_x3f_220_, v_snd_216_, v_a_239_, v___x_266_, v___y_187_, v___y_188_, v___y_189_, v___y_190_, v___y_191_, v___y_192_, v___y_193_);
v___y_196_ = v___x_267_;
goto v___jp_195_;
}
else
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
if (lean_obj_tag(v___x_277_) == 0)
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
if (lean_obj_tag(v___x_358_) == 0)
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
if (lean_obj_tag(v_fst_363_) == 0)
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
else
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
if (lean_obj_tag(v_r_459_) == 0)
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
if (lean_obj_tag(v_x_528_) == 0)
{
return v_x_527_;
}
else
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
lean_object* v_es_560_; lean_object* v___x_561_; lean_object* v_source_562_; lean_object* v_target_563_; lean_object* v___x_564_; lean_object* v___x_565_; 
v_es_560_ = lean_array_fget(v_source_556_, v_i_555_);
v___x_561_ = lean_box(0);
v_source_562_ = lean_array_fset(v_source_556_, v_i_555_, v___x_561_);
v_target_563_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16_spec__22___redArg(v_target_557_, v_es_560_);
v___x_564_ = lean_unsigned_to_nat(1u);
v___x_565_ = lean_nat_add(v_i_555_, v___x_564_);
lean_dec(v_i_555_);
v_i_555_ = v___x_565_;
v_source_556_ = v_source_562_;
v_target_557_ = v_target_563_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4___redArg(lean_object* v_data_567_){
_start:
{
lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v_nbuckets_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; 
v___x_568_ = lean_array_get_size(v_data_567_);
v___x_569_ = lean_unsigned_to_nat(2u);
v_nbuckets_570_ = lean_nat_mul(v___x_568_, v___x_569_);
v___x_571_ = lean_unsigned_to_nat(0u);
v___x_572_ = lean_box(0);
v___x_573_ = lean_mk_array(v_nbuckets_570_, v___x_572_);
v___x_574_ = lean_array_propagate_mark(v_data_567_, v___x_573_);
v___x_575_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16___redArg(v___x_571_, v_data_567_, v___x_574_);
return v___x_575_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__5___redArg(lean_object* v_a_576_, lean_object* v_b_577_, lean_object* v_x_578_){
_start:
{
if (lean_obj_tag(v_x_578_) == 0)
{
lean_dec(v_b_577_);
lean_dec_ref(v_a_576_);
return v_x_578_;
}
else
{
lean_object* v_key_579_; lean_object* v_value_580_; lean_object* v_tail_581_; lean_object* v___x_583_; uint8_t v_isShared_584_; uint8_t v_isSharedCheck_593_; 
v_key_579_ = lean_ctor_get(v_x_578_, 0);
v_value_580_ = lean_ctor_get(v_x_578_, 1);
v_tail_581_ = lean_ctor_get(v_x_578_, 2);
v_isSharedCheck_593_ = !lean_is_exclusive(v_x_578_);
if (v_isSharedCheck_593_ == 0)
{
v___x_583_ = v_x_578_;
v_isShared_584_ = v_isSharedCheck_593_;
goto v_resetjp_582_;
}
else
{
lean_inc(v_tail_581_);
lean_inc(v_value_580_);
lean_inc(v_key_579_);
lean_dec(v_x_578_);
v___x_583_ = lean_box(0);
v_isShared_584_ = v_isSharedCheck_593_;
goto v_resetjp_582_;
}
v_resetjp_582_:
{
uint8_t v___x_585_; 
v___x_585_ = l_Lean_ExprStructEq_beq(v_key_579_, v_a_576_);
if (v___x_585_ == 0)
{
lean_object* v___x_586_; lean_object* v___x_588_; 
v___x_586_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__5___redArg(v_a_576_, v_b_577_, v_tail_581_);
if (v_isShared_584_ == 0)
{
lean_ctor_set(v___x_583_, 2, v___x_586_);
v___x_588_ = v___x_583_;
goto v_reusejp_587_;
}
else
{
lean_object* v_reuseFailAlloc_589_; 
v_reuseFailAlloc_589_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_589_, 0, v_key_579_);
lean_ctor_set(v_reuseFailAlloc_589_, 1, v_value_580_);
lean_ctor_set(v_reuseFailAlloc_589_, 2, v___x_586_);
v___x_588_ = v_reuseFailAlloc_589_;
goto v_reusejp_587_;
}
v_reusejp_587_:
{
return v___x_588_;
}
}
else
{
lean_object* v___x_591_; 
lean_dec(v_value_580_);
lean_dec(v_key_579_);
if (v_isShared_584_ == 0)
{
lean_ctor_set(v___x_583_, 1, v_b_577_);
lean_ctor_set(v___x_583_, 0, v_a_576_);
v___x_591_ = v___x_583_;
goto v_reusejp_590_;
}
else
{
lean_object* v_reuseFailAlloc_592_; 
v_reuseFailAlloc_592_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_592_, 0, v_a_576_);
lean_ctor_set(v_reuseFailAlloc_592_, 1, v_b_577_);
lean_ctor_set(v_reuseFailAlloc_592_, 2, v_tail_581_);
v___x_591_ = v_reuseFailAlloc_592_;
goto v_reusejp_590_;
}
v_reusejp_590_:
{
return v___x_591_;
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3___redArg(lean_object* v_a_594_, lean_object* v_x_595_){
_start:
{
if (lean_obj_tag(v_x_595_) == 0)
{
uint8_t v___x_596_; 
v___x_596_ = 0;
return v___x_596_;
}
else
{
lean_object* v_key_597_; lean_object* v_tail_598_; uint8_t v___x_599_; 
v_key_597_ = lean_ctor_get(v_x_595_, 0);
v_tail_598_ = lean_ctor_get(v_x_595_, 2);
v___x_599_ = l_Lean_ExprStructEq_beq(v_key_597_, v_a_594_);
if (v___x_599_ == 0)
{
v_x_595_ = v_tail_598_;
goto _start;
}
else
{
return v___x_599_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3___redArg___boxed(lean_object* v_a_601_, lean_object* v_x_602_){
_start:
{
uint8_t v_res_603_; lean_object* v_r_604_; 
v_res_603_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3___redArg(v_a_601_, v_x_602_);
lean_dec(v_x_602_);
lean_dec_ref(v_a_601_);
v_r_604_ = lean_box(v_res_603_);
return v_r_604_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1___redArg(lean_object* v_m_605_, lean_object* v_a_606_, lean_object* v_b_607_){
_start:
{
lean_object* v_size_608_; lean_object* v_buckets_609_; lean_object* v___x_611_; uint8_t v_isShared_612_; uint8_t v_isSharedCheck_652_; 
v_size_608_ = lean_ctor_get(v_m_605_, 0);
v_buckets_609_ = lean_ctor_get(v_m_605_, 1);
v_isSharedCheck_652_ = !lean_is_exclusive(v_m_605_);
if (v_isSharedCheck_652_ == 0)
{
v___x_611_ = v_m_605_;
v_isShared_612_ = v_isSharedCheck_652_;
goto v_resetjp_610_;
}
else
{
lean_inc(v_buckets_609_);
lean_inc(v_size_608_);
lean_dec(v_m_605_);
v___x_611_ = lean_box(0);
v_isShared_612_ = v_isSharedCheck_652_;
goto v_resetjp_610_;
}
v_resetjp_610_:
{
lean_object* v___x_613_; uint64_t v___x_614_; uint64_t v___x_615_; uint64_t v___x_616_; uint64_t v_fold_617_; uint64_t v___x_618_; uint64_t v___x_619_; uint64_t v___x_620_; size_t v___x_621_; size_t v___x_622_; size_t v___x_623_; size_t v___x_624_; size_t v___x_625_; lean_object* v_bkt_626_; uint8_t v___x_627_; 
v___x_613_ = lean_array_get_size(v_buckets_609_);
v___x_614_ = l_Lean_ExprStructEq_hash(v_a_606_);
v___x_615_ = 32ULL;
v___x_616_ = lean_uint64_shift_right(v___x_614_, v___x_615_);
v_fold_617_ = lean_uint64_xor(v___x_614_, v___x_616_);
v___x_618_ = 16ULL;
v___x_619_ = lean_uint64_shift_right(v_fold_617_, v___x_618_);
v___x_620_ = lean_uint64_xor(v_fold_617_, v___x_619_);
v___x_621_ = lean_uint64_to_usize(v___x_620_);
v___x_622_ = lean_usize_of_nat(v___x_613_);
v___x_623_ = ((size_t)1ULL);
v___x_624_ = lean_usize_sub(v___x_622_, v___x_623_);
v___x_625_ = lean_usize_land(v___x_621_, v___x_624_);
v_bkt_626_ = lean_array_uget_borrowed(v_buckets_609_, v___x_625_);
v___x_627_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3___redArg(v_a_606_, v_bkt_626_);
if (v___x_627_ == 0)
{
lean_object* v___x_628_; lean_object* v_size_x27_629_; lean_object* v___x_630_; lean_object* v_buckets_x27_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; uint8_t v___x_637_; 
v___x_628_ = lean_unsigned_to_nat(1u);
v_size_x27_629_ = lean_nat_add(v_size_608_, v___x_628_);
lean_dec(v_size_608_);
lean_inc(v_bkt_626_);
v___x_630_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_630_, 0, v_a_606_);
lean_ctor_set(v___x_630_, 1, v_b_607_);
lean_ctor_set(v___x_630_, 2, v_bkt_626_);
v_buckets_x27_631_ = lean_array_uset(v_buckets_609_, v___x_625_, v___x_630_);
v___x_632_ = lean_unsigned_to_nat(4u);
v___x_633_ = lean_nat_mul(v_size_x27_629_, v___x_632_);
v___x_634_ = lean_unsigned_to_nat(3u);
v___x_635_ = lean_nat_div(v___x_633_, v___x_634_);
lean_dec(v___x_633_);
v___x_636_ = lean_array_get_size(v_buckets_x27_631_);
v___x_637_ = lean_nat_dec_le(v___x_635_, v___x_636_);
lean_dec(v___x_635_);
if (v___x_637_ == 0)
{
lean_object* v_val_638_; lean_object* v___x_640_; 
v_val_638_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4___redArg(v_buckets_x27_631_);
if (v_isShared_612_ == 0)
{
lean_ctor_set(v___x_611_, 1, v_val_638_);
lean_ctor_set(v___x_611_, 0, v_size_x27_629_);
v___x_640_ = v___x_611_;
goto v_reusejp_639_;
}
else
{
lean_object* v_reuseFailAlloc_641_; 
v_reuseFailAlloc_641_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_641_, 0, v_size_x27_629_);
lean_ctor_set(v_reuseFailAlloc_641_, 1, v_val_638_);
v___x_640_ = v_reuseFailAlloc_641_;
goto v_reusejp_639_;
}
v_reusejp_639_:
{
return v___x_640_;
}
}
else
{
lean_object* v___x_643_; 
if (v_isShared_612_ == 0)
{
lean_ctor_set(v___x_611_, 1, v_buckets_x27_631_);
lean_ctor_set(v___x_611_, 0, v_size_x27_629_);
v___x_643_ = v___x_611_;
goto v_reusejp_642_;
}
else
{
lean_object* v_reuseFailAlloc_644_; 
v_reuseFailAlloc_644_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_644_, 0, v_size_x27_629_);
lean_ctor_set(v_reuseFailAlloc_644_, 1, v_buckets_x27_631_);
v___x_643_ = v_reuseFailAlloc_644_;
goto v_reusejp_642_;
}
v_reusejp_642_:
{
return v___x_643_;
}
}
}
else
{
lean_object* v___x_645_; lean_object* v_buckets_x27_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_650_; 
lean_inc(v_bkt_626_);
v___x_645_ = lean_box(0);
v_buckets_x27_646_ = lean_array_uset(v_buckets_609_, v___x_625_, v___x_645_);
v___x_647_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__5___redArg(v_a_606_, v_b_607_, v_bkt_626_);
v___x_648_ = lean_array_uset(v_buckets_x27_646_, v___x_625_, v___x_647_);
if (v_isShared_612_ == 0)
{
lean_ctor_set(v___x_611_, 1, v___x_648_);
v___x_650_ = v___x_611_;
goto v_reusejp_649_;
}
else
{
lean_object* v_reuseFailAlloc_651_; 
v_reuseFailAlloc_651_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_651_, 0, v_size_608_);
lean_ctor_set(v_reuseFailAlloc_651_, 1, v___x_648_);
v___x_650_ = v_reuseFailAlloc_651_;
goto v_reusejp_649_;
}
v_reusejp_649_:
{
return v___x_650_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1___redArg(lean_object* v_a_653_, lean_object* v_x_654_){
_start:
{
if (lean_obj_tag(v_x_654_) == 0)
{
lean_object* v___x_655_; 
v___x_655_ = lean_box(0);
return v___x_655_;
}
else
{
lean_object* v_key_656_; lean_object* v_value_657_; lean_object* v_tail_658_; uint8_t v___x_659_; 
v_key_656_ = lean_ctor_get(v_x_654_, 0);
v_value_657_ = lean_ctor_get(v_x_654_, 1);
v_tail_658_ = lean_ctor_get(v_x_654_, 2);
v___x_659_ = l_Lean_ExprStructEq_beq(v_key_656_, v_a_653_);
if (v___x_659_ == 0)
{
v_x_654_ = v_tail_658_;
goto _start;
}
else
{
lean_object* v___x_661_; 
lean_inc(v_value_657_);
v___x_661_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_661_, 0, v_value_657_);
return v___x_661_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1___redArg___boxed(lean_object* v_a_662_, lean_object* v_x_663_){
_start:
{
lean_object* v_res_664_; 
v_res_664_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1___redArg(v_a_662_, v_x_663_);
lean_dec(v_x_663_);
lean_dec_ref(v_a_662_);
return v_res_664_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0___redArg(lean_object* v_m_665_, lean_object* v_a_666_){
_start:
{
lean_object* v_buckets_667_; lean_object* v___x_668_; uint64_t v___x_669_; uint64_t v___x_670_; uint64_t v___x_671_; uint64_t v_fold_672_; uint64_t v___x_673_; uint64_t v___x_674_; uint64_t v___x_675_; size_t v___x_676_; size_t v___x_677_; size_t v___x_678_; size_t v___x_679_; size_t v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; 
v_buckets_667_ = lean_ctor_get(v_m_665_, 1);
v___x_668_ = lean_array_get_size(v_buckets_667_);
v___x_669_ = l_Lean_ExprStructEq_hash(v_a_666_);
v___x_670_ = 32ULL;
v___x_671_ = lean_uint64_shift_right(v___x_669_, v___x_670_);
v_fold_672_ = lean_uint64_xor(v___x_669_, v___x_671_);
v___x_673_ = 16ULL;
v___x_674_ = lean_uint64_shift_right(v_fold_672_, v___x_673_);
v___x_675_ = lean_uint64_xor(v_fold_672_, v___x_674_);
v___x_676_ = lean_uint64_to_usize(v___x_675_);
v___x_677_ = lean_usize_of_nat(v___x_668_);
v___x_678_ = ((size_t)1ULL);
v___x_679_ = lean_usize_sub(v___x_677_, v___x_678_);
v___x_680_ = lean_usize_land(v___x_676_, v___x_679_);
v___x_681_ = lean_array_uget_borrowed(v_buckets_667_, v___x_680_);
v___x_682_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1___redArg(v_a_666_, v___x_681_);
return v___x_682_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0___redArg___boxed(lean_object* v_m_683_, lean_object* v_a_684_){
_start:
{
lean_object* v_res_685_; 
v_res_685_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0___redArg(v_m_683_, v_a_684_);
lean_dec_ref(v_a_684_);
lean_dec_ref(v_m_683_);
return v_res_685_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___redArg(lean_object* v_xs_686_, lean_object* v_ys_687_, lean_object* v_x_688_){
_start:
{
lean_object* v_zero_689_; uint8_t v_isZero_690_; 
v_zero_689_ = lean_unsigned_to_nat(0u);
v_isZero_690_ = lean_nat_dec_eq(v_x_688_, v_zero_689_);
if (v_isZero_690_ == 1)
{
lean_dec(v_x_688_);
return v_isZero_690_;
}
else
{
lean_object* v_one_691_; lean_object* v_n_692_; lean_object* v___x_693_; lean_object* v___x_694_; uint8_t v___x_695_; 
v_one_691_ = lean_unsigned_to_nat(1u);
v_n_692_ = lean_nat_sub(v_x_688_, v_one_691_);
lean_dec(v_x_688_);
v___x_693_ = lean_array_fget_borrowed(v_xs_686_, v_n_692_);
v___x_694_ = lean_array_fget_borrowed(v_ys_687_, v_n_692_);
v___x_695_ = lean_expr_eqv(v___x_693_, v___x_694_);
if (v___x_695_ == 0)
{
lean_dec(v_n_692_);
return v___x_695_;
}
else
{
v_x_688_ = v_n_692_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___redArg___boxed(lean_object* v_xs_697_, lean_object* v_ys_698_, lean_object* v_x_699_){
_start:
{
uint8_t v_res_700_; lean_object* v_r_701_; 
v_res_700_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___redArg(v_xs_697_, v_ys_698_, v_x_699_);
lean_dec_ref(v_ys_698_);
lean_dec_ref(v_xs_697_);
v_r_701_ = lean_box(v_res_700_);
return v_r_701_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__8(lean_object* v_as_702_, size_t v_i_703_, size_t v_stop_704_){
_start:
{
uint8_t v___x_705_; 
v___x_705_ = lean_usize_dec_eq(v_i_703_, v_stop_704_);
if (v___x_705_ == 0)
{
lean_object* v___x_706_; uint8_t v___x_707_; 
v___x_706_ = lean_array_uget_borrowed(v_as_702_, v_i_703_);
v___x_707_ = l_Lean_Meta_Simp_Guarded_couldBeInstanceParam(v___x_706_);
if (v___x_707_ == 0)
{
size_t v___x_708_; size_t v___x_709_; 
v___x_708_ = ((size_t)1ULL);
v___x_709_ = lean_usize_add(v_i_703_, v___x_708_);
v_i_703_ = v___x_709_;
goto _start;
}
else
{
return v___x_707_;
}
}
else
{
uint8_t v___x_711_; 
v___x_711_ = 0;
return v___x_711_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__8___boxed(lean_object* v_as_712_, lean_object* v_i_713_, lean_object* v_stop_714_){
_start:
{
size_t v_i_boxed_715_; size_t v_stop_boxed_716_; uint8_t v_res_717_; lean_object* v_r_718_; 
v_i_boxed_715_ = lean_unbox_usize(v_i_713_);
lean_dec(v_i_713_);
v_stop_boxed_716_ = lean_unbox_usize(v_stop_714_);
lean_dec(v_stop_714_);
v_res_717_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__8(v_as_712_, v_i_boxed_715_, v_stop_boxed_716_);
lean_dec_ref(v_as_712_);
v_r_718_ = lean_box(v_res_717_);
return v_r_718_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp___lam__0(lean_object* v___x_719_, lean_object* v_infos_720_){
_start:
{
lean_object* v___x_721_; uint8_t v___x_722_; 
v___x_721_ = lean_array_get_size(v_infos_720_);
v___x_722_ = lean_nat_dec_lt(v___x_721_, v___x_719_);
if (v___x_722_ == 0)
{
lean_object* v___x_723_; uint8_t v___x_724_; 
v___x_723_ = lean_unsigned_to_nat(0u);
v___x_724_ = lean_nat_dec_lt(v___x_723_, v___x_721_);
if (v___x_724_ == 0)
{
return v___x_724_;
}
else
{
if (v___x_724_ == 0)
{
return v___x_724_;
}
else
{
size_t v___x_725_; size_t v___x_726_; uint8_t v___x_727_; 
v___x_725_ = ((size_t)0ULL);
v___x_726_ = lean_usize_of_nat(v___x_721_);
v___x_727_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__8(v_infos_720_, v___x_725_, v___x_726_);
return v___x_727_;
}
}
}
else
{
return v___x_722_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp___lam__0___boxed(lean_object* v___x_728_, lean_object* v_infos_729_){
_start:
{
uint8_t v_res_730_; lean_object* v_r_731_; 
v_res_730_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp___lam__0(v___x_728_, v_infos_729_);
lean_dec_ref(v_infos_729_);
lean_dec(v___x_728_);
v_r_731_ = lean_box(v_res_730_);
return v_r_731_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren_spec__5(lean_object* v_msg_732_){
_start:
{
lean_object* v___x_733_; lean_object* v___x_734_; 
v___x_733_ = l_Lean_instInhabitedExpr;
v___x_734_ = lean_panic_fn_borrowed(v___x_733_, v_msg_732_);
return v___x_734_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__3(void){
_start:
{
lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; 
v___x_738_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__2));
v___x_739_ = lean_unsigned_to_nat(27u);
v___x_740_ = lean_unsigned_to_nat(2085u);
v___x_741_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__1));
v___x_742_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__0));
v___x_743_ = l_mkPanicMessageWithDecl(v___x_742_, v___x_741_, v___x_740_, v___x_739_, v___x_738_);
return v___x_743_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0(lean_object* v_w_744_, lean_object* v_fvars_745_, lean_object* v_eInst_746_, lean_object* v_t_747_, lean_object* v_v_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_, lean_object* v___y_752_){
_start:
{
lean_object* v___y_755_; 
if (lean_obj_tag(v_eInst_746_) == 8)
{
lean_object* v_declName_760_; lean_object* v_type_761_; lean_object* v_value_762_; lean_object* v_body_763_; uint8_t v_nondep_764_; lean_object* v___x_765_; size_t v___x_766_; size_t v___x_767_; uint8_t v___x_768_; 
v_declName_760_ = lean_ctor_get(v_eInst_746_, 0);
v_type_761_ = lean_ctor_get(v_eInst_746_, 1);
v_value_762_ = lean_ctor_get(v_eInst_746_, 2);
v_body_763_ = lean_ctor_get(v_eInst_746_, 3);
v_nondep_764_ = lean_ctor_get_uint8(v_eInst_746_, sizeof(void*)*4 + 8);
v___x_765_ = l_Lean_Expr_letBody_x21(v_eInst_746_);
v___x_766_ = lean_ptr_addr(v_type_761_);
v___x_767_ = lean_ptr_addr(v_t_747_);
v___x_768_ = lean_usize_dec_eq(v___x_766_, v___x_767_);
if (v___x_768_ == 0)
{
lean_object* v___x_769_; 
lean_inc(v_declName_760_);
lean_dec_ref_known(v_eInst_746_, 4);
v___x_769_ = l_Lean_Expr_letE___override(v_declName_760_, v_t_747_, v_v_748_, v___x_765_, v_nondep_764_);
v___y_755_ = v___x_769_;
goto v___jp_754_;
}
else
{
size_t v___x_770_; size_t v___x_771_; uint8_t v___x_772_; 
v___x_770_ = lean_ptr_addr(v_value_762_);
v___x_771_ = lean_ptr_addr(v_v_748_);
v___x_772_ = lean_usize_dec_eq(v___x_770_, v___x_771_);
if (v___x_772_ == 0)
{
lean_object* v___x_773_; 
lean_inc(v_declName_760_);
lean_dec_ref_known(v_eInst_746_, 4);
v___x_773_ = l_Lean_Expr_letE___override(v_declName_760_, v_t_747_, v_v_748_, v___x_765_, v_nondep_764_);
v___y_755_ = v___x_773_;
goto v___jp_754_;
}
else
{
size_t v___x_774_; size_t v___x_775_; uint8_t v___x_776_; 
v___x_774_ = lean_ptr_addr(v_body_763_);
v___x_775_ = lean_ptr_addr(v___x_765_);
v___x_776_ = lean_usize_dec_eq(v___x_774_, v___x_775_);
if (v___x_776_ == 0)
{
lean_object* v___x_777_; 
lean_inc(v_declName_760_);
lean_dec_ref_known(v_eInst_746_, 4);
v___x_777_ = l_Lean_Expr_letE___override(v_declName_760_, v_t_747_, v_v_748_, v___x_765_, v_nondep_764_);
v___y_755_ = v___x_777_;
goto v___jp_754_;
}
else
{
lean_dec_ref(v___x_765_);
lean_dec_ref(v_v_748_);
lean_dec_ref(v_t_747_);
v___y_755_ = v_eInst_746_;
goto v___jp_754_;
}
}
}
}
else
{
lean_object* v___x_778_; lean_object* v___x_779_; 
lean_dec_ref(v_v_748_);
lean_dec_ref(v_t_747_);
lean_dec_ref(v_eInst_746_);
v___x_778_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__3, &l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__3);
v___x_779_ = l_panic___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren_spec__5(v___x_778_);
v___y_755_ = v___x_779_;
goto v___jp_754_;
}
v___jp_754_:
{
uint8_t v_usedLetOnly_756_; uint8_t v___x_757_; uint8_t v___x_758_; lean_object* v___x_759_; 
v_usedLetOnly_756_ = lean_ctor_get_uint8(v_w_744_, sizeof(void*)*2);
v___x_757_ = 0;
v___x_758_ = 1;
v___x_759_ = l_Lean_Meta_mkLetFVars(v_fvars_745_, v___y_755_, v_usedLetOnly_756_, v___x_757_, v___x_758_, v___y_749_, v___y_750_, v___y_751_, v___y_752_);
return v___x_759_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___boxed(lean_object* v_w_780_, lean_object* v_fvars_781_, lean_object* v_eInst_782_, lean_object* v_t_783_, lean_object* v_v_784_, lean_object* v___y_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_){
_start:
{
lean_object* v_res_790_; 
v_res_790_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0(v_w_780_, v_fvars_781_, v_eInst_782_, v_t_783_, v_v_784_, v___y_785_, v___y_786_, v___y_787_, v___y_788_);
lean_dec(v___y_788_);
lean_dec_ref(v___y_787_);
lean_dec(v___y_786_);
lean_dec_ref(v___y_785_);
lean_dec_ref(v_fvars_781_);
lean_dec_ref(v_w_780_);
return v_res_790_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__2(lean_object* v_rebuild_791_, lean_object* v_a_792_, lean_object* v_v_793_, lean_object* v___y_794_, lean_object* v___y_795_, lean_object* v___y_796_, lean_object* v___y_797_){
_start:
{
lean_object* v___x_799_; 
lean_inc(v___y_797_);
lean_inc_ref(v___y_796_);
lean_inc(v___y_795_);
lean_inc_ref(v___y_794_);
v___x_799_ = lean_apply_7(v_rebuild_791_, v_a_792_, v_v_793_, v___y_794_, v___y_795_, v___y_796_, v___y_797_, lean_box(0));
return v___x_799_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__2___boxed(lean_object* v_rebuild_800_, lean_object* v_a_801_, lean_object* v_v_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_){
_start:
{
lean_object* v_res_808_; 
v_res_808_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__2(v_rebuild_800_, v_a_801_, v_v_802_, v___y_803_, v___y_804_, v___y_805_, v___y_806_);
lean_dec(v___y_806_);
lean_dec_ref(v___y_805_);
lean_dec(v___y_804_);
lean_dec_ref(v___y_803_);
return v_res_808_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__1(lean_object* v_rebuild_809_, lean_object* v_v_810_, lean_object* v_t_811_, lean_object* v___y_812_, lean_object* v___y_813_, lean_object* v___y_814_, lean_object* v___y_815_){
_start:
{
lean_object* v___x_817_; 
lean_inc(v___y_815_);
lean_inc_ref(v___y_814_);
lean_inc(v___y_813_);
lean_inc_ref(v___y_812_);
v___x_817_ = lean_apply_7(v_rebuild_809_, v_t_811_, v_v_810_, v___y_812_, v___y_813_, v___y_814_, v___y_815_, lean_box(0));
return v___x_817_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__1___boxed(lean_object* v_rebuild_818_, lean_object* v_v_819_, lean_object* v_t_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_, lean_object* v___y_825_){
_start:
{
lean_object* v_res_826_; 
v_res_826_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__1(v_rebuild_818_, v_v_819_, v_t_820_, v___y_821_, v___y_822_, v___y_823_, v___y_824_);
lean_dec(v___y_824_);
lean_dec_ref(v___y_823_);
lean_dec(v___y_822_);
lean_dec_ref(v___y_821_);
return v_res_826_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__4(lean_object* v_w_827_, lean_object* v_fvars_828_, lean_object* v_b_829_, lean_object* v___y_830_, lean_object* v___y_831_, lean_object* v___y_832_, lean_object* v___y_833_){
_start:
{
uint8_t v_usedLetOnly_835_; uint8_t v___x_836_; uint8_t v___x_837_; lean_object* v___x_838_; 
v_usedLetOnly_835_ = lean_ctor_get_uint8(v_w_827_, sizeof(void*)*2);
v___x_836_ = 0;
v___x_837_ = 1;
v___x_838_ = l_Lean_Meta_mkLetFVars(v_fvars_828_, v_b_829_, v_usedLetOnly_835_, v___x_836_, v___x_837_, v___y_830_, v___y_831_, v___y_832_, v___y_833_);
return v___x_838_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__4___boxed(lean_object* v_w_839_, lean_object* v_fvars_840_, lean_object* v_b_841_, lean_object* v___y_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_, lean_object* v___y_846_){
_start:
{
lean_object* v_res_847_; 
v_res_847_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__4(v_w_839_, v_fvars_840_, v_b_841_, v___y_842_, v___y_843_, v___y_844_, v___y_845_);
lean_dec(v___y_845_);
lean_dec_ref(v___y_844_);
lean_dec(v___y_843_);
lean_dec_ref(v___y_842_);
lean_dec_ref(v_fvars_840_);
lean_dec_ref(v_w_839_);
return v_res_847_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg___lam__0(lean_object* v_k_848_, lean_object* v___y_849_, lean_object* v___y_850_, lean_object* v___y_851_, lean_object* v___y_852_, lean_object* v_b_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_){
_start:
{
lean_object* v___x_859_; 
lean_inc(v___y_857_);
lean_inc_ref(v___y_856_);
lean_inc(v___y_855_);
lean_inc_ref(v___y_854_);
lean_inc(v___y_852_);
lean_inc_ref(v___y_851_);
lean_inc(v___y_850_);
lean_inc(v___y_849_);
v___x_859_ = lean_apply_10(v_k_848_, v_b_853_, v___y_849_, v___y_850_, v___y_851_, v___y_852_, v___y_854_, v___y_855_, v___y_856_, v___y_857_, lean_box(0));
return v___x_859_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg___lam__0___boxed(lean_object* v_k_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v_b_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_){
_start:
{
lean_object* v_res_871_; 
v_res_871_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg___lam__0(v_k_860_, v___y_861_, v___y_862_, v___y_863_, v___y_864_, v_b_865_, v___y_866_, v___y_867_, v___y_868_, v___y_869_);
lean_dec(v___y_869_);
lean_dec_ref(v___y_868_);
lean_dec(v___y_867_);
lean_dec_ref(v___y_866_);
lean_dec(v___y_864_);
lean_dec_ref(v___y_863_);
lean_dec(v___y_862_);
lean_dec(v___y_861_);
return v_res_871_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg(lean_object* v_name_872_, lean_object* v_type_873_, lean_object* v_val_874_, lean_object* v_k_875_, uint8_t v_nondep_876_, uint8_t v_kind_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_){
_start:
{
lean_object* v___f_887_; lean_object* v___x_888_; 
lean_inc(v___y_881_);
lean_inc_ref(v___y_880_);
lean_inc(v___y_879_);
lean_inc(v___y_878_);
v___f_887_ = lean_alloc_closure((void*)(l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg___lam__0___boxed), 11, 5);
lean_closure_set(v___f_887_, 0, v_k_875_);
lean_closure_set(v___f_887_, 1, v___y_878_);
lean_closure_set(v___f_887_, 2, v___y_879_);
lean_closure_set(v___f_887_, 3, v___y_880_);
lean_closure_set(v___f_887_, 4, v___y_881_);
v___x_888_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_872_, v_type_873_, v_val_874_, v___f_887_, v_nondep_876_, v_kind_877_, v___y_882_, v___y_883_, v___y_884_, v___y_885_);
if (lean_obj_tag(v___x_888_) == 0)
{
return v___x_888_;
}
else
{
lean_object* v_a_889_; lean_object* v___x_891_; uint8_t v_isShared_892_; uint8_t v_isSharedCheck_896_; 
v_a_889_ = lean_ctor_get(v___x_888_, 0);
v_isSharedCheck_896_ = !lean_is_exclusive(v___x_888_);
if (v_isSharedCheck_896_ == 0)
{
v___x_891_ = v___x_888_;
v_isShared_892_ = v_isSharedCheck_896_;
goto v_resetjp_890_;
}
else
{
lean_inc(v_a_889_);
lean_dec(v___x_888_);
v___x_891_ = lean_box(0);
v_isShared_892_ = v_isSharedCheck_896_;
goto v_resetjp_890_;
}
v_resetjp_890_:
{
lean_object* v___x_894_; 
if (v_isShared_892_ == 0)
{
v___x_894_ = v___x_891_;
goto v_reusejp_893_;
}
else
{
lean_object* v_reuseFailAlloc_895_; 
v_reuseFailAlloc_895_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_895_, 0, v_a_889_);
v___x_894_ = v_reuseFailAlloc_895_;
goto v_reusejp_893_;
}
v_reusejp_893_:
{
return v___x_894_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg___boxed(lean_object* v_name_897_, lean_object* v_type_898_, lean_object* v_val_899_, lean_object* v_k_900_, lean_object* v_nondep_901_, lean_object* v_kind_902_, lean_object* v___y_903_, lean_object* v___y_904_, lean_object* v___y_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_){
_start:
{
uint8_t v_nondep_boxed_912_; uint8_t v_kind_boxed_913_; lean_object* v_res_914_; 
v_nondep_boxed_912_ = lean_unbox(v_nondep_901_);
v_kind_boxed_913_ = lean_unbox(v_kind_902_);
v_res_914_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg(v_name_897_, v_type_898_, v_val_899_, v_k_900_, v_nondep_boxed_912_, v_kind_boxed_913_, v___y_903_, v___y_904_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_);
lean_dec(v___y_910_);
lean_dec_ref(v___y_909_);
lean_dec(v___y_908_);
lean_dec_ref(v___y_907_);
lean_dec(v___y_906_);
lean_dec_ref(v___y_905_);
lean_dec(v___y_904_);
lean_dec(v___y_903_);
return v_res_914_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__0(lean_object* v_expr_915_, lean_object* v_data_916_, lean_object* v_e_917_, lean_object* v_b_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_, lean_object* v___y_922_){
_start:
{
size_t v___x_924_; size_t v___x_925_; uint8_t v___x_926_; 
v___x_924_ = lean_ptr_addr(v_expr_915_);
v___x_925_ = lean_ptr_addr(v_b_918_);
v___x_926_ = lean_usize_dec_eq(v___x_924_, v___x_925_);
if (v___x_926_ == 0)
{
lean_object* v___x_927_; lean_object* v___x_928_; 
lean_dec_ref(v_e_917_);
v___x_927_ = l_Lean_Expr_mdata___override(v_data_916_, v_b_918_);
v___x_928_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_928_, 0, v___x_927_);
return v___x_928_;
}
else
{
lean_object* v___x_929_; 
lean_dec_ref(v_b_918_);
lean_dec(v_data_916_);
v___x_929_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_929_, 0, v_e_917_);
return v___x_929_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__0___boxed(lean_object* v_expr_930_, lean_object* v_data_931_, lean_object* v_e_932_, lean_object* v_b_933_, lean_object* v___y_934_, lean_object* v___y_935_, lean_object* v___y_936_, lean_object* v___y_937_, lean_object* v___y_938_){
_start:
{
lean_object* v_res_939_; 
v_res_939_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__0(v_expr_930_, v_data_931_, v_e_932_, v_b_933_, v___y_934_, v___y_935_, v___y_936_, v___y_937_);
lean_dec(v___y_937_);
lean_dec_ref(v___y_936_);
lean_dec(v___y_935_);
lean_dec_ref(v___y_934_);
lean_dec_ref(v_expr_930_);
return v_res_939_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__2(void){
_start:
{
lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; 
v___x_942_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__1));
v___x_943_ = lean_unsigned_to_nat(20u);
v___x_944_ = lean_unsigned_to_nat(2063u);
v___x_945_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__0));
v___x_946_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__0));
v___x_947_ = l_mkPanicMessageWithDecl(v___x_946_, v___x_945_, v___x_944_, v___x_943_, v___x_942_);
return v___x_947_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0(lean_object* v_fvars_948_, lean_object* v_eInst_949_, lean_object* v_d_950_, lean_object* v___y_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_){
_start:
{
lean_object* v___y_957_; 
if (lean_obj_tag(v_eInst_949_) == 6)
{
lean_object* v_binderName_962_; lean_object* v_binderType_963_; lean_object* v_body_964_; uint8_t v_binderInfo_965_; lean_object* v___x_966_; size_t v___x_967_; size_t v___x_968_; uint8_t v___x_969_; 
v_binderName_962_ = lean_ctor_get(v_eInst_949_, 0);
v_binderType_963_ = lean_ctor_get(v_eInst_949_, 1);
v_body_964_ = lean_ctor_get(v_eInst_949_, 2);
v_binderInfo_965_ = lean_ctor_get_uint8(v_eInst_949_, sizeof(void*)*3 + 8);
v___x_966_ = l_Lean_Expr_bindingBody_x21(v_eInst_949_);
v___x_967_ = lean_ptr_addr(v_binderType_963_);
v___x_968_ = lean_ptr_addr(v_d_950_);
v___x_969_ = lean_usize_dec_eq(v___x_967_, v___x_968_);
if (v___x_969_ == 0)
{
lean_object* v___x_970_; 
lean_inc(v_binderName_962_);
lean_dec_ref_known(v_eInst_949_, 3);
v___x_970_ = l_Lean_Expr_lam___override(v_binderName_962_, v_d_950_, v___x_966_, v_binderInfo_965_);
v___y_957_ = v___x_970_;
goto v___jp_956_;
}
else
{
size_t v___x_971_; size_t v___x_972_; uint8_t v___x_973_; 
v___x_971_ = lean_ptr_addr(v_body_964_);
v___x_972_ = lean_ptr_addr(v___x_966_);
v___x_973_ = lean_usize_dec_eq(v___x_971_, v___x_972_);
if (v___x_973_ == 0)
{
lean_object* v___x_974_; 
lean_inc(v_binderName_962_);
lean_dec_ref_known(v_eInst_949_, 3);
v___x_974_ = l_Lean_Expr_lam___override(v_binderName_962_, v_d_950_, v___x_966_, v_binderInfo_965_);
v___y_957_ = v___x_974_;
goto v___jp_956_;
}
else
{
uint8_t v___x_975_; 
v___x_975_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_965_, v_binderInfo_965_);
if (v___x_975_ == 0)
{
lean_object* v___x_976_; 
lean_inc(v_binderName_962_);
lean_dec_ref_known(v_eInst_949_, 3);
v___x_976_ = l_Lean_Expr_lam___override(v_binderName_962_, v_d_950_, v___x_966_, v_binderInfo_965_);
v___y_957_ = v___x_976_;
goto v___jp_956_;
}
else
{
lean_dec_ref(v___x_966_);
lean_dec_ref(v_d_950_);
v___y_957_ = v_eInst_949_;
goto v___jp_956_;
}
}
}
}
else
{
lean_object* v___x_977_; lean_object* v___x_978_; 
lean_dec_ref(v_d_950_);
lean_dec_ref(v_eInst_949_);
v___x_977_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__2, &l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__2_once, _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__2);
v___x_978_ = l_panic___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren_spec__5(v___x_977_);
v___y_957_ = v___x_978_;
goto v___jp_956_;
}
v___jp_956_:
{
uint8_t v___x_958_; uint8_t v___x_959_; uint8_t v___x_960_; lean_object* v___x_961_; 
v___x_958_ = 0;
v___x_959_ = 1;
v___x_960_ = 1;
v___x_961_ = l_Lean_Meta_mkLambdaFVars(v_fvars_948_, v___y_957_, v___x_958_, v___x_959_, v___x_958_, v___x_959_, v___x_960_, v___y_951_, v___y_952_, v___y_953_, v___y_954_);
return v___x_961_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___boxed(lean_object* v_fvars_979_, lean_object* v_eInst_980_, lean_object* v_d_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_){
_start:
{
lean_object* v_res_987_; 
v_res_987_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0(v_fvars_979_, v_eInst_980_, v_d_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_);
lean_dec(v___y_985_);
lean_dec_ref(v___y_984_);
lean_dec(v___y_983_);
lean_dec_ref(v___y_982_);
lean_dec_ref(v_fvars_979_);
return v_res_987_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17___redArg(lean_object* v_name_988_, uint8_t v_bi_989_, lean_object* v_type_990_, lean_object* v_k_991_, uint8_t v_kind_992_, lean_object* v___y_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_){
_start:
{
lean_object* v___f_1002_; lean_object* v___x_1003_; 
lean_inc(v___y_996_);
lean_inc_ref(v___y_995_);
lean_inc(v___y_994_);
lean_inc(v___y_993_);
v___f_1002_ = lean_alloc_closure((void*)(l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg___lam__0___boxed), 11, 5);
lean_closure_set(v___f_1002_, 0, v_k_991_);
lean_closure_set(v___f_1002_, 1, v___y_993_);
lean_closure_set(v___f_1002_, 2, v___y_994_);
lean_closure_set(v___f_1002_, 3, v___y_995_);
lean_closure_set(v___f_1002_, 4, v___y_996_);
v___x_1003_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_988_, v_bi_989_, v_type_990_, v___f_1002_, v_kind_992_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_);
if (lean_obj_tag(v___x_1003_) == 0)
{
return v___x_1003_;
}
else
{
lean_object* v_a_1004_; lean_object* v___x_1006_; uint8_t v_isShared_1007_; uint8_t v_isSharedCheck_1011_; 
v_a_1004_ = lean_ctor_get(v___x_1003_, 0);
v_isSharedCheck_1011_ = !lean_is_exclusive(v___x_1003_);
if (v_isSharedCheck_1011_ == 0)
{
v___x_1006_ = v___x_1003_;
v_isShared_1007_ = v_isSharedCheck_1011_;
goto v_resetjp_1005_;
}
else
{
lean_inc(v_a_1004_);
lean_dec(v___x_1003_);
v___x_1006_ = lean_box(0);
v_isShared_1007_ = v_isSharedCheck_1011_;
goto v_resetjp_1005_;
}
v_resetjp_1005_:
{
lean_object* v___x_1009_; 
if (v_isShared_1007_ == 0)
{
v___x_1009_ = v___x_1006_;
goto v_reusejp_1008_;
}
else
{
lean_object* v_reuseFailAlloc_1010_; 
v_reuseFailAlloc_1010_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1010_, 0, v_a_1004_);
v___x_1009_ = v_reuseFailAlloc_1010_;
goto v_reusejp_1008_;
}
v_reusejp_1008_:
{
return v___x_1009_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17___redArg___boxed(lean_object* v_name_1012_, lean_object* v_bi_1013_, lean_object* v_type_1014_, lean_object* v_k_1015_, lean_object* v_kind_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_){
_start:
{
uint8_t v_bi_boxed_1026_; uint8_t v_kind_boxed_1027_; lean_object* v_res_1028_; 
v_bi_boxed_1026_ = lean_unbox(v_bi_1013_);
v_kind_boxed_1027_ = lean_unbox(v_kind_1016_);
v_res_1028_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17___redArg(v_name_1012_, v_bi_boxed_1026_, v_type_1014_, v_k_1015_, v_kind_boxed_1027_, v___y_1017_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_, v___y_1022_, v___y_1023_, v___y_1024_);
lean_dec(v___y_1024_);
lean_dec_ref(v___y_1023_);
lean_dec(v___y_1022_);
lean_dec_ref(v___y_1021_);
lean_dec(v___y_1020_);
lean_dec_ref(v___y_1019_);
lean_dec(v___y_1018_);
lean_dec(v___y_1017_);
return v_res_1028_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__2(lean_object* v_w_1029_, lean_object* v_fvars_1030_, lean_object* v_b_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_){
_start:
{
uint8_t v_usedLetOnly_1037_; uint8_t v___x_1038_; uint8_t v___x_1039_; uint8_t v___x_1040_; lean_object* v___x_1041_; 
v_usedLetOnly_1037_ = lean_ctor_get_uint8(v_w_1029_, sizeof(void*)*2);
v___x_1038_ = 0;
v___x_1039_ = 1;
v___x_1040_ = 1;
v___x_1041_ = l_Lean_Meta_mkLambdaFVars(v_fvars_1030_, v_b_1031_, v___x_1038_, v_usedLetOnly_1037_, v___x_1038_, v___x_1039_, v___x_1040_, v___y_1032_, v___y_1033_, v___y_1034_, v___y_1035_);
return v___x_1041_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__2___boxed(lean_object* v_w_1042_, lean_object* v_fvars_1043_, lean_object* v_b_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_){
_start:
{
lean_object* v_res_1050_; 
v_res_1050_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__2(v_w_1042_, v_fvars_1043_, v_b_1044_, v___y_1045_, v___y_1046_, v___y_1047_, v___y_1048_);
lean_dec(v___y_1048_);
lean_dec_ref(v___y_1047_);
lean_dec(v___y_1046_);
lean_dec_ref(v___y_1045_);
lean_dec_ref(v_fvars_1043_);
lean_dec_ref(v_w_1042_);
return v_res_1050_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__1(lean_object* v_struct_1051_, lean_object* v_typeName_1052_, lean_object* v_idx_1053_, lean_object* v_e_1054_, lean_object* v_b_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_){
_start:
{
size_t v___x_1061_; size_t v___x_1062_; uint8_t v___x_1063_; 
v___x_1061_ = lean_ptr_addr(v_struct_1051_);
v___x_1062_ = lean_ptr_addr(v_b_1055_);
v___x_1063_ = lean_usize_dec_eq(v___x_1061_, v___x_1062_);
if (v___x_1063_ == 0)
{
lean_object* v___x_1064_; lean_object* v___x_1065_; 
lean_dec_ref(v_e_1054_);
v___x_1064_ = l_Lean_Expr_proj___override(v_typeName_1052_, v_idx_1053_, v_b_1055_);
v___x_1065_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1065_, 0, v___x_1064_);
return v___x_1065_;
}
else
{
lean_object* v___x_1066_; 
lean_dec_ref(v_b_1055_);
lean_dec(v_idx_1053_);
lean_dec(v_typeName_1052_);
v___x_1066_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1066_, 0, v_e_1054_);
return v___x_1066_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__1___boxed(lean_object* v_struct_1067_, lean_object* v_typeName_1068_, lean_object* v_idx_1069_, lean_object* v_e_1070_, lean_object* v_b_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_){
_start:
{
lean_object* v_res_1077_; 
v_res_1077_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__1(v_struct_1067_, v_typeName_1068_, v_idx_1069_, v_e_1070_, v_b_1071_, v___y_1072_, v___y_1073_, v___y_1074_, v___y_1075_);
lean_dec(v___y_1075_);
lean_dec_ref(v___y_1074_);
lean_dec(v___y_1073_);
lean_dec_ref(v___y_1072_);
lean_dec_ref(v_struct_1067_);
return v_res_1077_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__2(lean_object* v_w_1078_, lean_object* v_fvars_1079_, lean_object* v_b_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_){
_start:
{
uint8_t v_usedLetOnly_1086_; uint8_t v___x_1087_; uint8_t v___x_1088_; uint8_t v___x_1089_; lean_object* v___x_1090_; 
v_usedLetOnly_1086_ = lean_ctor_get_uint8(v_w_1078_, sizeof(void*)*2);
v___x_1087_ = 0;
v___x_1088_ = 1;
v___x_1089_ = 1;
v___x_1090_ = l_Lean_Meta_mkForallFVars(v_fvars_1079_, v_b_1080_, v___x_1087_, v_usedLetOnly_1086_, v___x_1088_, v___x_1089_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_);
return v___x_1090_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__2___boxed(lean_object* v_w_1091_, lean_object* v_fvars_1092_, lean_object* v_b_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_){
_start:
{
lean_object* v_res_1099_; 
v_res_1099_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__2(v_w_1091_, v_fvars_1092_, v_b_1093_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_);
lean_dec(v___y_1097_);
lean_dec_ref(v___y_1096_);
lean_dec(v___y_1095_);
lean_dec_ref(v___y_1094_);
lean_dec_ref(v_fvars_1092_);
lean_dec_ref(v_w_1091_);
return v_res_1099_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__2(void){
_start:
{
lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; 
v___x_1102_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__1));
v___x_1103_ = lean_unsigned_to_nat(24u);
v___x_1104_ = lean_unsigned_to_nat(2043u);
v___x_1105_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__0));
v___x_1106_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__0));
v___x_1107_ = l_mkPanicMessageWithDecl(v___x_1106_, v___x_1105_, v___x_1104_, v___x_1103_, v___x_1102_);
return v___x_1107_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0(lean_object* v_fvars_1108_, lean_object* v_eInst_1109_, lean_object* v_d_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_){
_start:
{
lean_object* v___y_1117_; 
if (lean_obj_tag(v_eInst_1109_) == 7)
{
lean_object* v_binderName_1122_; lean_object* v_binderType_1123_; lean_object* v_body_1124_; uint8_t v_binderInfo_1125_; lean_object* v___x_1126_; size_t v___x_1127_; size_t v___x_1128_; uint8_t v___x_1129_; 
v_binderName_1122_ = lean_ctor_get(v_eInst_1109_, 0);
v_binderType_1123_ = lean_ctor_get(v_eInst_1109_, 1);
v_body_1124_ = lean_ctor_get(v_eInst_1109_, 2);
v_binderInfo_1125_ = lean_ctor_get_uint8(v_eInst_1109_, sizeof(void*)*3 + 8);
v___x_1126_ = l_Lean_Expr_bindingBody_x21(v_eInst_1109_);
v___x_1127_ = lean_ptr_addr(v_binderType_1123_);
v___x_1128_ = lean_ptr_addr(v_d_1110_);
v___x_1129_ = lean_usize_dec_eq(v___x_1127_, v___x_1128_);
if (v___x_1129_ == 0)
{
lean_object* v___x_1130_; 
lean_inc(v_binderName_1122_);
lean_dec_ref_known(v_eInst_1109_, 3);
v___x_1130_ = l_Lean_Expr_forallE___override(v_binderName_1122_, v_d_1110_, v___x_1126_, v_binderInfo_1125_);
v___y_1117_ = v___x_1130_;
goto v___jp_1116_;
}
else
{
size_t v___x_1131_; size_t v___x_1132_; uint8_t v___x_1133_; 
v___x_1131_ = lean_ptr_addr(v_body_1124_);
v___x_1132_ = lean_ptr_addr(v___x_1126_);
v___x_1133_ = lean_usize_dec_eq(v___x_1131_, v___x_1132_);
if (v___x_1133_ == 0)
{
lean_object* v___x_1134_; 
lean_inc(v_binderName_1122_);
lean_dec_ref_known(v_eInst_1109_, 3);
v___x_1134_ = l_Lean_Expr_forallE___override(v_binderName_1122_, v_d_1110_, v___x_1126_, v_binderInfo_1125_);
v___y_1117_ = v___x_1134_;
goto v___jp_1116_;
}
else
{
uint8_t v___x_1135_; 
v___x_1135_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1125_, v_binderInfo_1125_);
if (v___x_1135_ == 0)
{
lean_object* v___x_1136_; 
lean_inc(v_binderName_1122_);
lean_dec_ref_known(v_eInst_1109_, 3);
v___x_1136_ = l_Lean_Expr_forallE___override(v_binderName_1122_, v_d_1110_, v___x_1126_, v_binderInfo_1125_);
v___y_1117_ = v___x_1136_;
goto v___jp_1116_;
}
else
{
lean_dec_ref(v___x_1126_);
lean_dec_ref(v_d_1110_);
v___y_1117_ = v_eInst_1109_;
goto v___jp_1116_;
}
}
}
}
else
{
lean_object* v___x_1137_; lean_object* v___x_1138_; 
lean_dec_ref(v_d_1110_);
lean_dec_ref(v_eInst_1109_);
v___x_1137_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__2, &l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__2_once, _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__2);
v___x_1138_ = l_panic___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren_spec__5(v___x_1137_);
v___y_1117_ = v___x_1138_;
goto v___jp_1116_;
}
v___jp_1116_:
{
uint8_t v___x_1118_; uint8_t v___x_1119_; uint8_t v___x_1120_; lean_object* v___x_1121_; 
v___x_1118_ = 0;
v___x_1119_ = 1;
v___x_1120_ = 1;
v___x_1121_ = l_Lean_Meta_mkForallFVars(v_fvars_1108_, v___y_1117_, v___x_1118_, v___x_1119_, v___x_1119_, v___x_1120_, v___y_1111_, v___y_1112_, v___y_1113_, v___y_1114_);
return v___x_1121_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___boxed(lean_object* v_fvars_1139_, lean_object* v_eInst_1140_, lean_object* v_d_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_){
_start:
{
lean_object* v_res_1147_; 
v_res_1147_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0(v_fvars_1139_, v_eInst_1140_, v_d_1141_, v___y_1142_, v___y_1143_, v___y_1144_, v___y_1145_);
lean_dec(v___y_1145_);
lean_dec_ref(v___y_1144_);
lean_dec(v___y_1143_);
lean_dec_ref(v___y_1142_);
lean_dec_ref(v_fvars_1139_);
return v_res_1147_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__3(void){
_start:
{
lean_object* v___x_1153_; lean_object* v___x_1154_; 
v___x_1153_ = l_Lean_maxRecDepthErrorMessage;
v___x_1154_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1154_, 0, v___x_1153_);
return v___x_1154_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__4(void){
_start:
{
lean_object* v___x_1155_; lean_object* v___x_1156_; 
v___x_1155_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__3);
v___x_1156_ = l_Lean_MessageData_ofFormat(v___x_1155_);
return v___x_1156_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__5(void){
_start:
{
lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; 
v___x_1157_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__4);
v___x_1158_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__2));
v___x_1159_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1159_, 0, v___x_1158_);
lean_ctor_set(v___x_1159_, 1, v___x_1157_);
return v___x_1159_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg(lean_object* v_ref_1160_){
_start:
{
lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; 
v___x_1162_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__5);
v___x_1163_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1163_, 0, v_ref_1160_);
lean_ctor_set(v___x_1163_, 1, v___x_1162_);
v___x_1164_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1164_, 0, v___x_1163_);
return v___x_1164_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___boxed(lean_object* v_ref_1165_, lean_object* v___y_1166_){
_start:
{
lean_object* v_res_1167_; 
v_res_1167_ = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg(v_ref_1165_);
return v_res_1167_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__1___boxed(lean_object* v_fvars_1168_, lean_object* v_w_1169_, lean_object* v_guard_x3f_1170_, lean_object* v_body_1171_, lean_object* v___x_1172_, lean_object* v_x_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_){
_start:
{
lean_object* v_res_1183_; 
v_res_1183_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__1(v_fvars_1168_, v_w_1169_, v_guard_x3f_1170_, v_body_1171_, v___x_1172_, v_x_1173_, v___y_1174_, v___y_1175_, v___y_1176_, v___y_1177_, v___y_1178_, v___y_1179_, v___y_1180_, v___y_1181_);
lean_dec(v___y_1181_);
lean_dec_ref(v___y_1180_);
lean_dec(v___y_1179_);
lean_dec_ref(v___y_1178_);
lean_dec(v___y_1177_);
lean_dec_ref(v___y_1176_);
lean_dec(v___y_1175_);
lean_dec(v___y_1174_);
lean_dec(v___x_1172_);
return v_res_1183_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___boxed(lean_object* v_w_1187_, lean_object* v_guard_x3f_1188_, lean_object* v_fvars_1189_, lean_object* v_e_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_, lean_object* v_a_1194_, lean_object* v_a_1195_, lean_object* v_a_1196_, lean_object* v_a_1197_, lean_object* v_a_1198_, lean_object* v_a_1199_){
_start:
{
lean_object* v_res_1200_; 
v_res_1200_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda(v_w_1187_, v_guard_x3f_1188_, v_fvars_1189_, v_e_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_, v_a_1196_, v_a_1197_, v_a_1198_);
lean_dec(v_a_1198_);
lean_dec_ref(v_a_1197_);
lean_dec(v_a_1196_);
lean_dec_ref(v_a_1195_);
lean_dec(v_a_1194_);
lean_dec_ref(v_a_1193_);
lean_dec(v_a_1192_);
lean_dec(v_a_1191_);
return v_res_1200_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__1(lean_object* v_fvars_1201_, lean_object* v_w_1202_, lean_object* v_guard_x3f_1203_, lean_object* v_body_1204_, lean_object* v___x_1205_, lean_object* v_x_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_){
_start:
{
lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; 
v___x_1216_ = lean_array_push(v_fvars_1201_, v_x_1206_);
v___x_1217_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___boxed), 13, 4);
lean_closure_set(v___x_1217_, 0, v_w_1202_);
lean_closure_set(v___x_1217_, 1, v_guard_x3f_1203_);
lean_closure_set(v___x_1217_, 2, v___x_1216_);
lean_closure_set(v___x_1217_, 3, v_body_1204_);
v___x_1218_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg(v___x_1205_, v___x_1217_, v___y_1207_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_);
return v___x_1218_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__1___boxed(lean_object* v_fvars_1219_, lean_object* v_w_1220_, lean_object* v_guard_x3f_1221_, lean_object* v_body_1222_, lean_object* v___x_1223_, lean_object* v_x_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_){
_start:
{
lean_object* v_res_1234_; 
v_res_1234_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__1(v_fvars_1219_, v_w_1220_, v_guard_x3f_1221_, v_body_1222_, v___x_1223_, v_x_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_);
lean_dec(v___y_1232_);
lean_dec_ref(v___y_1231_);
lean_dec(v___y_1230_);
lean_dec_ref(v___y_1229_);
lean_dec(v___y_1228_);
lean_dec_ref(v___y_1227_);
lean_dec(v___y_1226_);
lean_dec(v___y_1225_);
lean_dec(v___x_1223_);
return v_res_1234_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(lean_object* v_w_1235_, lean_object* v_guard_x3f_1236_, lean_object* v_e_1237_, lean_object* v_a_1238_, lean_object* v_a_1239_, lean_object* v_a_1240_, lean_object* v_a_1241_, lean_object* v_a_1242_, lean_object* v_a_1243_, lean_object* v_a_1244_, lean_object* v_a_1245_){
_start:
{
lean_object* v_post_1247_; lean_object* v___x_1248_; 
v_post_1247_ = lean_ctor_get(v_w_1235_, 1);
lean_inc_ref(v_post_1247_);
lean_inc(v_a_1245_);
lean_inc_ref(v_a_1244_);
lean_inc(v_a_1243_);
lean_inc_ref(v_a_1242_);
lean_inc(v_a_1241_);
lean_inc_ref(v_a_1240_);
lean_inc(v_a_1239_);
lean_inc_ref(v_e_1237_);
lean_inc(v_guard_x3f_1236_);
v___x_1248_ = lean_apply_10(v_post_1247_, v_guard_x3f_1236_, v_e_1237_, v_a_1239_, v_a_1240_, v_a_1241_, v_a_1242_, v_a_1243_, v_a_1244_, v_a_1245_, lean_box(0));
if (lean_obj_tag(v___x_1248_) == 0)
{
lean_object* v_a_1249_; lean_object* v___x_1251_; uint8_t v_isShared_1252_; uint8_t v_isSharedCheck_1267_; 
v_a_1249_ = lean_ctor_get(v___x_1248_, 0);
v_isSharedCheck_1267_ = !lean_is_exclusive(v___x_1248_);
if (v_isSharedCheck_1267_ == 0)
{
v___x_1251_ = v___x_1248_;
v_isShared_1252_ = v_isSharedCheck_1267_;
goto v_resetjp_1250_;
}
else
{
lean_inc(v_a_1249_);
lean_dec(v___x_1248_);
v___x_1251_ = lean_box(0);
v_isShared_1252_ = v_isSharedCheck_1267_;
goto v_resetjp_1250_;
}
v_resetjp_1250_:
{
switch(lean_obj_tag(v_a_1249_))
{
case 0:
{
lean_object* v_e_1253_; lean_object* v___x_1255_; 
lean_dec_ref(v_e_1237_);
lean_dec(v_guard_x3f_1236_);
lean_dec_ref(v_w_1235_);
v_e_1253_ = lean_ctor_get(v_a_1249_, 0);
lean_inc_ref(v_e_1253_);
lean_dec_ref_known(v_a_1249_, 1);
if (v_isShared_1252_ == 0)
{
lean_ctor_set(v___x_1251_, 0, v_e_1253_);
v___x_1255_ = v___x_1251_;
goto v_reusejp_1254_;
}
else
{
lean_object* v_reuseFailAlloc_1256_; 
v_reuseFailAlloc_1256_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1256_, 0, v_e_1253_);
v___x_1255_ = v_reuseFailAlloc_1256_;
goto v_reusejp_1254_;
}
v_reusejp_1254_:
{
return v___x_1255_;
}
}
case 1:
{
lean_object* v_e_1257_; lean_object* v___x_1258_; 
lean_del_object(v___x_1251_);
lean_dec_ref(v_e_1237_);
v_e_1257_ = lean_ctor_get(v_a_1249_, 0);
lean_inc_ref(v_e_1257_);
lean_dec_ref_known(v_a_1249_, 1);
v___x_1258_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1235_, v_guard_x3f_1236_, v_e_1257_, v_a_1238_, v_a_1239_, v_a_1240_, v_a_1241_, v_a_1242_, v_a_1243_, v_a_1244_, v_a_1245_);
return v___x_1258_;
}
default: 
{
lean_object* v_e_x3f_1259_; 
lean_dec(v_guard_x3f_1236_);
lean_dec_ref(v_w_1235_);
v_e_x3f_1259_ = lean_ctor_get(v_a_1249_, 0);
lean_inc(v_e_x3f_1259_);
lean_dec_ref_known(v_a_1249_, 1);
if (lean_obj_tag(v_e_x3f_1259_) == 0)
{
lean_object* v___x_1261_; 
if (v_isShared_1252_ == 0)
{
lean_ctor_set(v___x_1251_, 0, v_e_1237_);
v___x_1261_ = v___x_1251_;
goto v_reusejp_1260_;
}
else
{
lean_object* v_reuseFailAlloc_1262_; 
v_reuseFailAlloc_1262_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1262_, 0, v_e_1237_);
v___x_1261_ = v_reuseFailAlloc_1262_;
goto v_reusejp_1260_;
}
v_reusejp_1260_:
{
return v___x_1261_;
}
}
else
{
lean_object* v_val_1263_; lean_object* v___x_1265_; 
lean_dec_ref(v_e_1237_);
v_val_1263_ = lean_ctor_get(v_e_x3f_1259_, 0);
lean_inc(v_val_1263_);
lean_dec_ref_known(v_e_x3f_1259_, 1);
if (v_isShared_1252_ == 0)
{
lean_ctor_set(v___x_1251_, 0, v_val_1263_);
v___x_1265_ = v___x_1251_;
goto v_reusejp_1264_;
}
else
{
lean_object* v_reuseFailAlloc_1266_; 
v_reuseFailAlloc_1266_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1266_, 0, v_val_1263_);
v___x_1265_ = v_reuseFailAlloc_1266_;
goto v_reusejp_1264_;
}
v_reusejp_1264_:
{
return v___x_1265_;
}
}
}
}
}
}
else
{
lean_object* v_a_1268_; lean_object* v___x_1270_; uint8_t v_isShared_1271_; uint8_t v_isSharedCheck_1275_; 
lean_dec_ref(v_e_1237_);
lean_dec(v_guard_x3f_1236_);
lean_dec_ref(v_w_1235_);
v_a_1268_ = lean_ctor_get(v___x_1248_, 0);
v_isSharedCheck_1275_ = !lean_is_exclusive(v___x_1248_);
if (v_isSharedCheck_1275_ == 0)
{
v___x_1270_ = v___x_1248_;
v_isShared_1271_ = v_isSharedCheck_1275_;
goto v_resetjp_1269_;
}
else
{
lean_inc(v_a_1268_);
lean_dec(v___x_1248_);
v___x_1270_ = lean_box(0);
v_isShared_1271_ = v_isSharedCheck_1275_;
goto v_resetjp_1269_;
}
v_resetjp_1269_:
{
lean_object* v___x_1273_; 
if (v_isShared_1271_ == 0)
{
v___x_1273_ = v___x_1270_;
goto v_reusejp_1272_;
}
else
{
lean_object* v_reuseFailAlloc_1274_; 
v_reuseFailAlloc_1274_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1274_, 0, v_a_1268_);
v___x_1273_ = v_reuseFailAlloc_1274_;
goto v_reusejp_1272_;
}
v_reusejp_1272_:
{
return v___x_1273_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda(lean_object* v_w_1276_, lean_object* v_guard_x3f_1277_, lean_object* v_fvars_1278_, lean_object* v_e_1279_, lean_object* v_a_1280_, lean_object* v_a_1281_, lean_object* v_a_1282_, lean_object* v_a_1283_, lean_object* v_a_1284_, lean_object* v_a_1285_, lean_object* v_a_1286_, lean_object* v_a_1287_){
_start:
{
if (lean_obj_tag(v_e_1279_) == 6)
{
lean_object* v_binderName_1289_; lean_object* v_binderType_1290_; lean_object* v_body_1291_; uint8_t v_binderInfo_1292_; lean_object* v_localInstances_1293_; lean_object* v_eInst_1294_; lean_object* v___f_1295_; lean_object* v_dGuard_x3f_1296_; lean_object* v___x_1297_; lean_object* v___f_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; 
v_binderName_1289_ = lean_ctor_get(v_e_1279_, 0);
lean_inc(v_binderName_1289_);
v_binderType_1290_ = lean_ctor_get(v_e_1279_, 1);
lean_inc_ref(v_binderType_1290_);
v_body_1291_ = lean_ctor_get(v_e_1279_, 2);
lean_inc_ref(v_body_1291_);
v_binderInfo_1292_ = lean_ctor_get_uint8(v_e_1279_, sizeof(void*)*3 + 8);
v_localInstances_1293_ = lean_ctor_get(v_a_1284_, 3);
v_eInst_1294_ = lean_expr_instantiate_rev(v_e_1279_, v_fvars_1278_);
lean_dec_ref_known(v_e_1279_, 3);
lean_inc_ref_n(v_fvars_1278_, 2);
v___f_1295_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1295_, 0, v_fvars_1278_);
lean_closure_set(v___f_1295_, 1, v_eInst_1294_);
lean_inc(v_guard_x3f_1277_);
v_dGuard_x3f_1296_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_1277_, v___f_1295_);
v___x_1297_ = lean_array_get_size(v_localInstances_1293_);
lean_inc_ref(v_w_1276_);
v___f_1298_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__1___boxed), 15, 5);
lean_closure_set(v___f_1298_, 0, v_fvars_1278_);
lean_closure_set(v___f_1298_, 1, v_w_1276_);
lean_closure_set(v___f_1298_, 2, v_guard_x3f_1277_);
lean_closure_set(v___f_1298_, 3, v_body_1291_);
lean_closure_set(v___f_1298_, 4, v___x_1297_);
v___x_1299_ = lean_expr_instantiate_rev(v_binderType_1290_, v_fvars_1278_);
lean_dec_ref(v_fvars_1278_);
lean_dec_ref(v_binderType_1290_);
v___x_1300_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1276_, v_dGuard_x3f_1296_, v___x_1299_, v_a_1280_, v_a_1281_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_, v_a_1287_);
if (lean_obj_tag(v___x_1300_) == 0)
{
lean_object* v_a_1301_; uint8_t v___x_1302_; lean_object* v___x_1303_; 
v_a_1301_ = lean_ctor_get(v___x_1300_, 0);
lean_inc(v_a_1301_);
lean_dec_ref_known(v___x_1300_, 1);
v___x_1302_ = 0;
v___x_1303_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17___redArg(v_binderName_1289_, v_binderInfo_1292_, v_a_1301_, v___f_1298_, v___x_1302_, v_a_1280_, v_a_1281_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_, v_a_1287_);
return v___x_1303_;
}
else
{
lean_dec_ref(v___f_1298_);
lean_dec(v_binderName_1289_);
return v___x_1300_;
}
}
else
{
lean_object* v_rebuild_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; 
lean_inc_ref(v_fvars_1278_);
lean_inc_ref_n(v_w_1276_, 2);
v_rebuild_1304_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__2___boxed), 8, 2);
lean_closure_set(v_rebuild_1304_, 0, v_w_1276_);
lean_closure_set(v_rebuild_1304_, 1, v_fvars_1278_);
lean_inc(v_guard_x3f_1277_);
v___x_1305_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_1277_, v_rebuild_1304_);
v___x_1306_ = lean_expr_instantiate_rev(v_e_1279_, v_fvars_1278_);
lean_dec_ref(v_e_1279_);
v___x_1307_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1276_, v___x_1305_, v___x_1306_, v_a_1280_, v_a_1281_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_, v_a_1287_);
if (lean_obj_tag(v___x_1307_) == 0)
{
lean_object* v_a_1308_; lean_object* v___x_1309_; 
v_a_1308_ = lean_ctor_get(v___x_1307_, 0);
lean_inc(v_a_1308_);
lean_dec_ref_known(v___x_1307_, 1);
v___x_1309_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__2(v_w_1276_, v_fvars_1278_, v_a_1308_, v_a_1284_, v_a_1285_, v_a_1286_, v_a_1287_);
lean_dec_ref(v_fvars_1278_);
if (lean_obj_tag(v___x_1309_) == 0)
{
lean_object* v_a_1310_; lean_object* v___x_1311_; 
v_a_1310_ = lean_ctor_get(v___x_1309_, 0);
lean_inc(v_a_1310_);
lean_dec_ref_known(v___x_1309_, 1);
v___x_1311_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1276_, v_guard_x3f_1277_, v_a_1310_, v_a_1280_, v_a_1281_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_, v_a_1287_);
return v___x_1311_;
}
else
{
lean_dec(v_guard_x3f_1277_);
lean_dec_ref(v_w_1276_);
return v___x_1309_;
}
}
else
{
lean_dec_ref(v_fvars_1278_);
lean_dec(v_guard_x3f_1277_);
lean_dec_ref(v_w_1276_);
return v___x_1307_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___boxed(lean_object* v_w_1312_, lean_object* v_guard_x3f_1313_, lean_object* v_fvars_1314_, lean_object* v_e_1315_, lean_object* v_a_1316_, lean_object* v_a_1317_, lean_object* v_a_1318_, lean_object* v_a_1319_, lean_object* v_a_1320_, lean_object* v_a_1321_, lean_object* v_a_1322_, lean_object* v_a_1323_, lean_object* v_a_1324_){
_start:
{
lean_object* v_res_1325_; 
v_res_1325_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet(v_w_1312_, v_guard_x3f_1313_, v_fvars_1314_, v_e_1315_, v_a_1316_, v_a_1317_, v_a_1318_, v_a_1319_, v_a_1320_, v_a_1321_, v_a_1322_, v_a_1323_);
lean_dec(v_a_1323_);
lean_dec_ref(v_a_1322_);
lean_dec(v_a_1321_);
lean_dec_ref(v_a_1320_);
lean_dec(v_a_1319_);
lean_dec_ref(v_a_1318_);
lean_dec(v_a_1317_);
lean_dec(v_a_1316_);
return v_res_1325_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__3(lean_object* v_fvars_1326_, lean_object* v_w_1327_, lean_object* v_guard_x3f_1328_, lean_object* v_body_1329_, lean_object* v___x_1330_, lean_object* v_x_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_){
_start:
{
lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; 
v___x_1341_ = lean_array_push(v_fvars_1326_, v_x_1331_);
v___x_1342_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___boxed), 13, 4);
lean_closure_set(v___x_1342_, 0, v_w_1327_);
lean_closure_set(v___x_1342_, 1, v_guard_x3f_1328_);
lean_closure_set(v___x_1342_, 2, v___x_1341_);
lean_closure_set(v___x_1342_, 3, v_body_1329_);
v___x_1343_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg(v___x_1330_, v___x_1342_, v___y_1332_, v___y_1333_, v___y_1334_, v___y_1335_, v___y_1336_, v___y_1337_, v___y_1338_, v___y_1339_);
return v___x_1343_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__3___boxed(lean_object* v_fvars_1344_, lean_object* v_w_1345_, lean_object* v_guard_x3f_1346_, lean_object* v_body_1347_, lean_object* v___x_1348_, lean_object* v_x_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_){
_start:
{
lean_object* v_res_1359_; 
v_res_1359_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__3(v_fvars_1344_, v_w_1345_, v_guard_x3f_1346_, v_body_1347_, v___x_1348_, v_x_1349_, v___y_1350_, v___y_1351_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_);
lean_dec(v___y_1357_);
lean_dec_ref(v___y_1356_);
lean_dec(v___y_1355_);
lean_dec_ref(v___y_1354_);
lean_dec(v___y_1353_);
lean_dec_ref(v___y_1352_);
lean_dec(v___y_1351_);
lean_dec(v___y_1350_);
lean_dec(v___x_1348_);
return v_res_1359_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet(lean_object* v_w_1360_, lean_object* v_guard_x3f_1361_, lean_object* v_fvars_1362_, lean_object* v_e_1363_, lean_object* v_a_1364_, lean_object* v_a_1365_, lean_object* v_a_1366_, lean_object* v_a_1367_, lean_object* v_a_1368_, lean_object* v_a_1369_, lean_object* v_a_1370_, lean_object* v_a_1371_){
_start:
{
if (lean_obj_tag(v_e_1363_) == 8)
{
lean_object* v_declName_1373_; lean_object* v_type_1374_; lean_object* v_value_1375_; lean_object* v_body_1376_; uint8_t v_nondep_1377_; lean_object* v_eInst_1378_; lean_object* v_rebuild_1379_; lean_object* v_t_1380_; lean_object* v_v_1381_; lean_object* v___f_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; 
v_declName_1373_ = lean_ctor_get(v_e_1363_, 0);
lean_inc(v_declName_1373_);
v_type_1374_ = lean_ctor_get(v_e_1363_, 1);
lean_inc_ref(v_type_1374_);
v_value_1375_ = lean_ctor_get(v_e_1363_, 2);
lean_inc_ref(v_value_1375_);
v_body_1376_ = lean_ctor_get(v_e_1363_, 3);
lean_inc_ref(v_body_1376_);
v_nondep_1377_ = lean_ctor_get_uint8(v_e_1363_, sizeof(void*)*4 + 8);
v_eInst_1378_ = lean_expr_instantiate_rev(v_e_1363_, v_fvars_1362_);
lean_dec_ref_known(v_e_1363_, 4);
lean_inc_ref(v_fvars_1362_);
lean_inc_ref_n(v_w_1360_, 2);
v_rebuild_1379_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___boxed), 10, 3);
lean_closure_set(v_rebuild_1379_, 0, v_w_1360_);
lean_closure_set(v_rebuild_1379_, 1, v_fvars_1362_);
lean_closure_set(v_rebuild_1379_, 2, v_eInst_1378_);
v_t_1380_ = lean_expr_instantiate_rev(v_type_1374_, v_fvars_1362_);
lean_dec_ref(v_type_1374_);
v_v_1381_ = lean_expr_instantiate_rev(v_value_1375_, v_fvars_1362_);
lean_dec_ref(v_value_1375_);
lean_inc_ref(v_v_1381_);
lean_inc_ref(v_rebuild_1379_);
v___f_1382_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__1___boxed), 8, 2);
lean_closure_set(v___f_1382_, 0, v_rebuild_1379_);
lean_closure_set(v___f_1382_, 1, v_v_1381_);
lean_inc(v_guard_x3f_1361_);
v___x_1383_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_1361_, v___f_1382_);
v___x_1384_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1360_, v___x_1383_, v_t_1380_, v_a_1364_, v_a_1365_, v_a_1366_, v_a_1367_, v_a_1368_, v_a_1369_, v_a_1370_, v_a_1371_);
if (lean_obj_tag(v___x_1384_) == 0)
{
lean_object* v_a_1385_; lean_object* v___f_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; 
v_a_1385_ = lean_ctor_get(v___x_1384_, 0);
lean_inc_n(v_a_1385_, 2);
lean_dec_ref_known(v___x_1384_, 1);
v___f_1386_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__2___boxed), 8, 2);
lean_closure_set(v___f_1386_, 0, v_rebuild_1379_);
lean_closure_set(v___f_1386_, 1, v_a_1385_);
lean_inc(v_guard_x3f_1361_);
v___x_1387_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_1361_, v___f_1386_);
lean_inc_ref(v_w_1360_);
v___x_1388_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1360_, v___x_1387_, v_v_1381_, v_a_1364_, v_a_1365_, v_a_1366_, v_a_1367_, v_a_1368_, v_a_1369_, v_a_1370_, v_a_1371_);
if (lean_obj_tag(v___x_1388_) == 0)
{
lean_object* v_a_1389_; lean_object* v_localInstances_1390_; lean_object* v___x_1391_; lean_object* v___f_1392_; uint8_t v___x_1393_; lean_object* v___x_1394_; 
v_a_1389_ = lean_ctor_get(v___x_1388_, 0);
lean_inc(v_a_1389_);
lean_dec_ref_known(v___x_1388_, 1);
v_localInstances_1390_ = lean_ctor_get(v_a_1368_, 3);
v___x_1391_ = lean_array_get_size(v_localInstances_1390_);
v___f_1392_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__3___boxed), 15, 5);
lean_closure_set(v___f_1392_, 0, v_fvars_1362_);
lean_closure_set(v___f_1392_, 1, v_w_1360_);
lean_closure_set(v___f_1392_, 2, v_guard_x3f_1361_);
lean_closure_set(v___f_1392_, 3, v_body_1376_);
lean_closure_set(v___f_1392_, 4, v___x_1391_);
v___x_1393_ = 0;
v___x_1394_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg(v_declName_1373_, v_a_1385_, v_a_1389_, v___f_1392_, v_nondep_1377_, v___x_1393_, v_a_1364_, v_a_1365_, v_a_1366_, v_a_1367_, v_a_1368_, v_a_1369_, v_a_1370_, v_a_1371_);
return v___x_1394_;
}
else
{
lean_dec(v_a_1385_);
lean_dec_ref(v_body_1376_);
lean_dec(v_declName_1373_);
lean_dec_ref(v_fvars_1362_);
lean_dec(v_guard_x3f_1361_);
lean_dec_ref(v_w_1360_);
return v___x_1388_;
}
}
else
{
lean_dec_ref(v_v_1381_);
lean_dec_ref(v_rebuild_1379_);
lean_dec_ref(v_body_1376_);
lean_dec(v_declName_1373_);
lean_dec_ref(v_fvars_1362_);
lean_dec(v_guard_x3f_1361_);
lean_dec_ref(v_w_1360_);
return v___x_1384_;
}
}
else
{
lean_object* v_rebuild_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; 
lean_inc_ref(v_fvars_1362_);
lean_inc_ref_n(v_w_1360_, 2);
v_rebuild_1395_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__4___boxed), 8, 2);
lean_closure_set(v_rebuild_1395_, 0, v_w_1360_);
lean_closure_set(v_rebuild_1395_, 1, v_fvars_1362_);
lean_inc(v_guard_x3f_1361_);
v___x_1396_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_1361_, v_rebuild_1395_);
v___x_1397_ = lean_expr_instantiate_rev(v_e_1363_, v_fvars_1362_);
lean_dec_ref(v_e_1363_);
v___x_1398_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1360_, v___x_1396_, v___x_1397_, v_a_1364_, v_a_1365_, v_a_1366_, v_a_1367_, v_a_1368_, v_a_1369_, v_a_1370_, v_a_1371_);
if (lean_obj_tag(v___x_1398_) == 0)
{
lean_object* v_a_1399_; lean_object* v___x_1400_; 
v_a_1399_ = lean_ctor_get(v___x_1398_, 0);
lean_inc(v_a_1399_);
lean_dec_ref_known(v___x_1398_, 1);
v___x_1400_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__4(v_w_1360_, v_fvars_1362_, v_a_1399_, v_a_1368_, v_a_1369_, v_a_1370_, v_a_1371_);
lean_dec_ref(v_fvars_1362_);
if (lean_obj_tag(v___x_1400_) == 0)
{
lean_object* v_a_1401_; lean_object* v___x_1402_; 
v_a_1401_ = lean_ctor_get(v___x_1400_, 0);
lean_inc(v_a_1401_);
lean_dec_ref_known(v___x_1400_, 1);
v___x_1402_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1360_, v_guard_x3f_1361_, v_a_1401_, v_a_1364_, v_a_1365_, v_a_1366_, v_a_1367_, v_a_1368_, v_a_1369_, v_a_1370_, v_a_1371_);
return v___x_1402_;
}
else
{
lean_dec(v_guard_x3f_1361_);
lean_dec_ref(v_w_1360_);
return v___x_1400_;
}
}
else
{
lean_dec_ref(v_fvars_1362_);
lean_dec(v_guard_x3f_1361_);
lean_dec_ref(v_w_1360_);
return v___x_1398_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12___redArg(lean_object* v_guard_x3f_1403_, lean_object* v_a_1404_, lean_object* v_w_1405_, lean_object* v___x_1406_, lean_object* v_upperBound_1407_, lean_object* v_a_1408_, lean_object* v_b_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_){
_start:
{
lean_object* v_a_1420_; uint8_t v_again_1424_; 
v_again_1424_ = lean_nat_dec_lt(v_a_1408_, v_upperBound_1407_);
if (v_again_1424_ == 0)
{
lean_object* v___x_1425_; 
lean_dec(v_a_1408_);
lean_dec_ref(v_w_1405_);
lean_dec_ref(v_a_1404_);
lean_dec(v_guard_x3f_1403_);
v___x_1425_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1425_, 0, v_b_1409_);
return v___x_1425_;
}
else
{
uint8_t v_skipInstances_1426_; lean_object* v___x_1427_; uint8_t v___y_1429_; uint8_t v___y_1454_; uint8_t v___y_1458_; 
v_skipInstances_1426_ = lean_ctor_get_uint8(v_w_1405_, sizeof(void*)*2 + 1);
v___x_1427_ = l_Lean_instInhabitedExpr;
if (v_skipInstances_1426_ == 0)
{
v___y_1458_ = v_skipInstances_1426_;
goto v___jp_1457_;
}
else
{
lean_object* v___x_1463_; uint8_t v___x_1464_; 
v___x_1463_ = lean_array_get_size(v___x_1406_);
v___x_1464_ = lean_nat_dec_lt(v_a_1408_, v___x_1463_);
if (v___x_1464_ == 0)
{
v___y_1458_ = v___x_1464_;
goto v___jp_1457_;
}
else
{
lean_object* v___x_1465_; uint8_t v_isInstance_1466_; 
v___x_1465_ = lean_array_fget_borrowed(v___x_1406_, v_a_1408_);
v_isInstance_1466_ = lean_ctor_get_uint8(v___x_1465_, sizeof(void*)*1 + 4);
if (v_isInstance_1466_ == 0)
{
v___y_1458_ = v_isInstance_1466_;
goto v___jp_1457_;
}
else
{
v_a_1420_ = v_b_1409_;
goto v___jp_1419_;
}
}
}
v___jp_1428_:
{
lean_object* v___x_1430_; lean_object* v___x_1431_; 
lean_inc(v_a_1408_);
v___x_1430_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1430_, 0, v_a_1408_);
lean_inc_ref(v_b_1409_);
lean_inc_ref(v_a_1404_);
lean_inc(v_guard_x3f_1403_);
v___x_1431_ = l_Lean_Meta_Simp_Guarded_appGuard___redArg(v_guard_x3f_1403_, v_a_1404_, v_b_1409_, v___x_1430_, v___y_1429_, v___y_1414_);
if (lean_obj_tag(v___x_1431_) == 0)
{
lean_object* v_a_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; 
v_a_1432_ = lean_ctor_get(v___x_1431_, 0);
lean_inc(v_a_1432_);
lean_dec_ref_known(v___x_1431_, 1);
v___x_1433_ = lean_array_get_borrowed(v___x_1427_, v_b_1409_, v_a_1408_);
lean_inc(v___x_1433_);
lean_inc_ref(v_w_1405_);
v___x_1434_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1405_, v_a_1432_, v___x_1433_, v___y_1410_, v___y_1411_, v___y_1412_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_, v___y_1417_);
if (lean_obj_tag(v___x_1434_) == 0)
{
lean_object* v_a_1435_; lean_object* v___x_1436_; 
v_a_1435_ = lean_ctor_get(v___x_1434_, 0);
lean_inc(v_a_1435_);
lean_dec_ref_known(v___x_1434_, 1);
v___x_1436_ = lean_array_set(v_b_1409_, v_a_1408_, v_a_1435_);
v_a_1420_ = v___x_1436_;
goto v___jp_1419_;
}
else
{
lean_object* v_a_1437_; lean_object* v___x_1439_; uint8_t v_isShared_1440_; uint8_t v_isSharedCheck_1444_; 
lean_dec_ref(v_b_1409_);
lean_dec(v_a_1408_);
lean_dec_ref(v_w_1405_);
lean_dec_ref(v_a_1404_);
lean_dec(v_guard_x3f_1403_);
v_a_1437_ = lean_ctor_get(v___x_1434_, 0);
v_isSharedCheck_1444_ = !lean_is_exclusive(v___x_1434_);
if (v_isSharedCheck_1444_ == 0)
{
v___x_1439_ = v___x_1434_;
v_isShared_1440_ = v_isSharedCheck_1444_;
goto v_resetjp_1438_;
}
else
{
lean_inc(v_a_1437_);
lean_dec(v___x_1434_);
v___x_1439_ = lean_box(0);
v_isShared_1440_ = v_isSharedCheck_1444_;
goto v_resetjp_1438_;
}
v_resetjp_1438_:
{
lean_object* v___x_1442_; 
if (v_isShared_1440_ == 0)
{
v___x_1442_ = v___x_1439_;
goto v_reusejp_1441_;
}
else
{
lean_object* v_reuseFailAlloc_1443_; 
v_reuseFailAlloc_1443_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1443_, 0, v_a_1437_);
v___x_1442_ = v_reuseFailAlloc_1443_;
goto v_reusejp_1441_;
}
v_reusejp_1441_:
{
return v___x_1442_;
}
}
}
}
else
{
lean_object* v_a_1445_; lean_object* v___x_1447_; uint8_t v_isShared_1448_; uint8_t v_isSharedCheck_1452_; 
lean_dec_ref(v_b_1409_);
lean_dec(v_a_1408_);
lean_dec_ref(v_w_1405_);
lean_dec_ref(v_a_1404_);
lean_dec(v_guard_x3f_1403_);
v_a_1445_ = lean_ctor_get(v___x_1431_, 0);
v_isSharedCheck_1452_ = !lean_is_exclusive(v___x_1431_);
if (v_isSharedCheck_1452_ == 0)
{
v___x_1447_ = v___x_1431_;
v_isShared_1448_ = v_isSharedCheck_1452_;
goto v_resetjp_1446_;
}
else
{
lean_inc(v_a_1445_);
lean_dec(v___x_1431_);
v___x_1447_ = lean_box(0);
v_isShared_1448_ = v_isSharedCheck_1452_;
goto v_resetjp_1446_;
}
v_resetjp_1446_:
{
lean_object* v___x_1450_; 
if (v_isShared_1448_ == 0)
{
v___x_1450_ = v___x_1447_;
goto v_reusejp_1449_;
}
else
{
lean_object* v_reuseFailAlloc_1451_; 
v_reuseFailAlloc_1451_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1451_, 0, v_a_1445_);
v___x_1450_ = v_reuseFailAlloc_1451_;
goto v_reusejp_1449_;
}
v_reusejp_1449_:
{
return v___x_1450_;
}
}
}
}
v___jp_1453_:
{
if (v___y_1454_ == 0)
{
lean_object* v___x_1455_; uint8_t v___x_1456_; 
v___x_1455_ = lean_array_get_size(v_b_1409_);
v___x_1456_ = l_Lean_Meta_Simp_Guarded_couldHaveInstanceDeps(v___x_1406_, v___x_1455_, v_a_1408_);
v___y_1429_ = v___x_1456_;
goto v___jp_1428_;
}
else
{
v___y_1429_ = v_again_1424_;
goto v___jp_1428_;
}
}
v___jp_1457_:
{
lean_object* v___x_1459_; uint8_t v___x_1460_; 
v___x_1459_ = lean_array_get_size(v___x_1406_);
v___x_1460_ = lean_nat_dec_lt(v_a_1408_, v___x_1459_);
if (v___x_1460_ == 0)
{
v___y_1454_ = v___y_1458_;
goto v___jp_1453_;
}
else
{
lean_object* v___x_1461_; uint8_t v___x_1462_; 
v___x_1461_ = lean_array_fget_borrowed(v___x_1406_, v_a_1408_);
v___x_1462_ = l_Lean_Meta_Simp_Guarded_couldBeInstanceParam(v___x_1461_);
v___y_1454_ = v___x_1462_;
goto v___jp_1453_;
}
}
}
v___jp_1419_:
{
lean_object* v___x_1421_; lean_object* v___x_1422_; 
v___x_1421_ = lean_unsigned_to_nat(1u);
v___x_1422_ = lean_nat_add(v_a_1408_, v___x_1421_);
lean_dec(v_a_1408_);
v_a_1408_ = v___x_1422_;
v_b_1409_ = v_a_1420_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___redArg(lean_object* v_guard_x3f_1467_, lean_object* v_w_1468_, lean_object* v_a_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_){
_start:
{
lean_object* v_snd_1479_; lean_object* v_snd_1480_; uint8_t v___x_1481_; 
v_snd_1479_ = lean_ctor_get(v_a_1469_, 1);
lean_inc(v_snd_1479_);
v_snd_1480_ = lean_ctor_get(v_snd_1479_, 1);
lean_inc(v_snd_1480_);
v___x_1481_ = lean_unbox(v_snd_1480_);
if (v___x_1481_ == 0)
{
lean_object* v_fst_1482_; lean_object* v___x_1484_; uint8_t v_isShared_1485_; uint8_t v_isSharedCheck_1499_; 
lean_dec_ref(v_w_1468_);
lean_dec(v_guard_x3f_1467_);
v_fst_1482_ = lean_ctor_get(v_a_1469_, 0);
v_isSharedCheck_1499_ = !lean_is_exclusive(v_a_1469_);
if (v_isSharedCheck_1499_ == 0)
{
lean_object* v_unused_1500_; 
v_unused_1500_ = lean_ctor_get(v_a_1469_, 1);
lean_dec(v_unused_1500_);
v___x_1484_ = v_a_1469_;
v_isShared_1485_ = v_isSharedCheck_1499_;
goto v_resetjp_1483_;
}
else
{
lean_inc(v_fst_1482_);
lean_dec(v_a_1469_);
v___x_1484_ = lean_box(0);
v_isShared_1485_ = v_isSharedCheck_1499_;
goto v_resetjp_1483_;
}
v_resetjp_1483_:
{
lean_object* v_fst_1486_; lean_object* v___x_1488_; uint8_t v_isShared_1489_; uint8_t v_isSharedCheck_1497_; 
v_fst_1486_ = lean_ctor_get(v_snd_1479_, 0);
v_isSharedCheck_1497_ = !lean_is_exclusive(v_snd_1479_);
if (v_isSharedCheck_1497_ == 0)
{
lean_object* v_unused_1498_; 
v_unused_1498_ = lean_ctor_get(v_snd_1479_, 1);
lean_dec(v_unused_1498_);
v___x_1488_ = v_snd_1479_;
v_isShared_1489_ = v_isSharedCheck_1497_;
goto v_resetjp_1487_;
}
else
{
lean_inc(v_fst_1486_);
lean_dec(v_snd_1479_);
v___x_1488_ = lean_box(0);
v_isShared_1489_ = v_isSharedCheck_1497_;
goto v_resetjp_1487_;
}
v_resetjp_1487_:
{
lean_object* v___x_1491_; 
if (v_isShared_1489_ == 0)
{
v___x_1491_ = v___x_1488_;
goto v_reusejp_1490_;
}
else
{
lean_object* v_reuseFailAlloc_1496_; 
v_reuseFailAlloc_1496_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1496_, 0, v_fst_1486_);
lean_ctor_set(v_reuseFailAlloc_1496_, 1, v_snd_1480_);
v___x_1491_ = v_reuseFailAlloc_1496_;
goto v_reusejp_1490_;
}
v_reusejp_1490_:
{
lean_object* v___x_1493_; 
if (v_isShared_1485_ == 0)
{
lean_ctor_set(v___x_1484_, 1, v___x_1491_);
v___x_1493_ = v___x_1484_;
goto v_reusejp_1492_;
}
else
{
lean_object* v_reuseFailAlloc_1495_; 
v_reuseFailAlloc_1495_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1495_, 0, v_fst_1482_);
lean_ctor_set(v_reuseFailAlloc_1495_, 1, v___x_1491_);
v___x_1493_ = v_reuseFailAlloc_1495_;
goto v_reusejp_1492_;
}
v_reusejp_1492_:
{
lean_object* v___x_1494_; 
v___x_1494_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1494_, 0, v___x_1493_);
return v___x_1494_;
}
}
}
}
}
else
{
lean_object* v_fst_1501_; lean_object* v___x_1503_; uint8_t v_isShared_1504_; uint8_t v_isSharedCheck_1614_; 
v_fst_1501_ = lean_ctor_get(v_a_1469_, 0);
v_isSharedCheck_1614_ = !lean_is_exclusive(v_a_1469_);
if (v_isSharedCheck_1614_ == 0)
{
lean_object* v_unused_1615_; 
v_unused_1615_ = lean_ctor_get(v_a_1469_, 1);
lean_dec(v_unused_1615_);
v___x_1503_ = v_a_1469_;
v_isShared_1504_ = v_isSharedCheck_1614_;
goto v_resetjp_1502_;
}
else
{
lean_inc(v_fst_1501_);
lean_dec(v_a_1469_);
v___x_1503_ = lean_box(0);
v_isShared_1504_ = v_isSharedCheck_1614_;
goto v_resetjp_1502_;
}
v_resetjp_1502_:
{
lean_object* v_fst_1505_; lean_object* v___x_1507_; uint8_t v_isShared_1508_; uint8_t v_isSharedCheck_1612_; 
v_fst_1505_ = lean_ctor_get(v_snd_1479_, 0);
v_isSharedCheck_1612_ = !lean_is_exclusive(v_snd_1479_);
if (v_isSharedCheck_1612_ == 0)
{
lean_object* v_unused_1613_; 
v_unused_1613_ = lean_ctor_get(v_snd_1479_, 1);
lean_dec(v_unused_1613_);
v___x_1507_ = v_snd_1479_;
v_isShared_1508_ = v_isSharedCheck_1612_;
goto v_resetjp_1506_;
}
else
{
lean_inc(v_fst_1505_);
lean_dec(v_snd_1479_);
v___x_1507_ = lean_box(0);
v_isShared_1508_ = v_isSharedCheck_1612_;
goto v_resetjp_1506_;
}
v_resetjp_1506_:
{
uint8_t v_again_1509_; lean_object* v___x_1510_; lean_object* v_numRefused_1511_; lean_object* v___x_1512_; lean_object* v_refusal_x3f_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; 
v_again_1509_ = 1;
v___x_1510_ = lean_st_ref_get(v___y_1473_);
v_numRefused_1511_ = lean_ctor_get(v___x_1510_, 7);
lean_inc(v_numRefused_1511_);
lean_dec(v___x_1510_);
v___x_1512_ = lean_st_ref_get(v___y_1473_);
v_refusal_x3f_1513_ = lean_ctor_get(v___x_1512_, 8);
lean_inc(v_refusal_x3f_1513_);
lean_dec(v___x_1512_);
v___x_1514_ = lean_box(0);
lean_inc(v_fst_1505_);
lean_inc(v_fst_1501_);
lean_inc(v_guard_x3f_1467_);
v___x_1515_ = l_Lean_Meta_Simp_Guarded_appGuard___redArg(v_guard_x3f_1467_, v_fst_1501_, v_fst_1505_, v___x_1514_, v_again_1509_, v___y_1474_);
if (lean_obj_tag(v___x_1515_) == 0)
{
lean_object* v_a_1516_; lean_object* v___x_1517_; 
v_a_1516_ = lean_ctor_get(v___x_1515_, 0);
lean_inc(v_a_1516_);
lean_dec_ref_known(v___x_1515_, 1);
lean_inc(v_fst_1501_);
lean_inc_ref(v_w_1468_);
v___x_1517_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1468_, v_a_1516_, v_fst_1501_, v___y_1470_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_, v___y_1477_);
if (lean_obj_tag(v___x_1517_) == 0)
{
lean_object* v_a_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; 
v_a_1518_ = lean_ctor_get(v___x_1517_, 0);
lean_inc_n(v_a_1518_, 2);
lean_dec_ref_known(v___x_1517_, 1);
v___x_1519_ = lean_array_get_size(v_fst_1505_);
v___x_1520_ = l_Lean_Meta_getFunInfoNArgs(v_a_1518_, v___x_1519_, v___y_1474_, v___y_1475_, v___y_1476_, v___y_1477_);
if (lean_obj_tag(v___x_1520_) == 0)
{
lean_object* v_a_1521_; lean_object* v_paramInfo_1522_; lean_object* v___x_1524_; uint8_t v_isShared_1525_; uint8_t v_isSharedCheck_1586_; 
v_a_1521_ = lean_ctor_get(v___x_1520_, 0);
lean_inc(v_a_1521_);
lean_dec_ref_known(v___x_1520_, 1);
v_paramInfo_1522_ = lean_ctor_get(v_a_1521_, 0);
v_isSharedCheck_1586_ = !lean_is_exclusive(v_a_1521_);
if (v_isSharedCheck_1586_ == 0)
{
lean_object* v_unused_1587_; 
v_unused_1587_ = lean_ctor_get(v_a_1521_, 1);
lean_dec(v_unused_1587_);
v___x_1524_ = v_a_1521_;
v_isShared_1525_ = v_isSharedCheck_1586_;
goto v_resetjp_1523_;
}
else
{
lean_inc(v_paramInfo_1522_);
lean_dec(v_a_1521_);
v___x_1524_ = lean_box(0);
v_isShared_1525_ = v_isSharedCheck_1586_;
goto v_resetjp_1523_;
}
v_resetjp_1523_:
{
lean_object* v___x_1526_; lean_object* v___x_1527_; 
v___x_1526_ = lean_unsigned_to_nat(0u);
lean_inc(v_fst_1505_);
lean_inc_ref(v_w_1468_);
lean_inc(v_a_1518_);
lean_inc(v_guard_x3f_1467_);
v___x_1527_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12___redArg(v_guard_x3f_1467_, v_a_1518_, v_w_1468_, v_paramInfo_1522_, v___x_1519_, v___x_1526_, v_fst_1505_, v___y_1470_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_, v___y_1477_);
lean_dec_ref(v_paramInfo_1522_);
if (lean_obj_tag(v___x_1527_) == 0)
{
lean_object* v_a_1528_; lean_object* v___x_1529_; uint8_t v___y_1531_; uint8_t v___y_1562_; lean_object* v_numRefused_1569_; uint8_t v___x_1570_; 
v_a_1528_ = lean_ctor_get(v___x_1527_, 0);
lean_inc(v_a_1528_);
lean_dec_ref_known(v___x_1527_, 1);
v___x_1529_ = lean_st_ref_get(v___y_1473_);
v_numRefused_1569_ = lean_ctor_get(v___x_1529_, 7);
lean_inc(v_numRefused_1569_);
lean_dec(v___x_1529_);
v___x_1570_ = lean_nat_dec_lt(v_numRefused_1511_, v_numRefused_1569_);
lean_dec(v_numRefused_1569_);
lean_dec(v_numRefused_1511_);
if (v___x_1570_ == 0)
{
lean_dec(v_refusal_x3f_1513_);
lean_del_object(v___x_1507_);
lean_dec(v_fst_1505_);
lean_del_object(v___x_1503_);
lean_dec(v_fst_1501_);
lean_dec(v_snd_1480_);
v___y_1562_ = v___x_1570_;
goto v___jp_1561_;
}
else
{
uint8_t v___x_1571_; 
v___x_1571_ = lean_expr_eqv(v_a_1518_, v_fst_1501_);
lean_dec(v_fst_1501_);
if (v___x_1571_ == 0)
{
lean_del_object(v___x_1524_);
lean_dec(v_fst_1505_);
lean_dec(v_snd_1480_);
v___y_1531_ = v_again_1509_;
goto v___jp_1530_;
}
else
{
lean_object* v___x_1572_; uint8_t v___x_1573_; 
v___x_1572_ = lean_array_get_size(v_a_1528_);
v___x_1573_ = lean_nat_dec_eq(v___x_1572_, v___x_1519_);
if (v___x_1573_ == 0)
{
uint8_t v___x_1574_; 
lean_del_object(v___x_1524_);
lean_dec(v_fst_1505_);
v___x_1574_ = lean_unbox(v_snd_1480_);
lean_dec(v_snd_1480_);
v___y_1531_ = v___x_1574_;
goto v___jp_1530_;
}
else
{
uint8_t v___x_1575_; 
v___x_1575_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___redArg(v_a_1528_, v_fst_1505_, v___x_1572_);
lean_dec(v_fst_1505_);
if (v___x_1575_ == 0)
{
uint8_t v___x_1576_; 
lean_del_object(v___x_1524_);
v___x_1576_ = lean_unbox(v_snd_1480_);
lean_dec(v_snd_1480_);
v___y_1531_ = v___x_1576_;
goto v___jp_1530_;
}
else
{
uint8_t v___x_1577_; 
lean_dec(v_refusal_x3f_1513_);
lean_del_object(v___x_1507_);
lean_del_object(v___x_1503_);
lean_dec(v_snd_1480_);
v___x_1577_ = 0;
v___y_1562_ = v___x_1577_;
goto v___jp_1561_;
}
}
}
}
v___jp_1530_:
{
lean_object* v___x_1532_; lean_object* v_cache_1533_; lean_object* v_hypCache_1534_; lean_object* v_congrCache_1535_; lean_object* v_dsimpCache_1536_; lean_object* v_usedTheorems_1537_; lean_object* v_numSteps_1538_; lean_object* v_diag_1539_; lean_object* v_numRefused_1540_; lean_object* v_resumeRewrite_x3f_1541_; lean_object* v_lastRewrite_x3f_1542_; lean_object* v_nextGuard_x3f_1543_; lean_object* v___x_1545_; uint8_t v_isShared_1546_; uint8_t v_isSharedCheck_1559_; 
v___x_1532_ = lean_st_ref_take(v___y_1473_);
v_cache_1533_ = lean_ctor_get(v___x_1532_, 0);
v_hypCache_1534_ = lean_ctor_get(v___x_1532_, 1);
v_congrCache_1535_ = lean_ctor_get(v___x_1532_, 2);
v_dsimpCache_1536_ = lean_ctor_get(v___x_1532_, 3);
v_usedTheorems_1537_ = lean_ctor_get(v___x_1532_, 4);
v_numSteps_1538_ = lean_ctor_get(v___x_1532_, 5);
v_diag_1539_ = lean_ctor_get(v___x_1532_, 6);
v_numRefused_1540_ = lean_ctor_get(v___x_1532_, 7);
v_resumeRewrite_x3f_1541_ = lean_ctor_get(v___x_1532_, 9);
v_lastRewrite_x3f_1542_ = lean_ctor_get(v___x_1532_, 10);
v_nextGuard_x3f_1543_ = lean_ctor_get(v___x_1532_, 11);
v_isSharedCheck_1559_ = !lean_is_exclusive(v___x_1532_);
if (v_isSharedCheck_1559_ == 0)
{
lean_object* v_unused_1560_; 
v_unused_1560_ = lean_ctor_get(v___x_1532_, 8);
lean_dec(v_unused_1560_);
v___x_1545_ = v___x_1532_;
v_isShared_1546_ = v_isSharedCheck_1559_;
goto v_resetjp_1544_;
}
else
{
lean_inc(v_nextGuard_x3f_1543_);
lean_inc(v_lastRewrite_x3f_1542_);
lean_inc(v_resumeRewrite_x3f_1541_);
lean_inc(v_numRefused_1540_);
lean_inc(v_diag_1539_);
lean_inc(v_numSteps_1538_);
lean_inc(v_usedTheorems_1537_);
lean_inc(v_dsimpCache_1536_);
lean_inc(v_congrCache_1535_);
lean_inc(v_hypCache_1534_);
lean_inc(v_cache_1533_);
lean_dec(v___x_1532_);
v___x_1545_ = lean_box(0);
v_isShared_1546_ = v_isSharedCheck_1559_;
goto v_resetjp_1544_;
}
v_resetjp_1544_:
{
lean_object* v___x_1548_; 
if (v_isShared_1546_ == 0)
{
lean_ctor_set(v___x_1545_, 8, v_refusal_x3f_1513_);
v___x_1548_ = v___x_1545_;
goto v_reusejp_1547_;
}
else
{
lean_object* v_reuseFailAlloc_1558_; 
v_reuseFailAlloc_1558_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_1558_, 0, v_cache_1533_);
lean_ctor_set(v_reuseFailAlloc_1558_, 1, v_hypCache_1534_);
lean_ctor_set(v_reuseFailAlloc_1558_, 2, v_congrCache_1535_);
lean_ctor_set(v_reuseFailAlloc_1558_, 3, v_dsimpCache_1536_);
lean_ctor_set(v_reuseFailAlloc_1558_, 4, v_usedTheorems_1537_);
lean_ctor_set(v_reuseFailAlloc_1558_, 5, v_numSteps_1538_);
lean_ctor_set(v_reuseFailAlloc_1558_, 6, v_diag_1539_);
lean_ctor_set(v_reuseFailAlloc_1558_, 7, v_numRefused_1540_);
lean_ctor_set(v_reuseFailAlloc_1558_, 8, v_refusal_x3f_1513_);
lean_ctor_set(v_reuseFailAlloc_1558_, 9, v_resumeRewrite_x3f_1541_);
lean_ctor_set(v_reuseFailAlloc_1558_, 10, v_lastRewrite_x3f_1542_);
lean_ctor_set(v_reuseFailAlloc_1558_, 11, v_nextGuard_x3f_1543_);
v___x_1548_ = v_reuseFailAlloc_1558_;
goto v_reusejp_1547_;
}
v_reusejp_1547_:
{
lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1552_; 
v___x_1549_ = lean_st_ref_put(v___y_1473_, v___x_1548_);
v___x_1550_ = lean_box(v___y_1531_);
if (v_isShared_1508_ == 0)
{
lean_ctor_set(v___x_1507_, 1, v___x_1550_);
lean_ctor_set(v___x_1507_, 0, v_a_1528_);
v___x_1552_ = v___x_1507_;
goto v_reusejp_1551_;
}
else
{
lean_object* v_reuseFailAlloc_1557_; 
v_reuseFailAlloc_1557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1557_, 0, v_a_1528_);
lean_ctor_set(v_reuseFailAlloc_1557_, 1, v___x_1550_);
v___x_1552_ = v_reuseFailAlloc_1557_;
goto v_reusejp_1551_;
}
v_reusejp_1551_:
{
lean_object* v___x_1554_; 
if (v_isShared_1504_ == 0)
{
lean_ctor_set(v___x_1503_, 1, v___x_1552_);
lean_ctor_set(v___x_1503_, 0, v_a_1518_);
v___x_1554_ = v___x_1503_;
goto v_reusejp_1553_;
}
else
{
lean_object* v_reuseFailAlloc_1556_; 
v_reuseFailAlloc_1556_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1556_, 0, v_a_1518_);
lean_ctor_set(v_reuseFailAlloc_1556_, 1, v___x_1552_);
v___x_1554_ = v_reuseFailAlloc_1556_;
goto v_reusejp_1553_;
}
v_reusejp_1553_:
{
v_a_1469_ = v___x_1554_;
goto _start;
}
}
}
}
}
v___jp_1561_:
{
lean_object* v___x_1563_; lean_object* v___x_1565_; 
v___x_1563_ = lean_box(v___y_1562_);
if (v_isShared_1525_ == 0)
{
lean_ctor_set(v___x_1524_, 1, v___x_1563_);
lean_ctor_set(v___x_1524_, 0, v_a_1528_);
v___x_1565_ = v___x_1524_;
goto v_reusejp_1564_;
}
else
{
lean_object* v_reuseFailAlloc_1568_; 
v_reuseFailAlloc_1568_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1568_, 0, v_a_1528_);
lean_ctor_set(v_reuseFailAlloc_1568_, 1, v___x_1563_);
v___x_1565_ = v_reuseFailAlloc_1568_;
goto v_reusejp_1564_;
}
v_reusejp_1564_:
{
lean_object* v___x_1566_; 
v___x_1566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1566_, 0, v_a_1518_);
lean_ctor_set(v___x_1566_, 1, v___x_1565_);
v_a_1469_ = v___x_1566_;
goto _start;
}
}
}
else
{
lean_object* v_a_1578_; lean_object* v___x_1580_; uint8_t v_isShared_1581_; uint8_t v_isSharedCheck_1585_; 
lean_del_object(v___x_1524_);
lean_dec(v_a_1518_);
lean_dec(v_refusal_x3f_1513_);
lean_dec(v_numRefused_1511_);
lean_del_object(v___x_1507_);
lean_dec(v_fst_1505_);
lean_del_object(v___x_1503_);
lean_dec(v_fst_1501_);
lean_dec(v_snd_1480_);
lean_dec_ref(v_w_1468_);
lean_dec(v_guard_x3f_1467_);
v_a_1578_ = lean_ctor_get(v___x_1527_, 0);
v_isSharedCheck_1585_ = !lean_is_exclusive(v___x_1527_);
if (v_isSharedCheck_1585_ == 0)
{
v___x_1580_ = v___x_1527_;
v_isShared_1581_ = v_isSharedCheck_1585_;
goto v_resetjp_1579_;
}
else
{
lean_inc(v_a_1578_);
lean_dec(v___x_1527_);
v___x_1580_ = lean_box(0);
v_isShared_1581_ = v_isSharedCheck_1585_;
goto v_resetjp_1579_;
}
v_resetjp_1579_:
{
lean_object* v___x_1583_; 
if (v_isShared_1581_ == 0)
{
v___x_1583_ = v___x_1580_;
goto v_reusejp_1582_;
}
else
{
lean_object* v_reuseFailAlloc_1584_; 
v_reuseFailAlloc_1584_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1584_, 0, v_a_1578_);
v___x_1583_ = v_reuseFailAlloc_1584_;
goto v_reusejp_1582_;
}
v_reusejp_1582_:
{
return v___x_1583_;
}
}
}
}
}
else
{
lean_object* v_a_1588_; lean_object* v___x_1590_; uint8_t v_isShared_1591_; uint8_t v_isSharedCheck_1595_; 
lean_dec(v_a_1518_);
lean_dec(v_refusal_x3f_1513_);
lean_dec(v_numRefused_1511_);
lean_del_object(v___x_1507_);
lean_dec(v_fst_1505_);
lean_del_object(v___x_1503_);
lean_dec(v_fst_1501_);
lean_dec(v_snd_1480_);
lean_dec_ref(v_w_1468_);
lean_dec(v_guard_x3f_1467_);
v_a_1588_ = lean_ctor_get(v___x_1520_, 0);
v_isSharedCheck_1595_ = !lean_is_exclusive(v___x_1520_);
if (v_isSharedCheck_1595_ == 0)
{
v___x_1590_ = v___x_1520_;
v_isShared_1591_ = v_isSharedCheck_1595_;
goto v_resetjp_1589_;
}
else
{
lean_inc(v_a_1588_);
lean_dec(v___x_1520_);
v___x_1590_ = lean_box(0);
v_isShared_1591_ = v_isSharedCheck_1595_;
goto v_resetjp_1589_;
}
v_resetjp_1589_:
{
lean_object* v___x_1593_; 
if (v_isShared_1591_ == 0)
{
v___x_1593_ = v___x_1590_;
goto v_reusejp_1592_;
}
else
{
lean_object* v_reuseFailAlloc_1594_; 
v_reuseFailAlloc_1594_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1594_, 0, v_a_1588_);
v___x_1593_ = v_reuseFailAlloc_1594_;
goto v_reusejp_1592_;
}
v_reusejp_1592_:
{
return v___x_1593_;
}
}
}
}
else
{
lean_object* v_a_1596_; lean_object* v___x_1598_; uint8_t v_isShared_1599_; uint8_t v_isSharedCheck_1603_; 
lean_dec(v_refusal_x3f_1513_);
lean_dec(v_numRefused_1511_);
lean_del_object(v___x_1507_);
lean_dec(v_fst_1505_);
lean_del_object(v___x_1503_);
lean_dec(v_fst_1501_);
lean_dec(v_snd_1480_);
lean_dec_ref(v_w_1468_);
lean_dec(v_guard_x3f_1467_);
v_a_1596_ = lean_ctor_get(v___x_1517_, 0);
v_isSharedCheck_1603_ = !lean_is_exclusive(v___x_1517_);
if (v_isSharedCheck_1603_ == 0)
{
v___x_1598_ = v___x_1517_;
v_isShared_1599_ = v_isSharedCheck_1603_;
goto v_resetjp_1597_;
}
else
{
lean_inc(v_a_1596_);
lean_dec(v___x_1517_);
v___x_1598_ = lean_box(0);
v_isShared_1599_ = v_isSharedCheck_1603_;
goto v_resetjp_1597_;
}
v_resetjp_1597_:
{
lean_object* v___x_1601_; 
if (v_isShared_1599_ == 0)
{
v___x_1601_ = v___x_1598_;
goto v_reusejp_1600_;
}
else
{
lean_object* v_reuseFailAlloc_1602_; 
v_reuseFailAlloc_1602_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1602_, 0, v_a_1596_);
v___x_1601_ = v_reuseFailAlloc_1602_;
goto v_reusejp_1600_;
}
v_reusejp_1600_:
{
return v___x_1601_;
}
}
}
}
else
{
lean_object* v_a_1604_; lean_object* v___x_1606_; uint8_t v_isShared_1607_; uint8_t v_isSharedCheck_1611_; 
lean_dec(v_refusal_x3f_1513_);
lean_dec(v_numRefused_1511_);
lean_del_object(v___x_1507_);
lean_dec(v_fst_1505_);
lean_del_object(v___x_1503_);
lean_dec(v_fst_1501_);
lean_dec(v_snd_1480_);
lean_dec_ref(v_w_1468_);
lean_dec(v_guard_x3f_1467_);
v_a_1604_ = lean_ctor_get(v___x_1515_, 0);
v_isSharedCheck_1611_ = !lean_is_exclusive(v___x_1515_);
if (v_isSharedCheck_1611_ == 0)
{
v___x_1606_ = v___x_1515_;
v_isShared_1607_ = v_isSharedCheck_1611_;
goto v_resetjp_1605_;
}
else
{
lean_inc(v_a_1604_);
lean_dec(v___x_1515_);
v___x_1606_ = lean_box(0);
v_isShared_1607_ = v_isSharedCheck_1611_;
goto v_resetjp_1605_;
}
v_resetjp_1605_:
{
lean_object* v___x_1609_; 
if (v_isShared_1607_ == 0)
{
v___x_1609_ = v___x_1606_;
goto v_reusejp_1608_;
}
else
{
lean_object* v_reuseFailAlloc_1610_; 
v_reuseFailAlloc_1610_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1610_, 0, v_a_1604_);
v___x_1609_ = v_reuseFailAlloc_1610_;
goto v_reusejp_1608_;
}
v_reusejp_1608_:
{
return v___x_1609_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded(lean_object* v_w_1616_, lean_object* v_guard_x3f_1617_, lean_object* v_f_1618_, lean_object* v_args_1619_, lean_object* v_a_1620_, lean_object* v_a_1621_, lean_object* v_a_1622_, lean_object* v_a_1623_, lean_object* v_a_1624_, lean_object* v_a_1625_, lean_object* v_a_1626_, lean_object* v_a_1627_){
_start:
{
uint8_t v_again_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; lean_object* v___x_1632_; lean_object* v___x_1633_; 
v_again_1629_ = 1;
v___x_1630_ = lean_box(v_again_1629_);
v___x_1631_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1631_, 0, v_args_1619_);
lean_ctor_set(v___x_1631_, 1, v___x_1630_);
v___x_1632_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1632_, 0, v_f_1618_);
lean_ctor_set(v___x_1632_, 1, v___x_1631_);
v___x_1633_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___redArg(v_guard_x3f_1617_, v_w_1616_, v___x_1632_, v_a_1620_, v_a_1621_, v_a_1622_, v_a_1623_, v_a_1624_, v_a_1625_, v_a_1626_, v_a_1627_);
if (lean_obj_tag(v___x_1633_) == 0)
{
lean_object* v_a_1634_; lean_object* v___x_1636_; uint8_t v_isShared_1637_; uint8_t v_isSharedCheck_1652_; 
v_a_1634_ = lean_ctor_get(v___x_1633_, 0);
v_isSharedCheck_1652_ = !lean_is_exclusive(v___x_1633_);
if (v_isSharedCheck_1652_ == 0)
{
v___x_1636_ = v___x_1633_;
v_isShared_1637_ = v_isSharedCheck_1652_;
goto v_resetjp_1635_;
}
else
{
lean_inc(v_a_1634_);
lean_dec(v___x_1633_);
v___x_1636_ = lean_box(0);
v_isShared_1637_ = v_isSharedCheck_1652_;
goto v_resetjp_1635_;
}
v_resetjp_1635_:
{
lean_object* v_snd_1638_; lean_object* v_fst_1639_; lean_object* v_fst_1640_; lean_object* v___x_1642_; uint8_t v_isShared_1643_; uint8_t v_isSharedCheck_1650_; 
v_snd_1638_ = lean_ctor_get(v_a_1634_, 1);
lean_inc(v_snd_1638_);
v_fst_1639_ = lean_ctor_get(v_a_1634_, 0);
lean_inc(v_fst_1639_);
lean_dec(v_a_1634_);
v_fst_1640_ = lean_ctor_get(v_snd_1638_, 0);
v_isSharedCheck_1650_ = !lean_is_exclusive(v_snd_1638_);
if (v_isSharedCheck_1650_ == 0)
{
lean_object* v_unused_1651_; 
v_unused_1651_ = lean_ctor_get(v_snd_1638_, 1);
lean_dec(v_unused_1651_);
v___x_1642_ = v_snd_1638_;
v_isShared_1643_ = v_isSharedCheck_1650_;
goto v_resetjp_1641_;
}
else
{
lean_inc(v_fst_1640_);
lean_dec(v_snd_1638_);
v___x_1642_ = lean_box(0);
v_isShared_1643_ = v_isSharedCheck_1650_;
goto v_resetjp_1641_;
}
v_resetjp_1641_:
{
lean_object* v___x_1645_; 
if (v_isShared_1643_ == 0)
{
lean_ctor_set(v___x_1642_, 1, v_fst_1640_);
lean_ctor_set(v___x_1642_, 0, v_fst_1639_);
v___x_1645_ = v___x_1642_;
goto v_reusejp_1644_;
}
else
{
lean_object* v_reuseFailAlloc_1649_; 
v_reuseFailAlloc_1649_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1649_, 0, v_fst_1639_);
lean_ctor_set(v_reuseFailAlloc_1649_, 1, v_fst_1640_);
v___x_1645_ = v_reuseFailAlloc_1649_;
goto v_reusejp_1644_;
}
v_reusejp_1644_:
{
lean_object* v___x_1647_; 
if (v_isShared_1637_ == 0)
{
lean_ctor_set(v___x_1636_, 0, v___x_1645_);
v___x_1647_ = v___x_1636_;
goto v_reusejp_1646_;
}
else
{
lean_object* v_reuseFailAlloc_1648_; 
v_reuseFailAlloc_1648_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1648_, 0, v___x_1645_);
v___x_1647_ = v_reuseFailAlloc_1648_;
goto v_reusejp_1646_;
}
v_reusejp_1646_:
{
return v___x_1647_;
}
}
}
}
}
else
{
lean_object* v_a_1653_; lean_object* v___x_1655_; uint8_t v_isShared_1656_; uint8_t v_isSharedCheck_1660_; 
v_a_1653_ = lean_ctor_get(v___x_1633_, 0);
v_isSharedCheck_1660_ = !lean_is_exclusive(v___x_1633_);
if (v_isSharedCheck_1660_ == 0)
{
v___x_1655_ = v___x_1633_;
v_isShared_1656_ = v_isSharedCheck_1660_;
goto v_resetjp_1654_;
}
else
{
lean_inc(v_a_1653_);
lean_dec(v___x_1633_);
v___x_1655_ = lean_box(0);
v_isShared_1656_ = v_isSharedCheck_1660_;
goto v_resetjp_1654_;
}
v_resetjp_1654_:
{
lean_object* v___x_1658_; 
if (v_isShared_1656_ == 0)
{
v___x_1658_ = v___x_1655_;
goto v_reusejp_1657_;
}
else
{
lean_object* v_reuseFailAlloc_1659_; 
v_reuseFailAlloc_1659_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1659_, 0, v_a_1653_);
v___x_1658_ = v_reuseFailAlloc_1659_;
goto v_reusejp_1657_;
}
v_reusejp_1657_:
{
return v___x_1658_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___redArg(lean_object* v_guard_x3f_1661_, lean_object* v_a_1662_, lean_object* v_args_1663_, lean_object* v_w_1664_, lean_object* v_upperBound_1665_, lean_object* v_infosNew_1666_, lean_object* v_a_1667_, lean_object* v_b_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_){
_start:
{
lean_object* v_a_1679_; uint8_t v___x_1683_; 
v___x_1683_ = lean_nat_dec_lt(v_a_1667_, v_upperBound_1665_);
if (v___x_1683_ == 0)
{
lean_object* v___x_1684_; 
lean_dec(v_a_1667_);
lean_dec_ref(v_w_1664_);
lean_dec_ref(v_a_1662_);
lean_dec(v_guard_x3f_1661_);
v___x_1684_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1684_, 0, v_b_1668_);
return v___x_1684_;
}
else
{
uint8_t v_skipInstances_1685_; uint8_t v___x_1686_; lean_object* v___x_1687_; 
v_skipInstances_1685_ = lean_ctor_get_uint8(v_w_1664_, sizeof(void*)*2 + 1);
v___x_1686_ = 0;
v___x_1687_ = l_Lean_instInhabitedExpr;
if (v_skipInstances_1685_ == 0)
{
goto v___jp_1688_;
}
else
{
lean_object* v___x_1712_; uint8_t v___x_1713_; 
v___x_1712_ = lean_array_get_size(v_infosNew_1666_);
v___x_1713_ = lean_nat_dec_lt(v_a_1667_, v___x_1712_);
if (v___x_1713_ == 0)
{
goto v___jp_1688_;
}
else
{
lean_object* v___x_1714_; uint8_t v_isInstance_1715_; 
v___x_1714_ = lean_array_fget_borrowed(v_infosNew_1666_, v_a_1667_);
v_isInstance_1715_ = lean_ctor_get_uint8(v___x_1714_, sizeof(void*)*1 + 4);
if (v_isInstance_1715_ == 0)
{
goto v___jp_1688_;
}
else
{
v_a_1679_ = v_b_1668_;
goto v___jp_1678_;
}
}
}
v___jp_1688_:
{
lean_object* v___x_1689_; lean_object* v___x_1690_; 
lean_inc(v_a_1667_);
v___x_1689_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1689_, 0, v_a_1667_);
lean_inc_ref(v_b_1668_);
lean_inc_ref(v_a_1662_);
lean_inc(v_guard_x3f_1661_);
v___x_1690_ = l_Lean_Meta_Simp_Guarded_appGuard___redArg(v_guard_x3f_1661_, v_a_1662_, v_b_1668_, v___x_1689_, v___x_1686_, v___y_1673_);
if (lean_obj_tag(v___x_1690_) == 0)
{
lean_object* v_a_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; 
v_a_1691_ = lean_ctor_get(v___x_1690_, 0);
lean_inc(v_a_1691_);
lean_dec_ref_known(v___x_1690_, 1);
v___x_1692_ = lean_array_get_borrowed(v___x_1687_, v_args_1663_, v_a_1667_);
lean_inc(v___x_1692_);
lean_inc_ref(v_w_1664_);
v___x_1693_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1664_, v_a_1691_, v___x_1692_, v___y_1669_, v___y_1670_, v___y_1671_, v___y_1672_, v___y_1673_, v___y_1674_, v___y_1675_, v___y_1676_);
if (lean_obj_tag(v___x_1693_) == 0)
{
lean_object* v_a_1694_; lean_object* v___x_1695_; 
v_a_1694_ = lean_ctor_get(v___x_1693_, 0);
lean_inc(v_a_1694_);
lean_dec_ref_known(v___x_1693_, 1);
v___x_1695_ = lean_array_set(v_b_1668_, v_a_1667_, v_a_1694_);
v_a_1679_ = v___x_1695_;
goto v___jp_1678_;
}
else
{
lean_object* v_a_1696_; lean_object* v___x_1698_; uint8_t v_isShared_1699_; uint8_t v_isSharedCheck_1703_; 
lean_dec_ref(v_b_1668_);
lean_dec(v_a_1667_);
lean_dec_ref(v_w_1664_);
lean_dec_ref(v_a_1662_);
lean_dec(v_guard_x3f_1661_);
v_a_1696_ = lean_ctor_get(v___x_1693_, 0);
v_isSharedCheck_1703_ = !lean_is_exclusive(v___x_1693_);
if (v_isSharedCheck_1703_ == 0)
{
v___x_1698_ = v___x_1693_;
v_isShared_1699_ = v_isSharedCheck_1703_;
goto v_resetjp_1697_;
}
else
{
lean_inc(v_a_1696_);
lean_dec(v___x_1693_);
v___x_1698_ = lean_box(0);
v_isShared_1699_ = v_isSharedCheck_1703_;
goto v_resetjp_1697_;
}
v_resetjp_1697_:
{
lean_object* v___x_1701_; 
if (v_isShared_1699_ == 0)
{
v___x_1701_ = v___x_1698_;
goto v_reusejp_1700_;
}
else
{
lean_object* v_reuseFailAlloc_1702_; 
v_reuseFailAlloc_1702_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1702_, 0, v_a_1696_);
v___x_1701_ = v_reuseFailAlloc_1702_;
goto v_reusejp_1700_;
}
v_reusejp_1700_:
{
return v___x_1701_;
}
}
}
}
else
{
lean_object* v_a_1704_; lean_object* v___x_1706_; uint8_t v_isShared_1707_; uint8_t v_isSharedCheck_1711_; 
lean_dec_ref(v_b_1668_);
lean_dec(v_a_1667_);
lean_dec_ref(v_w_1664_);
lean_dec_ref(v_a_1662_);
lean_dec(v_guard_x3f_1661_);
v_a_1704_ = lean_ctor_get(v___x_1690_, 0);
v_isSharedCheck_1711_ = !lean_is_exclusive(v___x_1690_);
if (v_isSharedCheck_1711_ == 0)
{
v___x_1706_ = v___x_1690_;
v_isShared_1707_ = v_isSharedCheck_1711_;
goto v_resetjp_1705_;
}
else
{
lean_inc(v_a_1704_);
lean_dec(v___x_1690_);
v___x_1706_ = lean_box(0);
v_isShared_1707_ = v_isSharedCheck_1711_;
goto v_resetjp_1705_;
}
v_resetjp_1705_:
{
lean_object* v___x_1709_; 
if (v_isShared_1707_ == 0)
{
v___x_1709_ = v___x_1706_;
goto v_reusejp_1708_;
}
else
{
lean_object* v_reuseFailAlloc_1710_; 
v_reuseFailAlloc_1710_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1710_, 0, v_a_1704_);
v___x_1709_ = v_reuseFailAlloc_1710_;
goto v_reusejp_1708_;
}
v_reusejp_1708_:
{
return v___x_1709_;
}
}
}
}
}
v___jp_1678_:
{
lean_object* v___x_1680_; lean_object* v___x_1681_; 
v___x_1680_ = lean_unsigned_to_nat(1u);
v___x_1681_ = lean_nat_add(v_a_1667_, v___x_1680_);
lean_dec(v_a_1667_);
v_a_1667_ = v___x_1681_;
v_b_1668_ = v_a_1679_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp(lean_object* v_w_1716_, lean_object* v_guard_x3f_1717_, lean_object* v_e_1718_, lean_object* v_a_1719_, lean_object* v_a_1720_, lean_object* v_a_1721_, lean_object* v_a_1722_, lean_object* v_a_1723_, lean_object* v_a_1724_, lean_object* v_a_1725_, lean_object* v_a_1726_){
_start:
{
lean_object* v___y_1729_; lean_object* v___y_1730_; lean_object* v___y_1731_; lean_object* v___y_1732_; lean_object* v___y_1733_; lean_object* v___y_1734_; lean_object* v___y_1735_; lean_object* v___y_1736_; lean_object* v___y_1737_; lean_object* v___y_1738_; lean_object* v___y_1742_; lean_object* v___y_1743_; lean_object* v___y_1744_; lean_object* v___y_1745_; lean_object* v___y_1746_; lean_object* v___y_1747_; lean_object* v___y_1748_; lean_object* v___y_1749_; lean_object* v___y_1750_; lean_object* v___y_1751_; lean_object* v___y_1752_; lean_object* v___y_1753_; lean_object* v___y_1754_; lean_object* v___y_1755_; lean_object* v___y_1792_; lean_object* v___y_1793_; lean_object* v___y_1794_; lean_object* v___y_1795_; lean_object* v___y_1796_; lean_object* v___y_1797_; lean_object* v___y_1798_; lean_object* v___y_1799_; lean_object* v___y_1800_; lean_object* v___y_1801_; lean_object* v___y_1802_; lean_object* v___y_1803_; lean_object* v___y_1804_; lean_object* v___y_1805_; lean_object* v___y_1821_; lean_object* v___y_1822_; lean_object* v___y_1823_; lean_object* v___y_1824_; lean_object* v___y_1825_; lean_object* v___y_1826_; lean_object* v___y_1827_; lean_object* v_infosNew_1828_; lean_object* v___y_1829_; lean_object* v___y_1830_; lean_object* v___y_1831_; lean_object* v___y_1832_; lean_object* v___y_1833_; lean_object* v___y_1834_; lean_object* v___y_1835_; lean_object* v___y_1836_; lean_object* v_f_1855_; lean_object* v_args_1856_; lean_object* v___y_1857_; lean_object* v___y_1858_; lean_object* v___y_1859_; lean_object* v___y_1860_; lean_object* v___y_1861_; lean_object* v___y_1862_; lean_object* v___y_1863_; lean_object* v___y_1864_; lean_object* v___x_1906_; uint8_t v___x_1907_; 
v___x_1906_ = l_Lean_Expr_getAppFn(v_e_1718_);
v___x_1907_ = l_Lean_Expr_isApp(v_e_1718_);
if (v___x_1907_ == 0)
{
lean_object* v___x_1908_; 
v___x_1908_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___closed__0));
v_f_1855_ = v___x_1906_;
v_args_1856_ = v___x_1908_;
v___y_1857_ = v_a_1719_;
v___y_1858_ = v_a_1720_;
v___y_1859_ = v_a_1721_;
v___y_1860_ = v_a_1722_;
v___y_1861_ = v_a_1723_;
v___y_1862_ = v_a_1724_;
v___y_1863_ = v_a_1725_;
v___y_1864_ = v_a_1726_;
goto v___jp_1854_;
}
else
{
lean_object* v___x_1909_; lean_object* v___x_1910_; 
v___x_1909_ = l_Lean_Expr_getAppNumArgs(v_e_1718_);
v___x_1910_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1909_, v_e_1718_);
lean_dec(v___x_1909_);
v_f_1855_ = v___x_1906_;
v_args_1856_ = v___x_1910_;
v___y_1857_ = v_a_1719_;
v___y_1858_ = v_a_1720_;
v___y_1859_ = v_a_1721_;
v___y_1860_ = v_a_1722_;
v___y_1861_ = v_a_1723_;
v___y_1862_ = v_a_1724_;
v___y_1863_ = v_a_1725_;
v___y_1864_ = v_a_1726_;
goto v___jp_1854_;
}
v___jp_1728_:
{
lean_object* v___x_1739_; lean_object* v___x_1740_; 
v___x_1739_ = l_Lean_mkAppN(v___y_1736_, v___y_1737_);
lean_dec_ref(v___y_1737_);
v___x_1740_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1716_, v_guard_x3f_1717_, v___x_1739_, v___y_1732_, v___y_1735_, v___y_1731_, v___y_1734_, v___y_1733_, v___y_1738_, v___y_1729_, v___y_1730_);
return v___x_1740_;
}
v___jp_1741_:
{
if (lean_obj_tag(v___y_1749_) == 0)
{
lean_dec_ref(v___y_1755_);
lean_dec_ref(v___y_1754_);
lean_dec(v___y_1743_);
v___y_1729_ = v___y_1751_;
v___y_1730_ = v___y_1742_;
v___y_1731_ = v___y_1752_;
v___y_1732_ = v___y_1753_;
v___y_1733_ = v___y_1744_;
v___y_1734_ = v___y_1745_;
v___y_1735_ = v___y_1746_;
v___y_1736_ = v___y_1747_;
v___y_1737_ = v___y_1748_;
v___y_1738_ = v___y_1750_;
goto v___jp_1728_;
}
else
{
lean_object* v___x_1756_; lean_object* v_cache_1757_; lean_object* v_hypCache_1758_; lean_object* v_congrCache_1759_; lean_object* v_dsimpCache_1760_; lean_object* v_usedTheorems_1761_; lean_object* v_numSteps_1762_; lean_object* v_diag_1763_; lean_object* v_numRefused_1764_; lean_object* v_resumeRewrite_x3f_1765_; lean_object* v_lastRewrite_x3f_1766_; lean_object* v_nextGuard_x3f_1767_; lean_object* v___x_1769_; uint8_t v_isShared_1770_; uint8_t v_isSharedCheck_1789_; 
lean_dec_ref_known(v___y_1749_, 1);
lean_dec_ref(v___y_1748_);
lean_dec_ref(v___y_1747_);
v___x_1756_ = lean_st_ref_take(v___y_1745_);
v_cache_1757_ = lean_ctor_get(v___x_1756_, 0);
v_hypCache_1758_ = lean_ctor_get(v___x_1756_, 1);
v_congrCache_1759_ = lean_ctor_get(v___x_1756_, 2);
v_dsimpCache_1760_ = lean_ctor_get(v___x_1756_, 3);
v_usedTheorems_1761_ = lean_ctor_get(v___x_1756_, 4);
v_numSteps_1762_ = lean_ctor_get(v___x_1756_, 5);
v_diag_1763_ = lean_ctor_get(v___x_1756_, 6);
v_numRefused_1764_ = lean_ctor_get(v___x_1756_, 7);
v_resumeRewrite_x3f_1765_ = lean_ctor_get(v___x_1756_, 9);
v_lastRewrite_x3f_1766_ = lean_ctor_get(v___x_1756_, 10);
v_nextGuard_x3f_1767_ = lean_ctor_get(v___x_1756_, 11);
v_isSharedCheck_1789_ = !lean_is_exclusive(v___x_1756_);
if (v_isSharedCheck_1789_ == 0)
{
lean_object* v_unused_1790_; 
v_unused_1790_ = lean_ctor_get(v___x_1756_, 8);
lean_dec(v_unused_1790_);
v___x_1769_ = v___x_1756_;
v_isShared_1770_ = v_isSharedCheck_1789_;
goto v_resetjp_1768_;
}
else
{
lean_inc(v_nextGuard_x3f_1767_);
lean_inc(v_lastRewrite_x3f_1766_);
lean_inc(v_resumeRewrite_x3f_1765_);
lean_inc(v_numRefused_1764_);
lean_inc(v_diag_1763_);
lean_inc(v_numSteps_1762_);
lean_inc(v_usedTheorems_1761_);
lean_inc(v_dsimpCache_1760_);
lean_inc(v_congrCache_1759_);
lean_inc(v_hypCache_1758_);
lean_inc(v_cache_1757_);
lean_dec(v___x_1756_);
v___x_1769_ = lean_box(0);
v_isShared_1770_ = v_isSharedCheck_1789_;
goto v_resetjp_1768_;
}
v_resetjp_1768_:
{
lean_object* v___x_1772_; 
if (v_isShared_1770_ == 0)
{
lean_ctor_set(v___x_1769_, 8, v___y_1743_);
v___x_1772_ = v___x_1769_;
goto v_reusejp_1771_;
}
else
{
lean_object* v_reuseFailAlloc_1788_; 
v_reuseFailAlloc_1788_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_1788_, 0, v_cache_1757_);
lean_ctor_set(v_reuseFailAlloc_1788_, 1, v_hypCache_1758_);
lean_ctor_set(v_reuseFailAlloc_1788_, 2, v_congrCache_1759_);
lean_ctor_set(v_reuseFailAlloc_1788_, 3, v_dsimpCache_1760_);
lean_ctor_set(v_reuseFailAlloc_1788_, 4, v_usedTheorems_1761_);
lean_ctor_set(v_reuseFailAlloc_1788_, 5, v_numSteps_1762_);
lean_ctor_set(v_reuseFailAlloc_1788_, 6, v_diag_1763_);
lean_ctor_set(v_reuseFailAlloc_1788_, 7, v_numRefused_1764_);
lean_ctor_set(v_reuseFailAlloc_1788_, 8, v___y_1743_);
lean_ctor_set(v_reuseFailAlloc_1788_, 9, v_resumeRewrite_x3f_1765_);
lean_ctor_set(v_reuseFailAlloc_1788_, 10, v_lastRewrite_x3f_1766_);
lean_ctor_set(v_reuseFailAlloc_1788_, 11, v_nextGuard_x3f_1767_);
v___x_1772_ = v_reuseFailAlloc_1788_;
goto v_reusejp_1771_;
}
v_reusejp_1771_:
{
lean_object* v___x_1773_; lean_object* v___x_1774_; 
v___x_1773_ = lean_st_ref_put(v___y_1745_, v___x_1772_);
lean_inc(v_guard_x3f_1717_);
lean_inc_ref(v_w_1716_);
v___x_1774_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded(v_w_1716_, v_guard_x3f_1717_, v___y_1754_, v___y_1755_, v___y_1753_, v___y_1746_, v___y_1752_, v___y_1745_, v___y_1744_, v___y_1750_, v___y_1751_, v___y_1742_);
if (lean_obj_tag(v___x_1774_) == 0)
{
lean_object* v_a_1775_; lean_object* v_fst_1776_; lean_object* v_snd_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; 
v_a_1775_ = lean_ctor_get(v___x_1774_, 0);
lean_inc(v_a_1775_);
lean_dec_ref_known(v___x_1774_, 1);
v_fst_1776_ = lean_ctor_get(v_a_1775_, 0);
lean_inc(v_fst_1776_);
v_snd_1777_ = lean_ctor_get(v_a_1775_, 1);
lean_inc(v_snd_1777_);
lean_dec(v_a_1775_);
v___x_1778_ = l_Lean_mkAppN(v_fst_1776_, v_snd_1777_);
lean_dec(v_snd_1777_);
v___x_1779_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1716_, v_guard_x3f_1717_, v___x_1778_, v___y_1753_, v___y_1746_, v___y_1752_, v___y_1745_, v___y_1744_, v___y_1750_, v___y_1751_, v___y_1742_);
return v___x_1779_;
}
else
{
lean_object* v_a_1780_; lean_object* v___x_1782_; uint8_t v_isShared_1783_; uint8_t v_isSharedCheck_1787_; 
lean_dec(v_guard_x3f_1717_);
lean_dec_ref(v_w_1716_);
v_a_1780_ = lean_ctor_get(v___x_1774_, 0);
v_isSharedCheck_1787_ = !lean_is_exclusive(v___x_1774_);
if (v_isSharedCheck_1787_ == 0)
{
v___x_1782_ = v___x_1774_;
v_isShared_1783_ = v_isSharedCheck_1787_;
goto v_resetjp_1781_;
}
else
{
lean_inc(v_a_1780_);
lean_dec(v___x_1774_);
v___x_1782_ = lean_box(0);
v_isShared_1783_ = v_isSharedCheck_1787_;
goto v_resetjp_1781_;
}
v_resetjp_1781_:
{
lean_object* v___x_1785_; 
if (v_isShared_1783_ == 0)
{
v___x_1785_ = v___x_1782_;
goto v_reusejp_1784_;
}
else
{
lean_object* v_reuseFailAlloc_1786_; 
v_reuseFailAlloc_1786_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1786_, 0, v_a_1780_);
v___x_1785_ = v_reuseFailAlloc_1786_;
goto v_reusejp_1784_;
}
v_reusejp_1784_:
{
return v___x_1785_;
}
}
}
}
}
}
}
v___jp_1791_:
{
lean_object* v___x_1806_; 
lean_inc_ref(v___y_1799_);
lean_inc_ref(v___y_1798_);
lean_inc_ref(v___y_1805_);
lean_inc_ref(v___y_1804_);
v___x_1806_ = l_Lean_Meta_Simp_Guarded_checkInstanceArgs(v___y_1804_, v___y_1805_, v___y_1798_, v___y_1799_, v___y_1795_, v___y_1800_, v___y_1801_, v___y_1792_);
if (lean_obj_tag(v___x_1806_) == 0)
{
lean_object* v_a_1807_; uint8_t v___x_1808_; 
v_a_1807_ = lean_ctor_get(v___x_1806_, 0);
lean_inc(v_a_1807_);
lean_dec_ref_known(v___x_1806_, 1);
v___x_1808_ = lean_expr_eqv(v___y_1798_, v___y_1804_);
if (v___x_1808_ == 0)
{
lean_dec(v___y_1793_);
v___y_1742_ = v___y_1792_;
v___y_1743_ = v___y_1794_;
v___y_1744_ = v___y_1795_;
v___y_1745_ = v___y_1796_;
v___y_1746_ = v___y_1797_;
v___y_1747_ = v___y_1798_;
v___y_1748_ = v___y_1799_;
v___y_1749_ = v_a_1807_;
v___y_1750_ = v___y_1800_;
v___y_1751_ = v___y_1801_;
v___y_1752_ = v___y_1802_;
v___y_1753_ = v___y_1803_;
v___y_1754_ = v___y_1804_;
v___y_1755_ = v___y_1805_;
goto v___jp_1741_;
}
else
{
lean_object* v___x_1809_; uint8_t v___x_1810_; 
v___x_1809_ = lean_array_get_size(v___y_1799_);
v___x_1810_ = lean_nat_dec_eq(v___x_1809_, v___y_1793_);
lean_dec(v___y_1793_);
if (v___x_1810_ == 0)
{
v___y_1742_ = v___y_1792_;
v___y_1743_ = v___y_1794_;
v___y_1744_ = v___y_1795_;
v___y_1745_ = v___y_1796_;
v___y_1746_ = v___y_1797_;
v___y_1747_ = v___y_1798_;
v___y_1748_ = v___y_1799_;
v___y_1749_ = v_a_1807_;
v___y_1750_ = v___y_1800_;
v___y_1751_ = v___y_1801_;
v___y_1752_ = v___y_1802_;
v___y_1753_ = v___y_1803_;
v___y_1754_ = v___y_1804_;
v___y_1755_ = v___y_1805_;
goto v___jp_1741_;
}
else
{
uint8_t v___x_1811_; 
v___x_1811_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___redArg(v___y_1799_, v___y_1805_, v___x_1809_);
if (v___x_1811_ == 0)
{
v___y_1742_ = v___y_1792_;
v___y_1743_ = v___y_1794_;
v___y_1744_ = v___y_1795_;
v___y_1745_ = v___y_1796_;
v___y_1746_ = v___y_1797_;
v___y_1747_ = v___y_1798_;
v___y_1748_ = v___y_1799_;
v___y_1749_ = v_a_1807_;
v___y_1750_ = v___y_1800_;
v___y_1751_ = v___y_1801_;
v___y_1752_ = v___y_1802_;
v___y_1753_ = v___y_1803_;
v___y_1754_ = v___y_1804_;
v___y_1755_ = v___y_1805_;
goto v___jp_1741_;
}
else
{
lean_dec(v_a_1807_);
lean_dec_ref(v___y_1805_);
lean_dec_ref(v___y_1804_);
lean_dec(v___y_1794_);
v___y_1729_ = v___y_1801_;
v___y_1730_ = v___y_1792_;
v___y_1731_ = v___y_1802_;
v___y_1732_ = v___y_1803_;
v___y_1733_ = v___y_1795_;
v___y_1734_ = v___y_1796_;
v___y_1735_ = v___y_1797_;
v___y_1736_ = v___y_1798_;
v___y_1737_ = v___y_1799_;
v___y_1738_ = v___y_1800_;
goto v___jp_1728_;
}
}
}
}
else
{
lean_object* v_a_1812_; lean_object* v___x_1814_; uint8_t v_isShared_1815_; uint8_t v_isSharedCheck_1819_; 
lean_dec_ref(v___y_1805_);
lean_dec_ref(v___y_1804_);
lean_dec_ref(v___y_1799_);
lean_dec_ref(v___y_1798_);
lean_dec(v___y_1794_);
lean_dec(v___y_1793_);
lean_dec(v_guard_x3f_1717_);
lean_dec_ref(v_w_1716_);
v_a_1812_ = lean_ctor_get(v___x_1806_, 0);
v_isSharedCheck_1819_ = !lean_is_exclusive(v___x_1806_);
if (v_isSharedCheck_1819_ == 0)
{
v___x_1814_ = v___x_1806_;
v_isShared_1815_ = v_isSharedCheck_1819_;
goto v_resetjp_1813_;
}
else
{
lean_inc(v_a_1812_);
lean_dec(v___x_1806_);
v___x_1814_ = lean_box(0);
v_isShared_1815_ = v_isSharedCheck_1819_;
goto v_resetjp_1813_;
}
v_resetjp_1813_:
{
lean_object* v___x_1817_; 
if (v_isShared_1815_ == 0)
{
v___x_1817_ = v___x_1814_;
goto v_reusejp_1816_;
}
else
{
lean_object* v_reuseFailAlloc_1818_; 
v_reuseFailAlloc_1818_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1818_, 0, v_a_1812_);
v___x_1817_ = v_reuseFailAlloc_1818_;
goto v_reusejp_1816_;
}
v_reusejp_1816_:
{
return v___x_1817_;
}
}
}
}
v___jp_1820_:
{
lean_object* v___x_1837_; lean_object* v___x_1838_; 
v___x_1837_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_w_1716_);
lean_inc_ref(v___y_1826_);
lean_inc_ref(v___y_1827_);
lean_inc(v_guard_x3f_1717_);
v___x_1838_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___redArg(v_guard_x3f_1717_, v___y_1827_, v___y_1826_, v_w_1716_, v___y_1824_, v_infosNew_1828_, v___x_1837_, v___y_1826_, v___y_1829_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_, v___y_1834_, v___y_1835_, v___y_1836_);
if (lean_obj_tag(v___x_1838_) == 0)
{
lean_object* v_a_1839_; lean_object* v___x_1840_; uint8_t v___x_1841_; 
v_a_1839_ = lean_ctor_get(v___x_1838_, 0);
lean_inc(v_a_1839_);
lean_dec_ref_known(v___x_1838_, 1);
lean_inc_ref(v___y_1822_);
v___x_1840_ = lean_apply_1(v___y_1822_, v___y_1821_);
v___x_1841_ = lean_unbox(v___x_1840_);
if (v___x_1841_ == 0)
{
lean_object* v___x_1842_; uint8_t v___x_1843_; 
v___x_1842_ = lean_apply_1(v___y_1822_, v_infosNew_1828_);
v___x_1843_ = lean_unbox(v___x_1842_);
if (v___x_1843_ == 0)
{
lean_object* v___x_1844_; lean_object* v___x_1845_; 
lean_dec_ref(v___y_1826_);
lean_dec_ref(v___y_1825_);
lean_dec(v___y_1824_);
lean_dec(v___y_1823_);
v___x_1844_ = l_Lean_mkAppN(v___y_1827_, v_a_1839_);
lean_dec(v_a_1839_);
v___x_1845_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1716_, v_guard_x3f_1717_, v___x_1844_, v___y_1829_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_, v___y_1834_, v___y_1835_, v___y_1836_);
return v___x_1845_;
}
else
{
v___y_1792_ = v___y_1836_;
v___y_1793_ = v___y_1824_;
v___y_1794_ = v___y_1823_;
v___y_1795_ = v___y_1833_;
v___y_1796_ = v___y_1832_;
v___y_1797_ = v___y_1830_;
v___y_1798_ = v___y_1827_;
v___y_1799_ = v_a_1839_;
v___y_1800_ = v___y_1834_;
v___y_1801_ = v___y_1835_;
v___y_1802_ = v___y_1831_;
v___y_1803_ = v___y_1829_;
v___y_1804_ = v___y_1825_;
v___y_1805_ = v___y_1826_;
goto v___jp_1791_;
}
}
else
{
lean_dec_ref(v_infosNew_1828_);
lean_dec_ref(v___y_1822_);
v___y_1792_ = v___y_1836_;
v___y_1793_ = v___y_1824_;
v___y_1794_ = v___y_1823_;
v___y_1795_ = v___y_1833_;
v___y_1796_ = v___y_1832_;
v___y_1797_ = v___y_1830_;
v___y_1798_ = v___y_1827_;
v___y_1799_ = v_a_1839_;
v___y_1800_ = v___y_1834_;
v___y_1801_ = v___y_1835_;
v___y_1802_ = v___y_1831_;
v___y_1803_ = v___y_1829_;
v___y_1804_ = v___y_1825_;
v___y_1805_ = v___y_1826_;
goto v___jp_1791_;
}
}
else
{
lean_object* v_a_1846_; lean_object* v___x_1848_; uint8_t v_isShared_1849_; uint8_t v_isSharedCheck_1853_; 
lean_dec_ref(v_infosNew_1828_);
lean_dec_ref(v___y_1827_);
lean_dec_ref(v___y_1826_);
lean_dec_ref(v___y_1825_);
lean_dec(v___y_1824_);
lean_dec(v___y_1823_);
lean_dec_ref(v___y_1822_);
lean_dec_ref(v___y_1821_);
lean_dec(v_guard_x3f_1717_);
lean_dec_ref(v_w_1716_);
v_a_1846_ = lean_ctor_get(v___x_1838_, 0);
v_isSharedCheck_1853_ = !lean_is_exclusive(v___x_1838_);
if (v_isSharedCheck_1853_ == 0)
{
v___x_1848_ = v___x_1838_;
v_isShared_1849_ = v_isSharedCheck_1853_;
goto v_resetjp_1847_;
}
else
{
lean_inc(v_a_1846_);
lean_dec(v___x_1838_);
v___x_1848_ = lean_box(0);
v_isShared_1849_ = v_isSharedCheck_1853_;
goto v_resetjp_1847_;
}
v_resetjp_1847_:
{
lean_object* v___x_1851_; 
if (v_isShared_1849_ == 0)
{
v___x_1851_ = v___x_1848_;
goto v_reusejp_1850_;
}
else
{
lean_object* v_reuseFailAlloc_1852_; 
v_reuseFailAlloc_1852_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1852_, 0, v_a_1846_);
v___x_1851_ = v_reuseFailAlloc_1852_;
goto v_reusejp_1850_;
}
v_reusejp_1850_:
{
return v___x_1851_;
}
}
}
}
v___jp_1854_:
{
lean_object* v___x_1865_; lean_object* v___f_1866_; lean_object* v___x_1867_; 
v___x_1865_ = lean_array_get_size(v_args_1856_);
v___f_1866_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1866_, 0, v___x_1865_);
lean_inc_ref(v_f_1855_);
v___x_1867_ = l_Lean_Meta_getFunInfoNArgs(v_f_1855_, v___x_1865_, v___y_1861_, v___y_1862_, v___y_1863_, v___y_1864_);
if (lean_obj_tag(v___x_1867_) == 0)
{
lean_object* v_a_1868_; lean_object* v_paramInfo_1869_; lean_object* v___x_1870_; lean_object* v_refusal_x3f_1871_; lean_object* v___x_1872_; uint8_t v___x_1873_; lean_object* v___x_1874_; 
v_a_1868_ = lean_ctor_get(v___x_1867_, 0);
lean_inc(v_a_1868_);
lean_dec_ref_known(v___x_1867_, 1);
v_paramInfo_1869_ = lean_ctor_get(v_a_1868_, 0);
lean_inc_ref(v_paramInfo_1869_);
lean_dec(v_a_1868_);
v___x_1870_ = lean_st_ref_get(v___y_1860_);
v_refusal_x3f_1871_ = lean_ctor_get(v___x_1870_, 8);
lean_inc(v_refusal_x3f_1871_);
lean_dec(v___x_1870_);
v___x_1872_ = lean_box(0);
v___x_1873_ = 0;
lean_inc_ref(v_args_1856_);
lean_inc_ref(v_f_1855_);
lean_inc(v_guard_x3f_1717_);
v___x_1874_ = l_Lean_Meta_Simp_Guarded_appGuard___redArg(v_guard_x3f_1717_, v_f_1855_, v_args_1856_, v___x_1872_, v___x_1873_, v___y_1861_);
if (lean_obj_tag(v___x_1874_) == 0)
{
lean_object* v_a_1875_; lean_object* v___x_1876_; 
v_a_1875_ = lean_ctor_get(v___x_1874_, 0);
lean_inc(v_a_1875_);
lean_dec_ref_known(v___x_1874_, 1);
lean_inc_ref(v_f_1855_);
lean_inc_ref(v_w_1716_);
v___x_1876_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1716_, v_a_1875_, v_f_1855_, v___y_1857_, v___y_1858_, v___y_1859_, v___y_1860_, v___y_1861_, v___y_1862_, v___y_1863_, v___y_1864_);
if (lean_obj_tag(v___x_1876_) == 0)
{
lean_object* v_a_1877_; uint8_t v___x_1878_; 
v_a_1877_ = lean_ctor_get(v___x_1876_, 0);
lean_inc(v_a_1877_);
lean_dec_ref_known(v___x_1876_, 1);
v___x_1878_ = lean_expr_eqv(v_a_1877_, v_f_1855_);
if (v___x_1878_ == 0)
{
lean_object* v___x_1879_; 
lean_inc(v_a_1877_);
v___x_1879_ = l_Lean_Meta_getFunInfoNArgs(v_a_1877_, v___x_1865_, v___y_1861_, v___y_1862_, v___y_1863_, v___y_1864_);
if (lean_obj_tag(v___x_1879_) == 0)
{
lean_object* v_a_1880_; lean_object* v_paramInfo_1881_; 
v_a_1880_ = lean_ctor_get(v___x_1879_, 0);
lean_inc(v_a_1880_);
lean_dec_ref_known(v___x_1879_, 1);
v_paramInfo_1881_ = lean_ctor_get(v_a_1880_, 0);
lean_inc_ref(v_paramInfo_1881_);
lean_dec(v_a_1880_);
v___y_1821_ = v_paramInfo_1869_;
v___y_1822_ = v___f_1866_;
v___y_1823_ = v_refusal_x3f_1871_;
v___y_1824_ = v___x_1865_;
v___y_1825_ = v_f_1855_;
v___y_1826_ = v_args_1856_;
v___y_1827_ = v_a_1877_;
v_infosNew_1828_ = v_paramInfo_1881_;
v___y_1829_ = v___y_1857_;
v___y_1830_ = v___y_1858_;
v___y_1831_ = v___y_1859_;
v___y_1832_ = v___y_1860_;
v___y_1833_ = v___y_1861_;
v___y_1834_ = v___y_1862_;
v___y_1835_ = v___y_1863_;
v___y_1836_ = v___y_1864_;
goto v___jp_1820_;
}
else
{
lean_object* v_a_1882_; lean_object* v___x_1884_; uint8_t v_isShared_1885_; uint8_t v_isSharedCheck_1889_; 
lean_dec(v_a_1877_);
lean_dec(v_refusal_x3f_1871_);
lean_dec_ref(v_paramInfo_1869_);
lean_dec_ref(v___f_1866_);
lean_dec_ref(v_args_1856_);
lean_dec_ref(v_f_1855_);
lean_dec(v_guard_x3f_1717_);
lean_dec_ref(v_w_1716_);
v_a_1882_ = lean_ctor_get(v___x_1879_, 0);
v_isSharedCheck_1889_ = !lean_is_exclusive(v___x_1879_);
if (v_isSharedCheck_1889_ == 0)
{
v___x_1884_ = v___x_1879_;
v_isShared_1885_ = v_isSharedCheck_1889_;
goto v_resetjp_1883_;
}
else
{
lean_inc(v_a_1882_);
lean_dec(v___x_1879_);
v___x_1884_ = lean_box(0);
v_isShared_1885_ = v_isSharedCheck_1889_;
goto v_resetjp_1883_;
}
v_resetjp_1883_:
{
lean_object* v___x_1887_; 
if (v_isShared_1885_ == 0)
{
v___x_1887_ = v___x_1884_;
goto v_reusejp_1886_;
}
else
{
lean_object* v_reuseFailAlloc_1888_; 
v_reuseFailAlloc_1888_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1888_, 0, v_a_1882_);
v___x_1887_ = v_reuseFailAlloc_1888_;
goto v_reusejp_1886_;
}
v_reusejp_1886_:
{
return v___x_1887_;
}
}
}
}
else
{
lean_inc_ref(v_paramInfo_1869_);
v___y_1821_ = v_paramInfo_1869_;
v___y_1822_ = v___f_1866_;
v___y_1823_ = v_refusal_x3f_1871_;
v___y_1824_ = v___x_1865_;
v___y_1825_ = v_f_1855_;
v___y_1826_ = v_args_1856_;
v___y_1827_ = v_a_1877_;
v_infosNew_1828_ = v_paramInfo_1869_;
v___y_1829_ = v___y_1857_;
v___y_1830_ = v___y_1858_;
v___y_1831_ = v___y_1859_;
v___y_1832_ = v___y_1860_;
v___y_1833_ = v___y_1861_;
v___y_1834_ = v___y_1862_;
v___y_1835_ = v___y_1863_;
v___y_1836_ = v___y_1864_;
goto v___jp_1820_;
}
}
else
{
lean_dec(v_refusal_x3f_1871_);
lean_dec_ref(v_paramInfo_1869_);
lean_dec_ref(v___f_1866_);
lean_dec_ref(v_args_1856_);
lean_dec_ref(v_f_1855_);
lean_dec(v_guard_x3f_1717_);
lean_dec_ref(v_w_1716_);
return v___x_1876_;
}
}
else
{
lean_object* v_a_1890_; lean_object* v___x_1892_; uint8_t v_isShared_1893_; uint8_t v_isSharedCheck_1897_; 
lean_dec(v_refusal_x3f_1871_);
lean_dec_ref(v_paramInfo_1869_);
lean_dec_ref(v___f_1866_);
lean_dec_ref(v_args_1856_);
lean_dec_ref(v_f_1855_);
lean_dec(v_guard_x3f_1717_);
lean_dec_ref(v_w_1716_);
v_a_1890_ = lean_ctor_get(v___x_1874_, 0);
v_isSharedCheck_1897_ = !lean_is_exclusive(v___x_1874_);
if (v_isSharedCheck_1897_ == 0)
{
v___x_1892_ = v___x_1874_;
v_isShared_1893_ = v_isSharedCheck_1897_;
goto v_resetjp_1891_;
}
else
{
lean_inc(v_a_1890_);
lean_dec(v___x_1874_);
v___x_1892_ = lean_box(0);
v_isShared_1893_ = v_isSharedCheck_1897_;
goto v_resetjp_1891_;
}
v_resetjp_1891_:
{
lean_object* v___x_1895_; 
if (v_isShared_1893_ == 0)
{
v___x_1895_ = v___x_1892_;
goto v_reusejp_1894_;
}
else
{
lean_object* v_reuseFailAlloc_1896_; 
v_reuseFailAlloc_1896_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1896_, 0, v_a_1890_);
v___x_1895_ = v_reuseFailAlloc_1896_;
goto v_reusejp_1894_;
}
v_reusejp_1894_:
{
return v___x_1895_;
}
}
}
}
else
{
lean_object* v_a_1898_; lean_object* v___x_1900_; uint8_t v_isShared_1901_; uint8_t v_isSharedCheck_1905_; 
lean_dec_ref(v___f_1866_);
lean_dec_ref(v_args_1856_);
lean_dec_ref(v_f_1855_);
lean_dec(v_guard_x3f_1717_);
lean_dec_ref(v_w_1716_);
v_a_1898_ = lean_ctor_get(v___x_1867_, 0);
v_isSharedCheck_1905_ = !lean_is_exclusive(v___x_1867_);
if (v_isSharedCheck_1905_ == 0)
{
v___x_1900_ = v___x_1867_;
v_isShared_1901_ = v_isSharedCheck_1905_;
goto v_resetjp_1899_;
}
else
{
lean_inc(v_a_1898_);
lean_dec(v___x_1867_);
v___x_1900_ = lean_box(0);
v_isShared_1901_ = v_isSharedCheck_1905_;
goto v_resetjp_1899_;
}
v_resetjp_1899_:
{
lean_object* v___x_1903_; 
if (v_isShared_1901_ == 0)
{
v___x_1903_ = v___x_1900_;
goto v_reusejp_1902_;
}
else
{
lean_object* v_reuseFailAlloc_1904_; 
v_reuseFailAlloc_1904_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1904_, 0, v_a_1898_);
v___x_1903_ = v_reuseFailAlloc_1904_;
goto v_reusejp_1902_;
}
v_reusejp_1902_:
{
return v___x_1903_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren(lean_object* v_w_1911_, lean_object* v_guard_x3f_1912_, lean_object* v_e_1913_, lean_object* v_a_1914_, lean_object* v_a_1915_, lean_object* v_a_1916_, lean_object* v_a_1917_, lean_object* v_a_1918_, lean_object* v_a_1919_, lean_object* v_a_1920_, lean_object* v_a_1921_){
_start:
{
switch(lean_obj_tag(v_e_1913_))
{
case 7:
{
lean_object* v___x_1923_; lean_object* v___x_1924_; 
v___x_1923_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___closed__0));
v___x_1924_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall(v_w_1911_, v_guard_x3f_1912_, v___x_1923_, v_e_1913_, v_a_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_);
return v___x_1924_;
}
case 6:
{
lean_object* v___x_1925_; lean_object* v___x_1926_; 
v___x_1925_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___closed__0));
v___x_1926_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda(v_w_1911_, v_guard_x3f_1912_, v___x_1925_, v_e_1913_, v_a_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_);
return v___x_1926_;
}
case 8:
{
lean_object* v___x_1927_; lean_object* v___x_1928_; 
v___x_1927_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___closed__0));
v___x_1928_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet(v_w_1911_, v_guard_x3f_1912_, v___x_1927_, v_e_1913_, v_a_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_);
return v___x_1928_;
}
case 5:
{
lean_object* v___x_1929_; 
v___x_1929_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp(v_w_1911_, v_guard_x3f_1912_, v_e_1913_, v_a_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_);
lean_dec_ref_known(v_e_1913_, 2);
return v___x_1929_;
}
case 10:
{
lean_object* v_data_1930_; lean_object* v_expr_1931_; lean_object* v___f_1932_; lean_object* v___x_1933_; lean_object* v___x_1934_; 
v_data_1930_ = lean_ctor_get(v_e_1913_, 0);
v_expr_1931_ = lean_ctor_get(v_e_1913_, 1);
lean_inc_ref(v_e_1913_);
lean_inc(v_data_1930_);
lean_inc_ref_n(v_expr_1931_, 2);
v___f_1932_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__0___boxed), 9, 3);
lean_closure_set(v___f_1932_, 0, v_expr_1931_);
lean_closure_set(v___f_1932_, 1, v_data_1930_);
lean_closure_set(v___f_1932_, 2, v_e_1913_);
lean_inc(v_guard_x3f_1912_);
v___x_1933_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_1912_, v___f_1932_);
lean_inc_ref(v_w_1911_);
v___x_1934_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1911_, v___x_1933_, v_expr_1931_, v_a_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_);
if (lean_obj_tag(v___x_1934_) == 0)
{
lean_object* v_a_1935_; size_t v___x_1936_; size_t v___x_1937_; uint8_t v___x_1938_; 
v_a_1935_ = lean_ctor_get(v___x_1934_, 0);
lean_inc(v_a_1935_);
lean_dec_ref_known(v___x_1934_, 1);
v___x_1936_ = lean_ptr_addr(v_expr_1931_);
v___x_1937_ = lean_ptr_addr(v_a_1935_);
v___x_1938_ = lean_usize_dec_eq(v___x_1936_, v___x_1937_);
if (v___x_1938_ == 0)
{
lean_object* v___x_1939_; lean_object* v___x_1940_; 
lean_inc(v_data_1930_);
lean_dec_ref_known(v_e_1913_, 2);
v___x_1939_ = l_Lean_Expr_mdata___override(v_data_1930_, v_a_1935_);
v___x_1940_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1911_, v_guard_x3f_1912_, v___x_1939_, v_a_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_);
return v___x_1940_;
}
else
{
lean_object* v___x_1941_; 
lean_dec(v_a_1935_);
v___x_1941_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1911_, v_guard_x3f_1912_, v_e_1913_, v_a_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_);
return v___x_1941_;
}
}
else
{
lean_dec_ref_known(v_e_1913_, 2);
lean_dec(v_guard_x3f_1912_);
lean_dec_ref(v_w_1911_);
return v___x_1934_;
}
}
case 11:
{
lean_object* v_typeName_1942_; lean_object* v_idx_1943_; lean_object* v_struct_1944_; lean_object* v___f_1945_; lean_object* v___x_1946_; lean_object* v___x_1947_; 
v_typeName_1942_ = lean_ctor_get(v_e_1913_, 0);
v_idx_1943_ = lean_ctor_get(v_e_1913_, 1);
v_struct_1944_ = lean_ctor_get(v_e_1913_, 2);
lean_inc_ref(v_e_1913_);
lean_inc(v_idx_1943_);
lean_inc(v_typeName_1942_);
lean_inc_ref_n(v_struct_1944_, 2);
v___f_1945_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__1___boxed), 10, 4);
lean_closure_set(v___f_1945_, 0, v_struct_1944_);
lean_closure_set(v___f_1945_, 1, v_typeName_1942_);
lean_closure_set(v___f_1945_, 2, v_idx_1943_);
lean_closure_set(v___f_1945_, 3, v_e_1913_);
lean_inc(v_guard_x3f_1912_);
v___x_1946_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_1912_, v___f_1945_);
lean_inc_ref(v_w_1911_);
v___x_1947_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1911_, v___x_1946_, v_struct_1944_, v_a_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_);
if (lean_obj_tag(v___x_1947_) == 0)
{
lean_object* v_a_1948_; size_t v___x_1949_; size_t v___x_1950_; uint8_t v___x_1951_; 
v_a_1948_ = lean_ctor_get(v___x_1947_, 0);
lean_inc(v_a_1948_);
lean_dec_ref_known(v___x_1947_, 1);
v___x_1949_ = lean_ptr_addr(v_struct_1944_);
v___x_1950_ = lean_ptr_addr(v_a_1948_);
v___x_1951_ = lean_usize_dec_eq(v___x_1949_, v___x_1950_);
if (v___x_1951_ == 0)
{
lean_object* v___x_1952_; lean_object* v___x_1953_; 
lean_inc(v_idx_1943_);
lean_inc(v_typeName_1942_);
lean_dec_ref_known(v_e_1913_, 3);
v___x_1952_ = l_Lean_Expr_proj___override(v_typeName_1942_, v_idx_1943_, v_a_1948_);
v___x_1953_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1911_, v_guard_x3f_1912_, v___x_1952_, v_a_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_);
return v___x_1953_;
}
else
{
lean_object* v___x_1954_; 
lean_dec(v_a_1948_);
v___x_1954_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1911_, v_guard_x3f_1912_, v_e_1913_, v_a_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_);
return v___x_1954_;
}
}
else
{
lean_dec_ref_known(v_e_1913_, 3);
lean_dec(v_guard_x3f_1912_);
lean_dec_ref(v_w_1911_);
return v___x_1947_;
}
}
default: 
{
lean_object* v___x_1955_; 
v___x_1955_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1911_, v_guard_x3f_1912_, v_e_1913_, v_a_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_);
return v___x_1955_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps(lean_object* v_w_1956_, lean_object* v_guard_x3f_1957_, lean_object* v_e_1958_, lean_object* v_a_1959_, lean_object* v_a_1960_, lean_object* v_a_1961_, lean_object* v_a_1962_, lean_object* v_a_1963_, lean_object* v_a_1964_, lean_object* v_a_1965_, lean_object* v_a_1966_){
_start:
{
lean_object* v_toCold_1968_; lean_object* v_currRecDepth_1969_; lean_object* v_ref_1970_; uint16_t v_optionFlags_1971_; uint8_t v_suppressElabErrors_1972_; uint8_t v_checkDeprecated_1973_; uint8_t v_isRecordingDeps_1974_; lean_object* v_maxRecDepth_1975_; lean_object* v___x_1976_; lean_object* v___x_2015_; uint8_t v___x_2016_; 
v_toCold_1968_ = lean_ctor_get(v_a_1965_, 0);
v_currRecDepth_1969_ = lean_ctor_get(v_a_1965_, 1);
v_ref_1970_ = lean_ctor_get(v_a_1965_, 2);
v_optionFlags_1971_ = lean_ctor_get_uint16(v_a_1965_, sizeof(void*)*3);
v_suppressElabErrors_1972_ = lean_ctor_get_uint8(v_a_1965_, sizeof(void*)*3 + 2);
v_checkDeprecated_1973_ = lean_ctor_get_uint8(v_a_1965_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1974_ = lean_ctor_get_uint8(v_a_1965_, sizeof(void*)*3 + 4);
v_maxRecDepth_1975_ = lean_ctor_get(v_toCold_1968_, 3);
v___x_1976_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps___closed__0));
v___x_2015_ = lean_unsigned_to_nat(0u);
v___x_2016_ = lean_nat_dec_eq(v_maxRecDepth_1975_, v___x_2015_);
if (v___x_2016_ == 0)
{
uint8_t v___x_2017_; 
v___x_2017_ = lean_nat_dec_eq(v_currRecDepth_1969_, v_maxRecDepth_1975_);
if (v___x_2017_ == 0)
{
goto v___jp_1977_;
}
else
{
lean_object* v___x_2018_; 
lean_dec_ref(v_e_1958_);
lean_dec(v_guard_x3f_1957_);
lean_dec_ref(v_w_1956_);
lean_inc(v_ref_1970_);
v___x_2018_ = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg(v_ref_1970_);
return v___x_2018_;
}
}
else
{
goto v___jp_1977_;
}
v___jp_1977_:
{
lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; 
v___x_1978_ = lean_unsigned_to_nat(1u);
v___x_1979_ = lean_nat_add(v_currRecDepth_1969_, v___x_1978_);
lean_inc(v_ref_1970_);
lean_inc_ref(v_toCold_1968_);
v___x_1980_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1980_, 0, v_toCold_1968_);
lean_ctor_set(v___x_1980_, 1, v___x_1979_);
lean_ctor_set(v___x_1980_, 2, v_ref_1970_);
lean_ctor_set_uint16(v___x_1980_, sizeof(void*)*3, v_optionFlags_1971_);
lean_ctor_set_uint8(v___x_1980_, sizeof(void*)*3 + 2, v_suppressElabErrors_1972_);
lean_ctor_set_uint8(v___x_1980_, sizeof(void*)*3 + 3, v_checkDeprecated_1973_);
lean_ctor_set_uint8(v___x_1980_, sizeof(void*)*3 + 4, v_isRecordingDeps_1974_);
v___x_1981_ = l_Lean_Core_checkSystem(v___x_1976_, v___x_1980_, v_a_1966_);
if (lean_obj_tag(v___x_1981_) == 0)
{
lean_object* v_pre_1982_; lean_object* v___x_1983_; 
lean_dec_ref_known(v___x_1981_, 1);
v_pre_1982_ = lean_ctor_get(v_w_1956_, 0);
lean_inc_ref(v_pre_1982_);
lean_inc(v_a_1966_);
lean_inc_ref(v___x_1980_);
lean_inc(v_a_1964_);
lean_inc_ref(v_a_1963_);
lean_inc(v_a_1962_);
lean_inc_ref(v_a_1961_);
lean_inc(v_a_1960_);
lean_inc_ref(v_e_1958_);
lean_inc(v_guard_x3f_1957_);
v___x_1983_ = lean_apply_10(v_pre_1982_, v_guard_x3f_1957_, v_e_1958_, v_a_1960_, v_a_1961_, v_a_1962_, v_a_1963_, v_a_1964_, v___x_1980_, v_a_1966_, lean_box(0));
if (lean_obj_tag(v___x_1983_) == 0)
{
lean_object* v_a_1984_; lean_object* v___x_1986_; uint8_t v_isShared_1987_; uint8_t v_isSharedCheck_1998_; 
v_a_1984_ = lean_ctor_get(v___x_1983_, 0);
v_isSharedCheck_1998_ = !lean_is_exclusive(v___x_1983_);
if (v_isSharedCheck_1998_ == 0)
{
v___x_1986_ = v___x_1983_;
v_isShared_1987_ = v_isSharedCheck_1998_;
goto v_resetjp_1985_;
}
else
{
lean_inc(v_a_1984_);
lean_dec(v___x_1983_);
v___x_1986_ = lean_box(0);
v_isShared_1987_ = v_isSharedCheck_1998_;
goto v_resetjp_1985_;
}
v_resetjp_1985_:
{
switch(lean_obj_tag(v_a_1984_))
{
case 0:
{
lean_object* v_e_1988_; lean_object* v___x_1990_; 
lean_dec_ref_known(v___x_1980_, 3);
lean_dec_ref(v_e_1958_);
lean_dec(v_guard_x3f_1957_);
lean_dec_ref(v_w_1956_);
v_e_1988_ = lean_ctor_get(v_a_1984_, 0);
lean_inc_ref(v_e_1988_);
lean_dec_ref_known(v_a_1984_, 1);
if (v_isShared_1987_ == 0)
{
lean_ctor_set(v___x_1986_, 0, v_e_1988_);
v___x_1990_ = v___x_1986_;
goto v_reusejp_1989_;
}
else
{
lean_object* v_reuseFailAlloc_1991_; 
v_reuseFailAlloc_1991_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1991_, 0, v_e_1988_);
v___x_1990_ = v_reuseFailAlloc_1991_;
goto v_reusejp_1989_;
}
v_reusejp_1989_:
{
return v___x_1990_;
}
}
case 1:
{
lean_object* v_e_1992_; lean_object* v___x_1993_; 
lean_del_object(v___x_1986_);
lean_dec_ref(v_e_1958_);
v_e_1992_ = lean_ctor_get(v_a_1984_, 0);
lean_inc_ref(v_e_1992_);
lean_dec_ref_known(v_a_1984_, 1);
v___x_1993_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1956_, v_guard_x3f_1957_, v_e_1992_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_, v_a_1963_, v_a_1964_, v___x_1980_, v_a_1966_);
lean_dec_ref_known(v___x_1980_, 3);
return v___x_1993_;
}
default: 
{
lean_object* v_e_x3f_1994_; 
lean_del_object(v___x_1986_);
v_e_x3f_1994_ = lean_ctor_get(v_a_1984_, 0);
lean_inc(v_e_x3f_1994_);
lean_dec_ref_known(v_a_1984_, 1);
if (lean_obj_tag(v_e_x3f_1994_) == 0)
{
lean_object* v___x_1995_; 
v___x_1995_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren(v_w_1956_, v_guard_x3f_1957_, v_e_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_, v_a_1963_, v_a_1964_, v___x_1980_, v_a_1966_);
lean_dec_ref_known(v___x_1980_, 3);
return v___x_1995_;
}
else
{
lean_object* v_val_1996_; lean_object* v___x_1997_; 
lean_dec_ref(v_e_1958_);
v_val_1996_ = lean_ctor_get(v_e_x3f_1994_, 0);
lean_inc(v_val_1996_);
lean_dec_ref_known(v_e_x3f_1994_, 1);
v___x_1997_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren(v_w_1956_, v_guard_x3f_1957_, v_val_1996_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_, v_a_1963_, v_a_1964_, v___x_1980_, v_a_1966_);
lean_dec_ref_known(v___x_1980_, 3);
return v___x_1997_;
}
}
}
}
}
else
{
lean_object* v_a_1999_; lean_object* v___x_2001_; uint8_t v_isShared_2002_; uint8_t v_isSharedCheck_2006_; 
lean_dec_ref_known(v___x_1980_, 3);
lean_dec_ref(v_e_1958_);
lean_dec(v_guard_x3f_1957_);
lean_dec_ref(v_w_1956_);
v_a_1999_ = lean_ctor_get(v___x_1983_, 0);
v_isSharedCheck_2006_ = !lean_is_exclusive(v___x_1983_);
if (v_isSharedCheck_2006_ == 0)
{
v___x_2001_ = v___x_1983_;
v_isShared_2002_ = v_isSharedCheck_2006_;
goto v_resetjp_2000_;
}
else
{
lean_inc(v_a_1999_);
lean_dec(v___x_1983_);
v___x_2001_ = lean_box(0);
v_isShared_2002_ = v_isSharedCheck_2006_;
goto v_resetjp_2000_;
}
v_resetjp_2000_:
{
lean_object* v___x_2004_; 
if (v_isShared_2002_ == 0)
{
v___x_2004_ = v___x_2001_;
goto v_reusejp_2003_;
}
else
{
lean_object* v_reuseFailAlloc_2005_; 
v_reuseFailAlloc_2005_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2005_, 0, v_a_1999_);
v___x_2004_ = v_reuseFailAlloc_2005_;
goto v_reusejp_2003_;
}
v_reusejp_2003_:
{
return v___x_2004_;
}
}
}
}
else
{
lean_object* v_a_2007_; lean_object* v___x_2009_; uint8_t v_isShared_2010_; uint8_t v_isSharedCheck_2014_; 
lean_dec_ref_known(v___x_1980_, 3);
lean_dec_ref(v_e_1958_);
lean_dec(v_guard_x3f_1957_);
lean_dec_ref(v_w_1956_);
v_a_2007_ = lean_ctor_get(v___x_1981_, 0);
v_isSharedCheck_2014_ = !lean_is_exclusive(v___x_1981_);
if (v_isSharedCheck_2014_ == 0)
{
v___x_2009_ = v___x_1981_;
v_isShared_2010_ = v_isSharedCheck_2014_;
goto v_resetjp_2008_;
}
else
{
lean_inc(v_a_2007_);
lean_dec(v___x_1981_);
v___x_2009_ = lean_box(0);
v_isShared_2010_ = v_isSharedCheck_2014_;
goto v_resetjp_2008_;
}
v_resetjp_2008_:
{
lean_object* v___x_2012_; 
if (v_isShared_2010_ == 0)
{
v___x_2012_ = v___x_2009_;
goto v_reusejp_2011_;
}
else
{
lean_object* v_reuseFailAlloc_2013_; 
v_reuseFailAlloc_2013_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2013_, 0, v_a_2007_);
v___x_2012_ = v_reuseFailAlloc_2013_;
goto v_reusejp_2011_;
}
v_reusejp_2011_:
{
return v___x_2012_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(lean_object* v_w_2019_, lean_object* v_guard_x3f_2020_, lean_object* v_e_2021_, lean_object* v_a_2022_, lean_object* v_a_2023_, lean_object* v_a_2024_, lean_object* v_a_2025_, lean_object* v_a_2026_, lean_object* v_a_2027_, lean_object* v_a_2028_, lean_object* v_a_2029_){
_start:
{
if (lean_obj_tag(v_guard_x3f_2020_) == 1)
{
lean_object* v_val_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; 
v_val_2031_ = lean_ctor_get(v_guard_x3f_2020_, 0);
v___x_2032_ = lean_box(0);
lean_inc_ref(v_e_2021_);
lean_inc_ref(v_w_2019_);
v___x_2033_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_2019_, v___x_2032_, v_e_2021_, v_a_2022_, v_a_2023_, v_a_2024_, v_a_2025_, v_a_2026_, v_a_2027_, v_a_2028_, v_a_2029_);
if (lean_obj_tag(v___x_2033_) == 0)
{
lean_object* v_a_2034_; lean_object* v___x_2036_; uint8_t v_isShared_2037_; uint8_t v_isSharedCheck_2060_; 
v_a_2034_ = lean_ctor_get(v___x_2033_, 0);
v_isSharedCheck_2060_ = !lean_is_exclusive(v___x_2033_);
if (v_isSharedCheck_2060_ == 0)
{
v___x_2036_ = v___x_2033_;
v_isShared_2037_ = v_isSharedCheck_2060_;
goto v_resetjp_2035_;
}
else
{
lean_inc(v_a_2034_);
lean_dec(v___x_2033_);
v___x_2036_ = lean_box(0);
v_isShared_2037_ = v_isSharedCheck_2060_;
goto v_resetjp_2035_;
}
v_resetjp_2035_:
{
uint8_t v___x_2038_; 
v___x_2038_ = lean_expr_eqv(v_a_2034_, v_e_2021_);
if (v___x_2038_ == 0)
{
lean_object* v___x_2039_; 
lean_del_object(v___x_2036_);
lean_inc(v_val_2031_);
lean_inc(v_a_2029_);
lean_inc_ref(v_a_2028_);
lean_inc(v_a_2027_);
lean_inc_ref(v_a_2026_);
lean_inc(v_a_2034_);
v___x_2039_ = lean_apply_6(v_val_2031_, v_a_2034_, v_a_2026_, v_a_2027_, v_a_2028_, v_a_2029_, lean_box(0));
if (lean_obj_tag(v___x_2039_) == 0)
{
lean_object* v_a_2040_; lean_object* v___x_2042_; uint8_t v_isShared_2043_; uint8_t v_isSharedCheck_2048_; 
v_a_2040_ = lean_ctor_get(v___x_2039_, 0);
v_isSharedCheck_2048_ = !lean_is_exclusive(v___x_2039_);
if (v_isSharedCheck_2048_ == 0)
{
v___x_2042_ = v___x_2039_;
v_isShared_2043_ = v_isSharedCheck_2048_;
goto v_resetjp_2041_;
}
else
{
lean_inc(v_a_2040_);
lean_dec(v___x_2039_);
v___x_2042_ = lean_box(0);
v_isShared_2043_ = v_isSharedCheck_2048_;
goto v_resetjp_2041_;
}
v_resetjp_2041_:
{
if (lean_obj_tag(v_a_2040_) == 0)
{
lean_object* v___x_2045_; 
lean_dec_ref_known(v_guard_x3f_2020_, 1);
lean_dec_ref(v_e_2021_);
lean_dec_ref(v_w_2019_);
if (v_isShared_2043_ == 0)
{
lean_ctor_set(v___x_2042_, 0, v_a_2034_);
v___x_2045_ = v___x_2042_;
goto v_reusejp_2044_;
}
else
{
lean_object* v_reuseFailAlloc_2046_; 
v_reuseFailAlloc_2046_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2046_, 0, v_a_2034_);
v___x_2045_ = v_reuseFailAlloc_2046_;
goto v_reusejp_2044_;
}
v_reusejp_2044_:
{
return v___x_2045_;
}
}
else
{
lean_object* v___x_2047_; 
lean_dec_ref_known(v_a_2040_, 1);
lean_del_object(v___x_2042_);
lean_dec(v_a_2034_);
v___x_2047_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps(v_w_2019_, v_guard_x3f_2020_, v_e_2021_, v_a_2022_, v_a_2023_, v_a_2024_, v_a_2025_, v_a_2026_, v_a_2027_, v_a_2028_, v_a_2029_);
return v___x_2047_;
}
}
}
else
{
lean_object* v_a_2049_; lean_object* v___x_2051_; uint8_t v_isShared_2052_; uint8_t v_isSharedCheck_2056_; 
lean_dec(v_a_2034_);
lean_dec_ref_known(v_guard_x3f_2020_, 1);
lean_dec_ref(v_e_2021_);
lean_dec_ref(v_w_2019_);
v_a_2049_ = lean_ctor_get(v___x_2039_, 0);
v_isSharedCheck_2056_ = !lean_is_exclusive(v___x_2039_);
if (v_isSharedCheck_2056_ == 0)
{
v___x_2051_ = v___x_2039_;
v_isShared_2052_ = v_isSharedCheck_2056_;
goto v_resetjp_2050_;
}
else
{
lean_inc(v_a_2049_);
lean_dec(v___x_2039_);
v___x_2051_ = lean_box(0);
v_isShared_2052_ = v_isSharedCheck_2056_;
goto v_resetjp_2050_;
}
v_resetjp_2050_:
{
lean_object* v___x_2054_; 
if (v_isShared_2052_ == 0)
{
v___x_2054_ = v___x_2051_;
goto v_reusejp_2053_;
}
else
{
lean_object* v_reuseFailAlloc_2055_; 
v_reuseFailAlloc_2055_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2055_, 0, v_a_2049_);
v___x_2054_ = v_reuseFailAlloc_2055_;
goto v_reusejp_2053_;
}
v_reusejp_2053_:
{
return v___x_2054_;
}
}
}
}
else
{
lean_object* v___x_2058_; 
lean_dec(v_a_2034_);
lean_dec_ref_known(v_guard_x3f_2020_, 1);
lean_dec_ref(v_w_2019_);
if (v_isShared_2037_ == 0)
{
lean_ctor_set(v___x_2036_, 0, v_e_2021_);
v___x_2058_ = v___x_2036_;
goto v_reusejp_2057_;
}
else
{
lean_object* v_reuseFailAlloc_2059_; 
v_reuseFailAlloc_2059_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2059_, 0, v_e_2021_);
v___x_2058_ = v_reuseFailAlloc_2059_;
goto v_reusejp_2057_;
}
v_reusejp_2057_:
{
return v___x_2058_;
}
}
}
}
else
{
lean_dec_ref_known(v_guard_x3f_2020_, 1);
lean_dec_ref(v_e_2021_);
lean_dec_ref(v_w_2019_);
return v___x_2033_;
}
}
else
{
lean_object* v___x_2061_; lean_object* v___x_2062_; 
lean_dec(v_guard_x3f_2020_);
v___x_2061_ = lean_st_ref_get(v_a_2022_);
v___x_2062_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0___redArg(v___x_2061_, v_e_2021_);
lean_dec(v___x_2061_);
if (lean_obj_tag(v___x_2062_) == 0)
{
lean_object* v___x_2063_; lean_object* v___x_2064_; 
v___x_2063_ = lean_box(0);
lean_inc_ref(v_e_2021_);
v___x_2064_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps(v_w_2019_, v___x_2063_, v_e_2021_, v_a_2022_, v_a_2023_, v_a_2024_, v_a_2025_, v_a_2026_, v_a_2027_, v_a_2028_, v_a_2029_);
if (lean_obj_tag(v___x_2064_) == 0)
{
lean_object* v_a_2065_; lean_object* v___x_2067_; uint8_t v_isShared_2068_; uint8_t v_isSharedCheck_2075_; 
v_a_2065_ = lean_ctor_get(v___x_2064_, 0);
v_isSharedCheck_2075_ = !lean_is_exclusive(v___x_2064_);
if (v_isSharedCheck_2075_ == 0)
{
v___x_2067_ = v___x_2064_;
v_isShared_2068_ = v_isSharedCheck_2075_;
goto v_resetjp_2066_;
}
else
{
lean_inc(v_a_2065_);
lean_dec(v___x_2064_);
v___x_2067_ = lean_box(0);
v_isShared_2068_ = v_isSharedCheck_2075_;
goto v_resetjp_2066_;
}
v_resetjp_2066_:
{
lean_object* v___x_2069_; lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v___x_2073_; 
v___x_2069_ = lean_st_ref_take(v_a_2022_);
lean_inc(v_a_2065_);
v___x_2070_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1___redArg(v___x_2069_, v_e_2021_, v_a_2065_);
v___x_2071_ = lean_st_ref_put(v_a_2022_, v___x_2070_);
if (v_isShared_2068_ == 0)
{
v___x_2073_ = v___x_2067_;
goto v_reusejp_2072_;
}
else
{
lean_object* v_reuseFailAlloc_2074_; 
v_reuseFailAlloc_2074_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2074_, 0, v_a_2065_);
v___x_2073_ = v_reuseFailAlloc_2074_;
goto v_reusejp_2072_;
}
v_reusejp_2072_:
{
return v___x_2073_;
}
}
}
else
{
lean_dec_ref(v_e_2021_);
return v___x_2064_;
}
}
else
{
lean_object* v_val_2076_; lean_object* v___x_2078_; uint8_t v_isShared_2079_; uint8_t v_isSharedCheck_2083_; 
lean_dec_ref(v_e_2021_);
lean_dec_ref(v_w_2019_);
v_val_2076_ = lean_ctor_get(v___x_2062_, 0);
v_isSharedCheck_2083_ = !lean_is_exclusive(v___x_2062_);
if (v_isSharedCheck_2083_ == 0)
{
v___x_2078_ = v___x_2062_;
v_isShared_2079_ = v_isSharedCheck_2083_;
goto v_resetjp_2077_;
}
else
{
lean_inc(v_val_2076_);
lean_dec(v___x_2062_);
v___x_2078_ = lean_box(0);
v_isShared_2079_ = v_isSharedCheck_2083_;
goto v_resetjp_2077_;
}
v_resetjp_2077_:
{
lean_object* v___x_2081_; 
if (v_isShared_2079_ == 0)
{
lean_ctor_set_tag(v___x_2078_, 0);
v___x_2081_ = v___x_2078_;
goto v_reusejp_2080_;
}
else
{
lean_object* v_reuseFailAlloc_2082_; 
v_reuseFailAlloc_2082_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2082_, 0, v_val_2076_);
v___x_2081_ = v_reuseFailAlloc_2082_;
goto v_reusejp_2080_;
}
v_reusejp_2080_:
{
return v___x_2081_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall(lean_object* v_w_2084_, lean_object* v_guard_x3f_2085_, lean_object* v_fvars_2086_, lean_object* v_e_2087_, lean_object* v_a_2088_, lean_object* v_a_2089_, lean_object* v_a_2090_, lean_object* v_a_2091_, lean_object* v_a_2092_, lean_object* v_a_2093_, lean_object* v_a_2094_, lean_object* v_a_2095_){
_start:
{
if (lean_obj_tag(v_e_2087_) == 7)
{
lean_object* v_binderName_2097_; lean_object* v_binderType_2098_; lean_object* v_body_2099_; uint8_t v_binderInfo_2100_; lean_object* v_localInstances_2101_; lean_object* v_eInst_2102_; lean_object* v___f_2103_; lean_object* v_dGuard_x3f_2104_; lean_object* v___x_2105_; lean_object* v___f_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; 
v_binderName_2097_ = lean_ctor_get(v_e_2087_, 0);
lean_inc(v_binderName_2097_);
v_binderType_2098_ = lean_ctor_get(v_e_2087_, 1);
lean_inc_ref(v_binderType_2098_);
v_body_2099_ = lean_ctor_get(v_e_2087_, 2);
lean_inc_ref(v_body_2099_);
v_binderInfo_2100_ = lean_ctor_get_uint8(v_e_2087_, sizeof(void*)*3 + 8);
v_localInstances_2101_ = lean_ctor_get(v_a_2092_, 3);
v_eInst_2102_ = lean_expr_instantiate_rev(v_e_2087_, v_fvars_2086_);
lean_dec_ref_known(v_e_2087_, 3);
lean_inc_ref_n(v_fvars_2086_, 2);
v___f_2103_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___boxed), 8, 2);
lean_closure_set(v___f_2103_, 0, v_fvars_2086_);
lean_closure_set(v___f_2103_, 1, v_eInst_2102_);
lean_inc(v_guard_x3f_2085_);
v_dGuard_x3f_2104_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_2085_, v___f_2103_);
v___x_2105_ = lean_array_get_size(v_localInstances_2101_);
lean_inc_ref(v_w_2084_);
v___f_2106_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__1___boxed), 15, 5);
lean_closure_set(v___f_2106_, 0, v_fvars_2086_);
lean_closure_set(v___f_2106_, 1, v_w_2084_);
lean_closure_set(v___f_2106_, 2, v_guard_x3f_2085_);
lean_closure_set(v___f_2106_, 3, v_body_2099_);
lean_closure_set(v___f_2106_, 4, v___x_2105_);
v___x_2107_ = lean_expr_instantiate_rev(v_binderType_2098_, v_fvars_2086_);
lean_dec_ref(v_fvars_2086_);
lean_dec_ref(v_binderType_2098_);
v___x_2108_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_2084_, v_dGuard_x3f_2104_, v___x_2107_, v_a_2088_, v_a_2089_, v_a_2090_, v_a_2091_, v_a_2092_, v_a_2093_, v_a_2094_, v_a_2095_);
if (lean_obj_tag(v___x_2108_) == 0)
{
lean_object* v_a_2109_; uint8_t v___x_2110_; lean_object* v___x_2111_; 
v_a_2109_ = lean_ctor_get(v___x_2108_, 0);
lean_inc(v_a_2109_);
lean_dec_ref_known(v___x_2108_, 1);
v___x_2110_ = 0;
v___x_2111_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17___redArg(v_binderName_2097_, v_binderInfo_2100_, v_a_2109_, v___f_2106_, v___x_2110_, v_a_2088_, v_a_2089_, v_a_2090_, v_a_2091_, v_a_2092_, v_a_2093_, v_a_2094_, v_a_2095_);
return v___x_2111_;
}
else
{
lean_dec_ref(v___f_2106_);
lean_dec(v_binderName_2097_);
return v___x_2108_;
}
}
else
{
lean_object* v_rebuild_2112_; lean_object* v___x_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; 
lean_inc_ref(v_fvars_2086_);
lean_inc_ref_n(v_w_2084_, 2);
v_rebuild_2112_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__2___boxed), 8, 2);
lean_closure_set(v_rebuild_2112_, 0, v_w_2084_);
lean_closure_set(v_rebuild_2112_, 1, v_fvars_2086_);
lean_inc(v_guard_x3f_2085_);
v___x_2113_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_2085_, v_rebuild_2112_);
v___x_2114_ = lean_expr_instantiate_rev(v_e_2087_, v_fvars_2086_);
lean_dec_ref(v_e_2087_);
v___x_2115_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_2084_, v___x_2113_, v___x_2114_, v_a_2088_, v_a_2089_, v_a_2090_, v_a_2091_, v_a_2092_, v_a_2093_, v_a_2094_, v_a_2095_);
if (lean_obj_tag(v___x_2115_) == 0)
{
lean_object* v_a_2116_; lean_object* v___x_2117_; 
v_a_2116_ = lean_ctor_get(v___x_2115_, 0);
lean_inc(v_a_2116_);
lean_dec_ref_known(v___x_2115_, 1);
v___x_2117_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__2(v_w_2084_, v_fvars_2086_, v_a_2116_, v_a_2092_, v_a_2093_, v_a_2094_, v_a_2095_);
lean_dec_ref(v_fvars_2086_);
if (lean_obj_tag(v___x_2117_) == 0)
{
lean_object* v_a_2118_; lean_object* v___x_2119_; 
v_a_2118_ = lean_ctor_get(v___x_2117_, 0);
lean_inc(v_a_2118_);
lean_dec_ref_known(v___x_2117_, 1);
v___x_2119_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_2084_, v_guard_x3f_2085_, v_a_2118_, v_a_2088_, v_a_2089_, v_a_2090_, v_a_2091_, v_a_2092_, v_a_2093_, v_a_2094_, v_a_2095_);
return v___x_2119_;
}
else
{
lean_dec(v_guard_x3f_2085_);
lean_dec_ref(v_w_2084_);
return v___x_2117_;
}
}
else
{
lean_dec_ref(v_fvars_2086_);
lean_dec(v_guard_x3f_2085_);
lean_dec_ref(v_w_2084_);
return v___x_2115_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___boxed(lean_object* v_w_2120_, lean_object* v_guard_x3f_2121_, lean_object* v_fvars_2122_, lean_object* v_e_2123_, lean_object* v_a_2124_, lean_object* v_a_2125_, lean_object* v_a_2126_, lean_object* v_a_2127_, lean_object* v_a_2128_, lean_object* v_a_2129_, lean_object* v_a_2130_, lean_object* v_a_2131_, lean_object* v_a_2132_){
_start:
{
lean_object* v_res_2133_; 
v_res_2133_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall(v_w_2120_, v_guard_x3f_2121_, v_fvars_2122_, v_e_2123_, v_a_2124_, v_a_2125_, v_a_2126_, v_a_2127_, v_a_2128_, v_a_2129_, v_a_2130_, v_a_2131_);
lean_dec(v_a_2131_);
lean_dec_ref(v_a_2130_);
lean_dec(v_a_2129_);
lean_dec_ref(v_a_2128_);
lean_dec(v_a_2127_);
lean_dec_ref(v_a_2126_);
lean_dec(v_a_2125_);
lean_dec(v_a_2124_);
return v_res_2133_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__1(lean_object* v_fvars_2134_, lean_object* v_w_2135_, lean_object* v_guard_x3f_2136_, lean_object* v_body_2137_, lean_object* v___x_2138_, lean_object* v_x_2139_, lean_object* v___y_2140_, lean_object* v___y_2141_, lean_object* v___y_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_){
_start:
{
lean_object* v___x_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; 
v___x_2149_ = lean_array_push(v_fvars_2134_, v_x_2139_);
v___x_2150_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___boxed), 13, 4);
lean_closure_set(v___x_2150_, 0, v_w_2135_);
lean_closure_set(v___x_2150_, 1, v_guard_x3f_2136_);
lean_closure_set(v___x_2150_, 2, v___x_2149_);
lean_closure_set(v___x_2150_, 3, v_body_2137_);
v___x_2151_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg(v___x_2138_, v___x_2150_, v___y_2140_, v___y_2141_, v___y_2142_, v___y_2143_, v___y_2144_, v___y_2145_, v___y_2146_, v___y_2147_);
return v___x_2151_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded___boxed(lean_object* v_w_2152_, lean_object* v_guard_x3f_2153_, lean_object* v_f_2154_, lean_object* v_args_2155_, lean_object* v_a_2156_, lean_object* v_a_2157_, lean_object* v_a_2158_, lean_object* v_a_2159_, lean_object* v_a_2160_, lean_object* v_a_2161_, lean_object* v_a_2162_, lean_object* v_a_2163_, lean_object* v_a_2164_){
_start:
{
lean_object* v_res_2165_; 
v_res_2165_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded(v_w_2152_, v_guard_x3f_2153_, v_f_2154_, v_args_2155_, v_a_2156_, v_a_2157_, v_a_2158_, v_a_2159_, v_a_2160_, v_a_2161_, v_a_2162_, v_a_2163_);
lean_dec(v_a_2163_);
lean_dec_ref(v_a_2162_);
lean_dec(v_a_2161_);
lean_dec_ref(v_a_2160_);
lean_dec(v_a_2159_);
lean_dec_ref(v_a_2158_);
lean_dec(v_a_2157_);
lean_dec(v_a_2156_);
return v_res_2165_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost___boxed(lean_object* v_w_2166_, lean_object* v_guard_x3f_2167_, lean_object* v_e_2168_, lean_object* v_a_2169_, lean_object* v_a_2170_, lean_object* v_a_2171_, lean_object* v_a_2172_, lean_object* v_a_2173_, lean_object* v_a_2174_, lean_object* v_a_2175_, lean_object* v_a_2176_, lean_object* v_a_2177_){
_start:
{
lean_object* v_res_2178_; 
v_res_2178_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_2166_, v_guard_x3f_2167_, v_e_2168_, v_a_2169_, v_a_2170_, v_a_2171_, v_a_2172_, v_a_2173_, v_a_2174_, v_a_2175_, v_a_2176_);
lean_dec(v_a_2176_);
lean_dec_ref(v_a_2175_);
lean_dec(v_a_2174_);
lean_dec_ref(v_a_2173_);
lean_dec(v_a_2172_);
lean_dec_ref(v_a_2171_);
lean_dec(v_a_2170_);
lean_dec(v_a_2169_);
return v_res_2178_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps___boxed(lean_object* v_w_2179_, lean_object* v_guard_x3f_2180_, lean_object* v_e_2181_, lean_object* v_a_2182_, lean_object* v_a_2183_, lean_object* v_a_2184_, lean_object* v_a_2185_, lean_object* v_a_2186_, lean_object* v_a_2187_, lean_object* v_a_2188_, lean_object* v_a_2189_, lean_object* v_a_2190_){
_start:
{
lean_object* v_res_2191_; 
v_res_2191_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps(v_w_2179_, v_guard_x3f_2180_, v_e_2181_, v_a_2182_, v_a_2183_, v_a_2184_, v_a_2185_, v_a_2186_, v_a_2187_, v_a_2188_, v_a_2189_);
lean_dec(v_a_2189_);
lean_dec_ref(v_a_2188_);
lean_dec(v_a_2187_);
lean_dec_ref(v_a_2186_);
lean_dec(v_a_2185_);
lean_dec_ref(v_a_2184_);
lean_dec(v_a_2183_);
lean_dec(v_a_2182_);
return v_res_2191_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___redArg___boxed(lean_object** _args){
lean_object* v_guard_x3f_2192_ = _args[0];
lean_object* v_a_2193_ = _args[1];
lean_object* v_args_2194_ = _args[2];
lean_object* v_w_2195_ = _args[3];
lean_object* v_upperBound_2196_ = _args[4];
lean_object* v_infosNew_2197_ = _args[5];
lean_object* v_a_2198_ = _args[6];
lean_object* v_b_2199_ = _args[7];
lean_object* v___y_2200_ = _args[8];
lean_object* v___y_2201_ = _args[9];
lean_object* v___y_2202_ = _args[10];
lean_object* v___y_2203_ = _args[11];
lean_object* v___y_2204_ = _args[12];
lean_object* v___y_2205_ = _args[13];
lean_object* v___y_2206_ = _args[14];
lean_object* v___y_2207_ = _args[15];
lean_object* v___y_2208_ = _args[16];
_start:
{
lean_object* v_res_2209_; 
v_res_2209_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___redArg(v_guard_x3f_2192_, v_a_2193_, v_args_2194_, v_w_2195_, v_upperBound_2196_, v_infosNew_2197_, v_a_2198_, v_b_2199_, v___y_2200_, v___y_2201_, v___y_2202_, v___y_2203_, v___y_2204_, v___y_2205_, v___y_2206_, v___y_2207_);
lean_dec(v___y_2207_);
lean_dec_ref(v___y_2206_);
lean_dec(v___y_2205_);
lean_dec_ref(v___y_2204_);
lean_dec(v___y_2203_);
lean_dec_ref(v___y_2202_);
lean_dec(v___y_2201_);
lean_dec(v___y_2200_);
lean_dec_ref(v_infosNew_2197_);
lean_dec(v_upperBound_2196_);
lean_dec_ref(v_args_2194_);
return v_res_2209_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit___boxed(lean_object* v_w_2210_, lean_object* v_guard_x3f_2211_, lean_object* v_e_2212_, lean_object* v_a_2213_, lean_object* v_a_2214_, lean_object* v_a_2215_, lean_object* v_a_2216_, lean_object* v_a_2217_, lean_object* v_a_2218_, lean_object* v_a_2219_, lean_object* v_a_2220_, lean_object* v_a_2221_){
_start:
{
lean_object* v_res_2222_; 
v_res_2222_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_2210_, v_guard_x3f_2211_, v_e_2212_, v_a_2213_, v_a_2214_, v_a_2215_, v_a_2216_, v_a_2217_, v_a_2218_, v_a_2219_, v_a_2220_);
lean_dec(v_a_2220_);
lean_dec_ref(v_a_2219_);
lean_dec(v_a_2218_);
lean_dec_ref(v_a_2217_);
lean_dec(v_a_2216_);
lean_dec_ref(v_a_2215_);
lean_dec(v_a_2214_);
lean_dec(v_a_2213_);
return v_res_2222_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___boxed(lean_object* v_w_2223_, lean_object* v_guard_x3f_2224_, lean_object* v_e_2225_, lean_object* v_a_2226_, lean_object* v_a_2227_, lean_object* v_a_2228_, lean_object* v_a_2229_, lean_object* v_a_2230_, lean_object* v_a_2231_, lean_object* v_a_2232_, lean_object* v_a_2233_, lean_object* v_a_2234_){
_start:
{
lean_object* v_res_2235_; 
v_res_2235_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren(v_w_2223_, v_guard_x3f_2224_, v_e_2225_, v_a_2226_, v_a_2227_, v_a_2228_, v_a_2229_, v_a_2230_, v_a_2231_, v_a_2232_, v_a_2233_);
lean_dec(v_a_2233_);
lean_dec_ref(v_a_2232_);
lean_dec(v_a_2231_);
lean_dec_ref(v_a_2230_);
lean_dec(v_a_2229_);
lean_dec_ref(v_a_2228_);
lean_dec(v_a_2227_);
lean_dec(v_a_2226_);
return v_res_2235_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12___redArg___boxed(lean_object* v_guard_x3f_2236_, lean_object* v_a_2237_, lean_object* v_w_2238_, lean_object* v___x_2239_, lean_object* v_upperBound_2240_, lean_object* v_a_2241_, lean_object* v_b_2242_, lean_object* v___y_2243_, lean_object* v___y_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_){
_start:
{
lean_object* v_res_2252_; 
v_res_2252_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12___redArg(v_guard_x3f_2236_, v_a_2237_, v_w_2238_, v___x_2239_, v_upperBound_2240_, v_a_2241_, v_b_2242_, v___y_2243_, v___y_2244_, v___y_2245_, v___y_2246_, v___y_2247_, v___y_2248_, v___y_2249_, v___y_2250_);
lean_dec(v___y_2250_);
lean_dec_ref(v___y_2249_);
lean_dec(v___y_2248_);
lean_dec_ref(v___y_2247_);
lean_dec(v___y_2246_);
lean_dec_ref(v___y_2245_);
lean_dec(v___y_2244_);
lean_dec(v___y_2243_);
lean_dec(v_upperBound_2240_);
lean_dec_ref(v___x_2239_);
return v_res_2252_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___redArg___boxed(lean_object* v_guard_x3f_2253_, lean_object* v_w_2254_, lean_object* v_a_2255_, lean_object* v___y_2256_, lean_object* v___y_2257_, lean_object* v___y_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_, lean_object* v___y_2261_, lean_object* v___y_2262_, lean_object* v___y_2263_, lean_object* v___y_2264_){
_start:
{
lean_object* v_res_2265_; 
v_res_2265_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___redArg(v_guard_x3f_2253_, v_w_2254_, v_a_2255_, v___y_2256_, v___y_2257_, v___y_2258_, v___y_2259_, v___y_2260_, v___y_2261_, v___y_2262_, v___y_2263_);
lean_dec(v___y_2263_);
lean_dec_ref(v___y_2262_);
lean_dec(v___y_2261_);
lean_dec_ref(v___y_2260_);
lean_dec(v___y_2259_);
lean_dec_ref(v___y_2258_);
lean_dec(v___y_2257_);
lean_dec(v___y_2256_);
return v_res_2265_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp___boxed(lean_object* v_w_2266_, lean_object* v_guard_x3f_2267_, lean_object* v_e_2268_, lean_object* v_a_2269_, lean_object* v_a_2270_, lean_object* v_a_2271_, lean_object* v_a_2272_, lean_object* v_a_2273_, lean_object* v_a_2274_, lean_object* v_a_2275_, lean_object* v_a_2276_, lean_object* v_a_2277_){
_start:
{
lean_object* v_res_2278_; 
v_res_2278_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp(v_w_2266_, v_guard_x3f_2267_, v_e_2268_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_, v_a_2273_, v_a_2274_, v_a_2275_, v_a_2276_);
lean_dec(v_a_2276_);
lean_dec_ref(v_a_2275_);
lean_dec(v_a_2274_);
lean_dec_ref(v_a_2273_);
lean_dec(v_a_2272_);
lean_dec_ref(v_a_2271_);
lean_dec(v_a_2270_);
lean_dec(v_a_2269_);
lean_dec_ref(v_e_2268_);
return v_res_2278_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3(lean_object* v_00_u03b1_2279_, lean_object* v_ref_2280_, lean_object* v___y_2281_, lean_object* v___y_2282_, lean_object* v___y_2283_, lean_object* v___y_2284_, lean_object* v___y_2285_, lean_object* v___y_2286_, lean_object* v___y_2287_, lean_object* v___y_2288_){
_start:
{
lean_object* v___x_2290_; 
v___x_2290_ = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg(v_ref_2280_);
return v___x_2290_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___boxed(lean_object* v_00_u03b1_2291_, lean_object* v_ref_2292_, lean_object* v___y_2293_, lean_object* v___y_2294_, lean_object* v___y_2295_, lean_object* v___y_2296_, lean_object* v___y_2297_, lean_object* v___y_2298_, lean_object* v___y_2299_, lean_object* v___y_2300_, lean_object* v___y_2301_){
_start:
{
lean_object* v_res_2302_; 
v_res_2302_ = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3(v_00_u03b1_2291_, v_ref_2292_, v___y_2293_, v___y_2294_, v___y_2295_, v___y_2296_, v___y_2297_, v___y_2298_, v___y_2299_, v___y_2300_);
lean_dec(v___y_2300_);
lean_dec_ref(v___y_2299_);
lean_dec(v___y_2298_);
lean_dec_ref(v___y_2297_);
lean_dec(v___y_2296_);
lean_dec_ref(v___y_2295_);
lean_dec(v___y_2294_);
lean_dec(v___y_2293_);
return v_res_2302_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15(lean_object* v_00_u03b1_2303_, lean_object* v_name_2304_, lean_object* v_type_2305_, lean_object* v_val_2306_, lean_object* v_k_2307_, uint8_t v_nondep_2308_, uint8_t v_kind_2309_, lean_object* v___y_2310_, lean_object* v___y_2311_, lean_object* v___y_2312_, lean_object* v___y_2313_, lean_object* v___y_2314_, lean_object* v___y_2315_, lean_object* v___y_2316_, lean_object* v___y_2317_){
_start:
{
lean_object* v___x_2319_; 
v___x_2319_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg(v_name_2304_, v_type_2305_, v_val_2306_, v_k_2307_, v_nondep_2308_, v_kind_2309_, v___y_2310_, v___y_2311_, v___y_2312_, v___y_2313_, v___y_2314_, v___y_2315_, v___y_2316_, v___y_2317_);
return v___x_2319_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___boxed(lean_object* v_00_u03b1_2320_, lean_object* v_name_2321_, lean_object* v_type_2322_, lean_object* v_val_2323_, lean_object* v_k_2324_, lean_object* v_nondep_2325_, lean_object* v_kind_2326_, lean_object* v___y_2327_, lean_object* v___y_2328_, lean_object* v___y_2329_, lean_object* v___y_2330_, lean_object* v___y_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_, lean_object* v___y_2334_, lean_object* v___y_2335_){
_start:
{
uint8_t v_nondep_boxed_2336_; uint8_t v_kind_boxed_2337_; lean_object* v_res_2338_; 
v_nondep_boxed_2336_ = lean_unbox(v_nondep_2325_);
v_kind_boxed_2337_ = lean_unbox(v_kind_2326_);
v_res_2338_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15(v_00_u03b1_2320_, v_name_2321_, v_type_2322_, v_val_2323_, v_k_2324_, v_nondep_boxed_2336_, v_kind_boxed_2337_, v___y_2327_, v___y_2328_, v___y_2329_, v___y_2330_, v___y_2331_, v___y_2332_, v___y_2333_, v___y_2334_);
lean_dec(v___y_2334_);
lean_dec_ref(v___y_2333_);
lean_dec(v___y_2332_);
lean_dec_ref(v___y_2331_);
lean_dec(v___y_2330_);
lean_dec_ref(v___y_2329_);
lean_dec(v___y_2328_);
lean_dec(v___y_2327_);
return v_res_2338_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17(lean_object* v_00_u03b1_2339_, lean_object* v_name_2340_, uint8_t v_bi_2341_, lean_object* v_type_2342_, lean_object* v_k_2343_, uint8_t v_kind_2344_, lean_object* v___y_2345_, lean_object* v___y_2346_, lean_object* v___y_2347_, lean_object* v___y_2348_, lean_object* v___y_2349_, lean_object* v___y_2350_, lean_object* v___y_2351_, lean_object* v___y_2352_){
_start:
{
lean_object* v___x_2354_; 
v___x_2354_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17___redArg(v_name_2340_, v_bi_2341_, v_type_2342_, v_k_2343_, v_kind_2344_, v___y_2345_, v___y_2346_, v___y_2347_, v___y_2348_, v___y_2349_, v___y_2350_, v___y_2351_, v___y_2352_);
return v___x_2354_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17___boxed(lean_object* v_00_u03b1_2355_, lean_object* v_name_2356_, lean_object* v_bi_2357_, lean_object* v_type_2358_, lean_object* v_k_2359_, lean_object* v_kind_2360_, lean_object* v___y_2361_, lean_object* v___y_2362_, lean_object* v___y_2363_, lean_object* v___y_2364_, lean_object* v___y_2365_, lean_object* v___y_2366_, lean_object* v___y_2367_, lean_object* v___y_2368_, lean_object* v___y_2369_){
_start:
{
uint8_t v_bi_boxed_2370_; uint8_t v_kind_boxed_2371_; lean_object* v_res_2372_; 
v_bi_boxed_2370_ = lean_unbox(v_bi_2357_);
v_kind_boxed_2371_ = lean_unbox(v_kind_2360_);
v_res_2372_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17(v_00_u03b1_2355_, v_name_2356_, v_bi_boxed_2370_, v_type_2358_, v_k_2359_, v_kind_boxed_2371_, v___y_2361_, v___y_2362_, v___y_2363_, v___y_2364_, v___y_2365_, v___y_2366_, v___y_2367_, v___y_2368_);
lean_dec(v___y_2368_);
lean_dec_ref(v___y_2367_);
lean_dec(v___y_2366_);
lean_dec_ref(v___y_2365_);
lean_dec(v___y_2364_);
lean_dec_ref(v___y_2363_);
lean_dec(v___y_2362_);
lean_dec(v___y_2361_);
return v_res_2372_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0(lean_object* v_00_u03b2_2373_, lean_object* v_m_2374_, lean_object* v_a_2375_){
_start:
{
lean_object* v___x_2376_; 
v___x_2376_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0___redArg(v_m_2374_, v_a_2375_);
return v___x_2376_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0___boxed(lean_object* v_00_u03b2_2377_, lean_object* v_m_2378_, lean_object* v_a_2379_){
_start:
{
lean_object* v_res_2380_; 
v_res_2380_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0(v_00_u03b2_2377_, v_m_2378_, v_a_2379_);
lean_dec_ref(v_a_2379_);
lean_dec_ref(v_m_2378_);
return v_res_2380_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1(lean_object* v_00_u03b2_2381_, lean_object* v_m_2382_, lean_object* v_a_2383_, lean_object* v_b_2384_){
_start:
{
lean_object* v___x_2385_; 
v___x_2385_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1___redArg(v_m_2382_, v_a_2383_, v_b_2384_);
return v___x_2385_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9(lean_object* v_xs_2386_, lean_object* v_ys_2387_, lean_object* v_hsz_2388_, lean_object* v_x_2389_, lean_object* v_x_2390_){
_start:
{
uint8_t v___x_2391_; 
v___x_2391_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___redArg(v_xs_2386_, v_ys_2387_, v_x_2389_);
return v___x_2391_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___boxed(lean_object* v_xs_2392_, lean_object* v_ys_2393_, lean_object* v_hsz_2394_, lean_object* v_x_2395_, lean_object* v_x_2396_){
_start:
{
uint8_t v_res_2397_; lean_object* v_r_2398_; 
v_res_2397_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9(v_xs_2392_, v_ys_2393_, v_hsz_2394_, v_x_2395_, v_x_2396_);
lean_dec_ref(v_ys_2393_);
lean_dec_ref(v_xs_2392_);
v_r_2398_ = lean_box(v_res_2397_);
return v_r_2398_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10(lean_object* v_guard_x3f_2399_, lean_object* v_a_2400_, lean_object* v_args_2401_, lean_object* v_w_2402_, lean_object* v_upperBound_2403_, lean_object* v_infosNew_2404_, lean_object* v_inst_2405_, lean_object* v_R_2406_, lean_object* v_a_2407_, lean_object* v_b_2408_, lean_object* v_c_2409_, lean_object* v___y_2410_, lean_object* v___y_2411_, lean_object* v___y_2412_, lean_object* v___y_2413_, lean_object* v___y_2414_, lean_object* v___y_2415_, lean_object* v___y_2416_, lean_object* v___y_2417_){
_start:
{
lean_object* v___x_2419_; 
v___x_2419_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___redArg(v_guard_x3f_2399_, v_a_2400_, v_args_2401_, v_w_2402_, v_upperBound_2403_, v_infosNew_2404_, v_a_2407_, v_b_2408_, v___y_2410_, v___y_2411_, v___y_2412_, v___y_2413_, v___y_2414_, v___y_2415_, v___y_2416_, v___y_2417_);
return v___x_2419_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___boxed(lean_object** _args){
lean_object* v_guard_x3f_2420_ = _args[0];
lean_object* v_a_2421_ = _args[1];
lean_object* v_args_2422_ = _args[2];
lean_object* v_w_2423_ = _args[3];
lean_object* v_upperBound_2424_ = _args[4];
lean_object* v_infosNew_2425_ = _args[5];
lean_object* v_inst_2426_ = _args[6];
lean_object* v_R_2427_ = _args[7];
lean_object* v_a_2428_ = _args[8];
lean_object* v_b_2429_ = _args[9];
lean_object* v_c_2430_ = _args[10];
lean_object* v___y_2431_ = _args[11];
lean_object* v___y_2432_ = _args[12];
lean_object* v___y_2433_ = _args[13];
lean_object* v___y_2434_ = _args[14];
lean_object* v___y_2435_ = _args[15];
lean_object* v___y_2436_ = _args[16];
lean_object* v___y_2437_ = _args[17];
lean_object* v___y_2438_ = _args[18];
lean_object* v___y_2439_ = _args[19];
_start:
{
lean_object* v_res_2440_; 
v_res_2440_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10(v_guard_x3f_2420_, v_a_2421_, v_args_2422_, v_w_2423_, v_upperBound_2424_, v_infosNew_2425_, v_inst_2426_, v_R_2427_, v_a_2428_, v_b_2429_, v_c_2430_, v___y_2431_, v___y_2432_, v___y_2433_, v___y_2434_, v___y_2435_, v___y_2436_, v___y_2437_, v___y_2438_);
lean_dec(v___y_2438_);
lean_dec_ref(v___y_2437_);
lean_dec(v___y_2436_);
lean_dec_ref(v___y_2435_);
lean_dec(v___y_2434_);
lean_dec_ref(v___y_2433_);
lean_dec(v___y_2432_);
lean_dec(v___y_2431_);
lean_dec_ref(v_infosNew_2425_);
lean_dec(v_upperBound_2424_);
lean_dec_ref(v_args_2422_);
return v_res_2440_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12(lean_object* v_guard_x3f_2441_, lean_object* v_a_2442_, lean_object* v_w_2443_, lean_object* v___x_2444_, lean_object* v_upperBound_2445_, lean_object* v_inst_2446_, lean_object* v_R_2447_, lean_object* v_a_2448_, lean_object* v_b_2449_, lean_object* v_c_2450_, lean_object* v___y_2451_, lean_object* v___y_2452_, lean_object* v___y_2453_, lean_object* v___y_2454_, lean_object* v___y_2455_, lean_object* v___y_2456_, lean_object* v___y_2457_, lean_object* v___y_2458_){
_start:
{
lean_object* v___x_2460_; 
v___x_2460_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12___redArg(v_guard_x3f_2441_, v_a_2442_, v_w_2443_, v___x_2444_, v_upperBound_2445_, v_a_2448_, v_b_2449_, v___y_2451_, v___y_2452_, v___y_2453_, v___y_2454_, v___y_2455_, v___y_2456_, v___y_2457_, v___y_2458_);
return v___x_2460_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12___boxed(lean_object** _args){
lean_object* v_guard_x3f_2461_ = _args[0];
lean_object* v_a_2462_ = _args[1];
lean_object* v_w_2463_ = _args[2];
lean_object* v___x_2464_ = _args[3];
lean_object* v_upperBound_2465_ = _args[4];
lean_object* v_inst_2466_ = _args[5];
lean_object* v_R_2467_ = _args[6];
lean_object* v_a_2468_ = _args[7];
lean_object* v_b_2469_ = _args[8];
lean_object* v_c_2470_ = _args[9];
lean_object* v___y_2471_ = _args[10];
lean_object* v___y_2472_ = _args[11];
lean_object* v___y_2473_ = _args[12];
lean_object* v___y_2474_ = _args[13];
lean_object* v___y_2475_ = _args[14];
lean_object* v___y_2476_ = _args[15];
lean_object* v___y_2477_ = _args[16];
lean_object* v___y_2478_ = _args[17];
lean_object* v___y_2479_ = _args[18];
_start:
{
lean_object* v_res_2480_; 
v_res_2480_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12(v_guard_x3f_2461_, v_a_2462_, v_w_2463_, v___x_2464_, v_upperBound_2465_, v_inst_2466_, v_R_2467_, v_a_2468_, v_b_2469_, v_c_2470_, v___y_2471_, v___y_2472_, v___y_2473_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_, v___y_2478_);
lean_dec(v___y_2478_);
lean_dec_ref(v___y_2477_);
lean_dec(v___y_2476_);
lean_dec_ref(v___y_2475_);
lean_dec(v___y_2474_);
lean_dec_ref(v___y_2473_);
lean_dec(v___y_2472_);
lean_dec(v___y_2471_);
lean_dec(v_upperBound_2465_);
lean_dec_ref(v___x_2464_);
return v_res_2480_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13(lean_object* v_guard_x3f_2481_, lean_object* v_w_2482_, lean_object* v_inst_2483_, lean_object* v_a_2484_, lean_object* v___y_2485_, lean_object* v___y_2486_, lean_object* v___y_2487_, lean_object* v___y_2488_, lean_object* v___y_2489_, lean_object* v___y_2490_, lean_object* v___y_2491_, lean_object* v___y_2492_){
_start:
{
lean_object* v___x_2494_; 
v___x_2494_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___redArg(v_guard_x3f_2481_, v_w_2482_, v_a_2484_, v___y_2485_, v___y_2486_, v___y_2487_, v___y_2488_, v___y_2489_, v___y_2490_, v___y_2491_, v___y_2492_);
return v___x_2494_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___boxed(lean_object* v_guard_x3f_2495_, lean_object* v_w_2496_, lean_object* v_inst_2497_, lean_object* v_a_2498_, lean_object* v___y_2499_, lean_object* v___y_2500_, lean_object* v___y_2501_, lean_object* v___y_2502_, lean_object* v___y_2503_, lean_object* v___y_2504_, lean_object* v___y_2505_, lean_object* v___y_2506_, lean_object* v___y_2507_){
_start:
{
lean_object* v_res_2508_; 
v_res_2508_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13(v_guard_x3f_2495_, v_w_2496_, v_inst_2497_, v_a_2498_, v___y_2499_, v___y_2500_, v___y_2501_, v___y_2502_, v___y_2503_, v___y_2504_, v___y_2505_, v___y_2506_);
lean_dec(v___y_2506_);
lean_dec_ref(v___y_2505_);
lean_dec(v___y_2504_);
lean_dec_ref(v___y_2503_);
lean_dec(v___y_2502_);
lean_dec_ref(v___y_2501_);
lean_dec(v___y_2500_);
lean_dec(v___y_2499_);
return v_res_2508_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1(lean_object* v_00_u03b2_2509_, lean_object* v_a_2510_, lean_object* v_x_2511_){
_start:
{
lean_object* v___x_2512_; 
v___x_2512_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1___redArg(v_a_2510_, v_x_2511_);
return v___x_2512_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1___boxed(lean_object* v_00_u03b2_2513_, lean_object* v_a_2514_, lean_object* v_x_2515_){
_start:
{
lean_object* v_res_2516_; 
v_res_2516_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1(v_00_u03b2_2513_, v_a_2514_, v_x_2515_);
lean_dec(v_x_2515_);
lean_dec_ref(v_a_2514_);
return v_res_2516_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3(lean_object* v_00_u03b2_2517_, lean_object* v_a_2518_, lean_object* v_x_2519_){
_start:
{
uint8_t v___x_2520_; 
v___x_2520_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3___redArg(v_a_2518_, v_x_2519_);
return v___x_2520_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3___boxed(lean_object* v_00_u03b2_2521_, lean_object* v_a_2522_, lean_object* v_x_2523_){
_start:
{
uint8_t v_res_2524_; lean_object* v_r_2525_; 
v_res_2524_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3(v_00_u03b2_2521_, v_a_2522_, v_x_2523_);
lean_dec(v_x_2523_);
lean_dec_ref(v_a_2522_);
v_r_2525_ = lean_box(v_res_2524_);
return v_r_2525_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4(lean_object* v_00_u03b2_2526_, lean_object* v_data_2527_){
_start:
{
lean_object* v___x_2528_; 
v___x_2528_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4___redArg(v_data_2527_);
return v___x_2528_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__5(lean_object* v_00_u03b2_2529_, lean_object* v_a_2530_, lean_object* v_b_2531_, lean_object* v_x_2532_){
_start:
{
lean_object* v___x_2533_; 
v___x_2533_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__5___redArg(v_a_2530_, v_b_2531_, v_x_2532_);
return v___x_2533_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16(lean_object* v_00_u03b2_2534_, lean_object* v_i_2535_, lean_object* v_source_2536_, lean_object* v_target_2537_){
_start:
{
lean_object* v___x_2538_; 
v___x_2538_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16___redArg(v_i_2535_, v_source_2536_, v_target_2537_);
return v___x_2538_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16_spec__22(lean_object* v_00_u03b2_2539_, lean_object* v_x_2540_, lean_object* v_x_2541_){
_start:
{
lean_object* v___x_2542_; 
v___x_2542_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16_spec__22___redArg(v_x_2540_, v_x_2541_);
return v___x_2542_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_guardedTransformWithCache(lean_object* v_input_2543_, lean_object* v_cache_2544_, lean_object* v_pre_2545_, lean_object* v_post_2546_, lean_object* v_guard_x3f_2547_, uint8_t v_usedLetOnly_2548_, uint8_t v_skipInstances_2549_, lean_object* v_a_2550_, lean_object* v_a_2551_, lean_object* v_a_2552_, lean_object* v_a_2553_, lean_object* v_a_2554_, lean_object* v_a_2555_, lean_object* v_a_2556_){
_start:
{
lean_object* v___x_2558_; lean_object* v___x_2559_; lean_object* v___x_2560_; 
v___x_2558_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_2558_, 0, v_pre_2545_);
lean_ctor_set(v___x_2558_, 1, v_post_2546_);
lean_ctor_set_uint8(v___x_2558_, sizeof(void*)*2, v_usedLetOnly_2548_);
lean_ctor_set_uint8(v___x_2558_, sizeof(void*)*2 + 1, v_skipInstances_2549_);
v___x_2559_ = lean_st_mk_ref(v_cache_2544_);
v___x_2560_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v___x_2558_, v_guard_x3f_2547_, v_input_2543_, v___x_2559_, v_a_2550_, v_a_2551_, v_a_2552_, v_a_2553_, v_a_2554_, v_a_2555_, v_a_2556_);
if (lean_obj_tag(v___x_2560_) == 0)
{
lean_object* v_a_2561_; lean_object* v___x_2563_; uint8_t v_isShared_2564_; uint8_t v_isSharedCheck_2570_; 
v_a_2561_ = lean_ctor_get(v___x_2560_, 0);
v_isSharedCheck_2570_ = !lean_is_exclusive(v___x_2560_);
if (v_isSharedCheck_2570_ == 0)
{
v___x_2563_ = v___x_2560_;
v_isShared_2564_ = v_isSharedCheck_2570_;
goto v_resetjp_2562_;
}
else
{
lean_inc(v_a_2561_);
lean_dec(v___x_2560_);
v___x_2563_ = lean_box(0);
v_isShared_2564_ = v_isSharedCheck_2570_;
goto v_resetjp_2562_;
}
v_resetjp_2562_:
{
lean_object* v___x_2565_; lean_object* v___x_2566_; lean_object* v___x_2568_; 
v___x_2565_ = lean_st_ref_get(v___x_2559_);
lean_dec(v___x_2559_);
v___x_2566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2566_, 0, v_a_2561_);
lean_ctor_set(v___x_2566_, 1, v___x_2565_);
if (v_isShared_2564_ == 0)
{
lean_ctor_set(v___x_2563_, 0, v___x_2566_);
v___x_2568_ = v___x_2563_;
goto v_reusejp_2567_;
}
else
{
lean_object* v_reuseFailAlloc_2569_; 
v_reuseFailAlloc_2569_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2569_, 0, v___x_2566_);
v___x_2568_ = v_reuseFailAlloc_2569_;
goto v_reusejp_2567_;
}
v_reusejp_2567_:
{
return v___x_2568_;
}
}
}
else
{
lean_object* v_a_2571_; lean_object* v___x_2573_; uint8_t v_isShared_2574_; uint8_t v_isSharedCheck_2578_; 
lean_dec(v___x_2559_);
v_a_2571_ = lean_ctor_get(v___x_2560_, 0);
v_isSharedCheck_2578_ = !lean_is_exclusive(v___x_2560_);
if (v_isSharedCheck_2578_ == 0)
{
v___x_2573_ = v___x_2560_;
v_isShared_2574_ = v_isSharedCheck_2578_;
goto v_resetjp_2572_;
}
else
{
lean_inc(v_a_2571_);
lean_dec(v___x_2560_);
v___x_2573_ = lean_box(0);
v_isShared_2574_ = v_isSharedCheck_2578_;
goto v_resetjp_2572_;
}
v_resetjp_2572_:
{
lean_object* v___x_2576_; 
if (v_isShared_2574_ == 0)
{
v___x_2576_ = v___x_2573_;
goto v_reusejp_2575_;
}
else
{
lean_object* v_reuseFailAlloc_2577_; 
v_reuseFailAlloc_2577_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2577_, 0, v_a_2571_);
v___x_2576_ = v_reuseFailAlloc_2577_;
goto v_reusejp_2575_;
}
v_reusejp_2575_:
{
return v___x_2576_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_guardedTransformWithCache___boxed(lean_object* v_input_2579_, lean_object* v_cache_2580_, lean_object* v_pre_2581_, lean_object* v_post_2582_, lean_object* v_guard_x3f_2583_, lean_object* v_usedLetOnly_2584_, lean_object* v_skipInstances_2585_, lean_object* v_a_2586_, lean_object* v_a_2587_, lean_object* v_a_2588_, lean_object* v_a_2589_, lean_object* v_a_2590_, lean_object* v_a_2591_, lean_object* v_a_2592_, lean_object* v_a_2593_){
_start:
{
uint8_t v_usedLetOnly_boxed_2594_; uint8_t v_skipInstances_boxed_2595_; lean_object* v_res_2596_; 
v_usedLetOnly_boxed_2594_ = lean_unbox(v_usedLetOnly_2584_);
v_skipInstances_boxed_2595_ = lean_unbox(v_skipInstances_2585_);
v_res_2596_ = l_Lean_Meta_Simp_Guarded_guardedTransformWithCache(v_input_2579_, v_cache_2580_, v_pre_2581_, v_post_2582_, v_guard_x3f_2583_, v_usedLetOnly_boxed_2594_, v_skipInstances_boxed_2595_, v_a_2586_, v_a_2587_, v_a_2588_, v_a_2589_, v_a_2590_, v_a_2591_, v_a_2592_);
lean_dec(v_a_2592_);
lean_dec_ref(v_a_2591_);
lean_dec(v_a_2590_);
lean_dec_ref(v_a_2589_);
lean_dec(v_a_2588_);
lean_dec_ref(v_a_2587_);
lean_dec(v_a_2586_);
return v_res_2596_;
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
