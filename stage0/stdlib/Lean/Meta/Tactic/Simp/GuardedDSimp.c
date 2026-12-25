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
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* l_Lean_Meta_getFunInfoNArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Meta_Simp_Guarded_appGuard___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_bindingBody_x21(lean_object*);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_Simp_Guarded_subtermGuard(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint64_t l_Lean_ExprStructEq_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_ExprStructEq_beq(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_Simp_Guarded_couldHaveInstanceDeps(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_Meta_Simp_Guarded_couldBeInstanceParam(lean_object*);
lean_object* l_Lean_Meta_Simp_Guarded_checkInstanceArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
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
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16_spec__23___redArg(lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__8(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__11___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__11___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__16___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__16___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__16___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__16___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__18___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__18___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp___closed__0;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__14___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__18(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___boxed(lean_object**);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16_spec__23(lean_object*, lean_object*, lean_object*);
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
lean_object* v___y_196_; lean_object* v_snd_216_; lean_object* v___x_218_; uint8_t v_isShared_219_; uint8_t v_isSharedCheck_324_; 
v_snd_216_ = lean_ctor_get(v_a_186_, 1);
v_isSharedCheck_324_ = !lean_is_exclusive(v_a_186_);
if (v_isSharedCheck_324_ == 0)
{
lean_object* v_unused_325_; 
v_unused_325_ = lean_ctor_get(v_a_186_, 0);
lean_dec(v_unused_325_);
v___x_218_ = v_a_186_;
v_isShared_219_ = v_isSharedCheck_324_;
goto v_resetjp_217_;
}
else
{
lean_inc(v_snd_216_);
lean_dec(v_a_186_);
v___x_218_ = lean_box(0);
v_isShared_219_ = v_isSharedCheck_324_;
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
lean_object* v_resume_x3f_220_; lean_object* v___x_221_; lean_object* v_cache_222_; lean_object* v_congrCache_223_; lean_object* v_dsimpCache_224_; lean_object* v_usedTheorems_225_; lean_object* v_numSteps_226_; lean_object* v_diag_227_; lean_object* v_numRefused_228_; lean_object* v_refusal_x3f_229_; lean_object* v_nextGuard_x3f_230_; lean_object* v___x_232_; uint8_t v_isShared_233_; uint8_t v_isSharedCheck_321_; 
v_resume_x3f_220_ = lean_box(0);
v___x_221_ = lean_st_ref_take(v___y_189_);
v_cache_222_ = lean_ctor_get(v___x_221_, 0);
v_congrCache_223_ = lean_ctor_get(v___x_221_, 1);
v_dsimpCache_224_ = lean_ctor_get(v___x_221_, 2);
v_usedTheorems_225_ = lean_ctor_get(v___x_221_, 3);
v_numSteps_226_ = lean_ctor_get(v___x_221_, 4);
v_diag_227_ = lean_ctor_get(v___x_221_, 5);
v_numRefused_228_ = lean_ctor_get(v___x_221_, 6);
v_refusal_x3f_229_ = lean_ctor_get(v___x_221_, 7);
v_nextGuard_x3f_230_ = lean_ctor_get(v___x_221_, 10);
v_isSharedCheck_321_ = !lean_is_exclusive(v___x_221_);
if (v_isSharedCheck_321_ == 0)
{
lean_object* v_unused_322_; lean_object* v_unused_323_; 
v_unused_322_ = lean_ctor_get(v___x_221_, 9);
lean_dec(v_unused_322_);
v_unused_323_ = lean_ctor_get(v___x_221_, 8);
lean_dec(v_unused_323_);
v___x_232_ = v___x_221_;
v_isShared_233_ = v_isSharedCheck_321_;
goto v_resetjp_231_;
}
else
{
lean_inc(v_nextGuard_x3f_230_);
lean_inc(v_refusal_x3f_229_);
lean_inc(v_numRefused_228_);
lean_inc(v_diag_227_);
lean_inc(v_numSteps_226_);
lean_inc(v_usedTheorems_225_);
lean_inc(v_dsimpCache_224_);
lean_inc(v_congrCache_223_);
lean_inc(v_cache_222_);
lean_dec(v___x_221_);
v___x_232_ = lean_box(0);
v_isShared_233_ = v_isSharedCheck_321_;
goto v_resetjp_231_;
}
v_resetjp_231_:
{
lean_object* v___x_235_; 
lean_inc(v_snd_216_);
if (v_isShared_233_ == 0)
{
lean_ctor_set(v___x_232_, 9, v_resume_x3f_220_);
lean_ctor_set(v___x_232_, 8, v_snd_216_);
v___x_235_ = v___x_232_;
goto v_reusejp_234_;
}
else
{
lean_object* v_reuseFailAlloc_320_; 
v_reuseFailAlloc_320_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_320_, 0, v_cache_222_);
lean_ctor_set(v_reuseFailAlloc_320_, 1, v_congrCache_223_);
lean_ctor_set(v_reuseFailAlloc_320_, 2, v_dsimpCache_224_);
lean_ctor_set(v_reuseFailAlloc_320_, 3, v_usedTheorems_225_);
lean_ctor_set(v_reuseFailAlloc_320_, 4, v_numSteps_226_);
lean_ctor_set(v_reuseFailAlloc_320_, 5, v_diag_227_);
lean_ctor_set(v_reuseFailAlloc_320_, 6, v_numRefused_228_);
lean_ctor_set(v_reuseFailAlloc_320_, 7, v_refusal_x3f_229_);
lean_ctor_set(v_reuseFailAlloc_320_, 8, v_snd_216_);
lean_ctor_set(v_reuseFailAlloc_320_, 9, v_resume_x3f_220_);
lean_ctor_set(v_reuseFailAlloc_320_, 10, v_nextGuard_x3f_230_);
v___x_235_ = v_reuseFailAlloc_320_;
goto v_reusejp_234_;
}
v_reusejp_234_:
{
lean_object* v___x_236_; lean_object* v___x_237_; 
v___x_236_ = lean_st_ref_put(v___y_189_, v___x_235_);
lean_inc_ref(v_step_183_);
lean_inc(v___y_193_);
lean_inc_ref(v___y_192_);
lean_inc(v___y_191_);
lean_inc_ref(v___y_190_);
lean_inc(v___y_189_);
lean_inc_ref(v___y_188_);
lean_inc(v___y_187_);
lean_inc_ref(v_e_184_);
v___x_237_ = lean_apply_9(v_step_183_, v_e_184_, v___y_187_, v___y_188_, v___y_189_, v___y_190_, v___y_191_, v___y_192_, v___y_193_, lean_box(0));
if (lean_obj_tag(v___x_237_) == 0)
{
lean_object* v_a_238_; lean_object* v___x_240_; uint8_t v_isShared_241_; uint8_t v_isSharedCheck_311_; 
v_a_238_ = lean_ctor_get(v___x_237_, 0);
v_isSharedCheck_311_ = !lean_is_exclusive(v___x_237_);
if (v_isSharedCheck_311_ == 0)
{
v___x_240_ = v___x_237_;
v_isShared_241_ = v_isSharedCheck_311_;
goto v_resetjp_239_;
}
else
{
lean_inc(v_a_238_);
lean_dec(v___x_237_);
v___x_240_ = lean_box(0);
v_isShared_241_ = v_isSharedCheck_311_;
goto v_resetjp_239_;
}
v_resetjp_239_:
{
lean_object* v___x_242_; lean_object* v_cache_243_; lean_object* v_congrCache_244_; lean_object* v_dsimpCache_245_; lean_object* v_usedTheorems_246_; lean_object* v_numSteps_247_; lean_object* v_diag_248_; lean_object* v_numRefused_249_; lean_object* v_refusal_x3f_250_; lean_object* v_lastRewrite_x3f_251_; lean_object* v_nextGuard_x3f_252_; lean_object* v___x_254_; uint8_t v_isShared_255_; uint8_t v_isSharedCheck_309_; 
v___x_242_ = lean_st_ref_take(v___y_189_);
v_cache_243_ = lean_ctor_get(v___x_242_, 0);
v_congrCache_244_ = lean_ctor_get(v___x_242_, 1);
v_dsimpCache_245_ = lean_ctor_get(v___x_242_, 2);
v_usedTheorems_246_ = lean_ctor_get(v___x_242_, 3);
v_numSteps_247_ = lean_ctor_get(v___x_242_, 4);
v_diag_248_ = lean_ctor_get(v___x_242_, 5);
v_numRefused_249_ = lean_ctor_get(v___x_242_, 6);
v_refusal_x3f_250_ = lean_ctor_get(v___x_242_, 7);
v_lastRewrite_x3f_251_ = lean_ctor_get(v___x_242_, 9);
v_nextGuard_x3f_252_ = lean_ctor_get(v___x_242_, 10);
v_isSharedCheck_309_ = !lean_is_exclusive(v___x_242_);
if (v_isSharedCheck_309_ == 0)
{
lean_object* v_unused_310_; 
v_unused_310_ = lean_ctor_get(v___x_242_, 8);
lean_dec(v_unused_310_);
v___x_254_ = v___x_242_;
v_isShared_255_ = v_isSharedCheck_309_;
goto v_resetjp_253_;
}
else
{
lean_inc(v_nextGuard_x3f_252_);
lean_inc(v_lastRewrite_x3f_251_);
lean_inc(v_refusal_x3f_250_);
lean_inc(v_numRefused_249_);
lean_inc(v_diag_248_);
lean_inc(v_numSteps_247_);
lean_inc(v_usedTheorems_246_);
lean_inc(v_dsimpCache_245_);
lean_inc(v_congrCache_244_);
lean_inc(v_cache_243_);
lean_dec(v___x_242_);
v___x_254_ = lean_box(0);
v_isShared_255_ = v_isSharedCheck_309_;
goto v_resetjp_253_;
}
v_resetjp_253_:
{
lean_object* v___x_257_; 
if (v_isShared_255_ == 0)
{
lean_ctor_set(v___x_254_, 8, v_resume_x3f_220_);
v___x_257_ = v___x_254_;
goto v_reusejp_256_;
}
else
{
lean_object* v_reuseFailAlloc_308_; 
v_reuseFailAlloc_308_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_308_, 0, v_cache_243_);
lean_ctor_set(v_reuseFailAlloc_308_, 1, v_congrCache_244_);
lean_ctor_set(v_reuseFailAlloc_308_, 2, v_dsimpCache_245_);
lean_ctor_set(v_reuseFailAlloc_308_, 3, v_usedTheorems_246_);
lean_ctor_set(v_reuseFailAlloc_308_, 4, v_numSteps_247_);
lean_ctor_set(v_reuseFailAlloc_308_, 5, v_diag_248_);
lean_ctor_set(v_reuseFailAlloc_308_, 6, v_numRefused_249_);
lean_ctor_set(v_reuseFailAlloc_308_, 7, v_refusal_x3f_250_);
lean_ctor_set(v_reuseFailAlloc_308_, 8, v_resume_x3f_220_);
lean_ctor_set(v_reuseFailAlloc_308_, 9, v_lastRewrite_x3f_251_);
lean_ctor_set(v_reuseFailAlloc_308_, 10, v_nextGuard_x3f_252_);
v___x_257_ = v_reuseFailAlloc_308_;
goto v_reusejp_256_;
}
v_reusejp_256_:
{
lean_object* v___x_258_; lean_object* v___y_260_; 
v___x_258_ = lean_st_ref_put(v___y_189_, v___x_257_);
if (lean_obj_tag(v_a_238_) == 2)
{
lean_object* v_e_x3f_305_; 
v_e_x3f_305_ = lean_ctor_get(v_a_238_, 0);
if (lean_obj_tag(v_e_x3f_305_) == 0)
{
lean_inc_ref(v_e_184_);
v___y_260_ = v_e_184_;
goto v___jp_259_;
}
else
{
lean_object* v_val_306_; 
v_val_306_ = lean_ctor_get(v_e_x3f_305_, 0);
lean_inc(v_val_306_);
v___y_260_ = v_val_306_;
goto v___jp_259_;
}
}
else
{
lean_object* v_e_307_; 
v_e_307_ = lean_ctor_get(v_a_238_, 0);
lean_inc_ref(v_e_307_);
v___y_260_ = v_e_307_;
goto v___jp_259_;
}
v___jp_259_:
{
uint8_t v___x_261_; 
v___x_261_ = lean_expr_eqv(v___y_260_, v_e_184_);
if (v___x_261_ == 0)
{
lean_object* v___x_262_; lean_object* v_lastRewrite_x3f_263_; 
lean_del_object(v___x_240_);
lean_del_object(v___x_218_);
v___x_262_ = lean_st_ref_get(v___y_189_);
v_lastRewrite_x3f_263_ = lean_ctor_get(v___x_262_, 9);
lean_inc(v_lastRewrite_x3f_263_);
lean_dec(v___x_262_);
if (lean_obj_tag(v_lastRewrite_x3f_263_) == 0)
{
lean_object* v___x_264_; lean_object* v___x_265_; 
v___x_264_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__1, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__1_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__1);
lean_inc_ref(v_e_184_);
lean_inc_ref(v_val_185_);
v___x_265_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0(v_val_185_, v_e_184_, v___y_260_, v_lastRewrite_x3f_263_, v_resume_x3f_220_, v_snd_216_, v_a_238_, v___x_264_, v___y_187_, v___y_188_, v___y_189_, v___y_190_, v___y_191_, v___y_192_, v___y_193_);
v___y_196_ = v___x_265_;
goto v___jp_195_;
}
else
{
lean_object* v_val_266_; lean_object* v_snd_267_; lean_object* v___x_269_; uint8_t v_isShared_270_; uint8_t v_isSharedCheck_296_; 
v_val_266_ = lean_ctor_get(v_lastRewrite_x3f_263_, 0);
lean_inc(v_val_266_);
v_snd_267_ = lean_ctor_get(v_val_266_, 1);
v_isSharedCheck_296_ = !lean_is_exclusive(v_val_266_);
if (v_isSharedCheck_296_ == 0)
{
lean_object* v_unused_297_; 
v_unused_297_ = lean_ctor_get(v_val_266_, 0);
lean_dec(v_unused_297_);
v___x_269_ = v_val_266_;
v_isShared_270_ = v_isSharedCheck_296_;
goto v_resetjp_268_;
}
else
{
lean_inc(v_snd_267_);
lean_dec(v_val_266_);
v___x_269_ = lean_box(0);
v_isShared_270_ = v_isSharedCheck_296_;
goto v_resetjp_268_;
}
v_resetjp_268_:
{
lean_object* v_snd_271_; lean_object* v___x_273_; uint8_t v_isShared_274_; uint8_t v_isSharedCheck_294_; 
v_snd_271_ = lean_ctor_get(v_snd_267_, 1);
v_isSharedCheck_294_ = !lean_is_exclusive(v_snd_267_);
if (v_isSharedCheck_294_ == 0)
{
lean_object* v_unused_295_; 
v_unused_295_ = lean_ctor_get(v_snd_267_, 0);
lean_dec(v_unused_295_);
v___x_273_ = v_snd_267_;
v_isShared_274_ = v_isSharedCheck_294_;
goto v_resetjp_272_;
}
else
{
lean_inc(v_snd_271_);
lean_dec(v_snd_267_);
v___x_273_ = lean_box(0);
v_isShared_274_ = v_isSharedCheck_294_;
goto v_resetjp_272_;
}
v_resetjp_272_:
{
lean_object* v___x_275_; 
v___x_275_ = l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg(v_snd_271_);
if (lean_obj_tag(v___x_275_) == 0)
{
lean_object* v_a_276_; lean_object* v___x_277_; lean_object* v___x_279_; 
v_a_276_ = lean_ctor_get(v___x_275_, 0);
lean_inc(v_a_276_);
lean_dec_ref_known(v___x_275_, 1);
v___x_277_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__3, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__3_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__3);
if (v_isShared_274_ == 0)
{
lean_ctor_set_tag(v___x_273_, 7);
lean_ctor_set(v___x_273_, 1, v_a_276_);
lean_ctor_set(v___x_273_, 0, v___x_277_);
v___x_279_ = v___x_273_;
goto v_reusejp_278_;
}
else
{
lean_object* v_reuseFailAlloc_285_; 
v_reuseFailAlloc_285_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_285_, 0, v___x_277_);
lean_ctor_set(v_reuseFailAlloc_285_, 1, v_a_276_);
v___x_279_ = v_reuseFailAlloc_285_;
goto v_reusejp_278_;
}
v_reusejp_278_:
{
lean_object* v___x_280_; lean_object* v___x_282_; 
v___x_280_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__5, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__5_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__5);
if (v_isShared_270_ == 0)
{
lean_ctor_set_tag(v___x_269_, 7);
lean_ctor_set(v___x_269_, 1, v___x_280_);
lean_ctor_set(v___x_269_, 0, v___x_279_);
v___x_282_ = v___x_269_;
goto v_reusejp_281_;
}
else
{
lean_object* v_reuseFailAlloc_284_; 
v_reuseFailAlloc_284_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_284_, 0, v___x_279_);
lean_ctor_set(v_reuseFailAlloc_284_, 1, v___x_280_);
v___x_282_ = v_reuseFailAlloc_284_;
goto v_reusejp_281_;
}
v_reusejp_281_:
{
lean_object* v___x_283_; 
lean_inc_ref(v_e_184_);
lean_inc_ref(v_val_185_);
v___x_283_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0(v_val_185_, v_e_184_, v___y_260_, v_lastRewrite_x3f_263_, v_resume_x3f_220_, v_snd_216_, v_a_238_, v___x_282_, v___y_187_, v___y_188_, v___y_189_, v___y_190_, v___y_191_, v___y_192_, v___y_193_);
v___y_196_ = v___x_283_;
goto v___jp_195_;
}
}
}
else
{
lean_object* v_a_286_; lean_object* v___x_288_; uint8_t v_isShared_289_; uint8_t v_isSharedCheck_293_; 
lean_del_object(v___x_273_);
lean_del_object(v___x_269_);
lean_dec_ref_known(v_lastRewrite_x3f_263_, 1);
lean_dec_ref(v___y_260_);
lean_dec(v_a_238_);
lean_dec(v_snd_216_);
lean_dec_ref(v_val_185_);
lean_dec_ref(v_e_184_);
lean_dec_ref(v_step_183_);
v_a_286_ = lean_ctor_get(v___x_275_, 0);
v_isSharedCheck_293_ = !lean_is_exclusive(v___x_275_);
if (v_isSharedCheck_293_ == 0)
{
v___x_288_ = v___x_275_;
v_isShared_289_ = v_isSharedCheck_293_;
goto v_resetjp_287_;
}
else
{
lean_inc(v_a_286_);
lean_dec(v___x_275_);
v___x_288_ = lean_box(0);
v_isShared_289_ = v_isSharedCheck_293_;
goto v_resetjp_287_;
}
v_resetjp_287_:
{
lean_object* v___x_291_; 
if (v_isShared_289_ == 0)
{
v___x_291_ = v___x_288_;
goto v_reusejp_290_;
}
else
{
lean_object* v_reuseFailAlloc_292_; 
v_reuseFailAlloc_292_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_292_, 0, v_a_286_);
v___x_291_ = v_reuseFailAlloc_292_;
goto v_reusejp_290_;
}
v_reusejp_290_:
{
return v___x_291_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_298_; lean_object* v___x_300_; 
lean_dec_ref(v___y_260_);
lean_dec_ref(v_val_185_);
lean_dec_ref(v_e_184_);
lean_dec_ref(v_step_183_);
v___x_298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_298_, 0, v_a_238_);
if (v_isShared_219_ == 0)
{
lean_ctor_set(v___x_218_, 0, v___x_298_);
v___x_300_ = v___x_218_;
goto v_reusejp_299_;
}
else
{
lean_object* v_reuseFailAlloc_304_; 
v_reuseFailAlloc_304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_304_, 0, v___x_298_);
lean_ctor_set(v_reuseFailAlloc_304_, 1, v_snd_216_);
v___x_300_ = v_reuseFailAlloc_304_;
goto v_reusejp_299_;
}
v_reusejp_299_:
{
lean_object* v___x_302_; 
if (v_isShared_241_ == 0)
{
lean_ctor_set(v___x_240_, 0, v___x_300_);
v___x_302_ = v___x_240_;
goto v_reusejp_301_;
}
else
{
lean_object* v_reuseFailAlloc_303_; 
v_reuseFailAlloc_303_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_303_, 0, v___x_300_);
v___x_302_ = v_reuseFailAlloc_303_;
goto v_reusejp_301_;
}
v_reusejp_301_:
{
return v___x_302_;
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
lean_object* v_a_312_; lean_object* v___x_314_; uint8_t v_isShared_315_; uint8_t v_isSharedCheck_319_; 
lean_del_object(v___x_218_);
lean_dec(v_snd_216_);
lean_dec_ref(v_val_185_);
lean_dec_ref(v_e_184_);
lean_dec_ref(v_step_183_);
v_a_312_ = lean_ctor_get(v___x_237_, 0);
v_isSharedCheck_319_ = !lean_is_exclusive(v___x_237_);
if (v_isSharedCheck_319_ == 0)
{
v___x_314_ = v___x_237_;
v_isShared_315_ = v_isSharedCheck_319_;
goto v_resetjp_313_;
}
else
{
lean_inc(v_a_312_);
lean_dec(v___x_237_);
v___x_314_ = lean_box(0);
v_isShared_315_ = v_isSharedCheck_319_;
goto v_resetjp_313_;
}
v_resetjp_313_:
{
lean_object* v___x_317_; 
if (v_isShared_315_ == 0)
{
v___x_317_ = v___x_314_;
goto v_reusejp_316_;
}
else
{
lean_object* v_reuseFailAlloc_318_; 
v_reuseFailAlloc_318_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_318_, 0, v_a_312_);
v___x_317_ = v_reuseFailAlloc_318_;
goto v_reusejp_316_;
}
v_reusejp_316_:
{
return v___x_317_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___boxed(lean_object* v_step_326_, lean_object* v_e_327_, lean_object* v_val_328_, lean_object* v_a_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_){
_start:
{
lean_object* v_res_338_; 
v_res_338_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg(v_step_326_, v_e_327_, v_val_328_, v_a_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_, v___y_334_, v___y_335_, v___y_336_);
lean_dec(v___y_336_);
lean_dec_ref(v___y_335_);
lean_dec(v___y_334_);
lean_dec_ref(v___y_333_);
lean_dec(v___y_332_);
lean_dec_ref(v___y_331_);
lean_dec(v___y_330_);
return v_res_338_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_guardedStep(lean_object* v_guard_x3f_343_, lean_object* v_step_344_, lean_object* v_e_345_, lean_object* v_a_346_, lean_object* v_a_347_, lean_object* v_a_348_, lean_object* v_a_349_, lean_object* v_a_350_, lean_object* v_a_351_, lean_object* v_a_352_){
_start:
{
if (lean_obj_tag(v_guard_x3f_343_) == 1)
{
lean_object* v_val_354_; lean_object* v___x_355_; lean_object* v___x_356_; 
v_val_354_ = lean_ctor_get(v_guard_x3f_343_, 0);
lean_inc(v_val_354_);
lean_dec_ref_known(v_guard_x3f_343_, 1);
v___x_355_ = ((lean_object*)(l_Lean_Meta_Simp_Guarded_guardedStep___closed__0));
v___x_356_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg(v_step_344_, v_e_345_, v_val_354_, v___x_355_, v_a_346_, v_a_347_, v_a_348_, v_a_349_, v_a_350_, v_a_351_, v_a_352_);
if (lean_obj_tag(v___x_356_) == 0)
{
lean_object* v_a_357_; lean_object* v___x_359_; uint8_t v_isShared_360_; uint8_t v_isSharedCheck_370_; 
v_a_357_ = lean_ctor_get(v___x_356_, 0);
v_isSharedCheck_370_ = !lean_is_exclusive(v___x_356_);
if (v_isSharedCheck_370_ == 0)
{
v___x_359_ = v___x_356_;
v_isShared_360_ = v_isSharedCheck_370_;
goto v_resetjp_358_;
}
else
{
lean_inc(v_a_357_);
lean_dec(v___x_356_);
v___x_359_ = lean_box(0);
v_isShared_360_ = v_isSharedCheck_370_;
goto v_resetjp_358_;
}
v_resetjp_358_:
{
lean_object* v_fst_361_; 
v_fst_361_ = lean_ctor_get(v_a_357_, 0);
lean_inc(v_fst_361_);
lean_dec(v_a_357_);
if (lean_obj_tag(v_fst_361_) == 0)
{
lean_object* v___x_362_; lean_object* v___x_364_; 
v___x_362_ = ((lean_object*)(l_Lean_Meta_Simp_Guarded_guardedStep___closed__1));
if (v_isShared_360_ == 0)
{
lean_ctor_set(v___x_359_, 0, v___x_362_);
v___x_364_ = v___x_359_;
goto v_reusejp_363_;
}
else
{
lean_object* v_reuseFailAlloc_365_; 
v_reuseFailAlloc_365_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_365_, 0, v___x_362_);
v___x_364_ = v_reuseFailAlloc_365_;
goto v_reusejp_363_;
}
v_reusejp_363_:
{
return v___x_364_;
}
}
else
{
lean_object* v_val_366_; lean_object* v___x_368_; 
v_val_366_ = lean_ctor_get(v_fst_361_, 0);
lean_inc(v_val_366_);
lean_dec_ref_known(v_fst_361_, 1);
if (v_isShared_360_ == 0)
{
lean_ctor_set(v___x_359_, 0, v_val_366_);
v___x_368_ = v___x_359_;
goto v_reusejp_367_;
}
else
{
lean_object* v_reuseFailAlloc_369_; 
v_reuseFailAlloc_369_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_369_, 0, v_val_366_);
v___x_368_ = v_reuseFailAlloc_369_;
goto v_reusejp_367_;
}
v_reusejp_367_:
{
return v___x_368_;
}
}
}
}
else
{
lean_object* v_a_371_; lean_object* v___x_373_; uint8_t v_isShared_374_; uint8_t v_isSharedCheck_378_; 
v_a_371_ = lean_ctor_get(v___x_356_, 0);
v_isSharedCheck_378_ = !lean_is_exclusive(v___x_356_);
if (v_isSharedCheck_378_ == 0)
{
v___x_373_ = v___x_356_;
v_isShared_374_ = v_isSharedCheck_378_;
goto v_resetjp_372_;
}
else
{
lean_inc(v_a_371_);
lean_dec(v___x_356_);
v___x_373_ = lean_box(0);
v_isShared_374_ = v_isSharedCheck_378_;
goto v_resetjp_372_;
}
v_resetjp_372_:
{
lean_object* v___x_376_; 
if (v_isShared_374_ == 0)
{
v___x_376_ = v___x_373_;
goto v_reusejp_375_;
}
else
{
lean_object* v_reuseFailAlloc_377_; 
v_reuseFailAlloc_377_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_377_, 0, v_a_371_);
v___x_376_ = v_reuseFailAlloc_377_;
goto v_reusejp_375_;
}
v_reusejp_375_:
{
return v___x_376_;
}
}
}
}
else
{
lean_object* v___x_379_; 
lean_dec(v_guard_x3f_343_);
lean_inc(v_a_352_);
lean_inc_ref(v_a_351_);
lean_inc(v_a_350_);
lean_inc_ref(v_a_349_);
lean_inc(v_a_348_);
lean_inc_ref(v_a_347_);
lean_inc(v_a_346_);
v___x_379_ = lean_apply_9(v_step_344_, v_e_345_, v_a_346_, v_a_347_, v_a_348_, v_a_349_, v_a_350_, v_a_351_, v_a_352_, lean_box(0));
return v___x_379_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_guardedStep___boxed(lean_object* v_guard_x3f_380_, lean_object* v_step_381_, lean_object* v_e_382_, lean_object* v_a_383_, lean_object* v_a_384_, lean_object* v_a_385_, lean_object* v_a_386_, lean_object* v_a_387_, lean_object* v_a_388_, lean_object* v_a_389_, lean_object* v_a_390_){
_start:
{
lean_object* v_res_391_; 
v_res_391_ = l_Lean_Meta_Simp_Guarded_guardedStep(v_guard_x3f_380_, v_step_381_, v_e_382_, v_a_383_, v_a_384_, v_a_385_, v_a_386_, v_a_387_, v_a_388_, v_a_389_);
lean_dec(v_a_389_);
lean_dec_ref(v_a_388_);
lean_dec(v_a_387_);
lean_dec_ref(v_a_386_);
lean_dec(v_a_385_);
lean_dec_ref(v_a_384_);
lean_dec(v_a_383_);
return v_res_391_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1(lean_object* v_step_392_, lean_object* v_e_393_, lean_object* v_val_394_, lean_object* v_inst_395_, lean_object* v_a_396_, lean_object* v___y_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_){
_start:
{
lean_object* v___x_405_; 
v___x_405_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg(v_step_392_, v_e_393_, v_val_394_, v_a_396_, v___y_397_, v___y_398_, v___y_399_, v___y_400_, v___y_401_, v___y_402_, v___y_403_);
return v___x_405_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___boxed(lean_object* v_step_406_, lean_object* v_e_407_, lean_object* v_val_408_, lean_object* v_inst_409_, lean_object* v_a_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_){
_start:
{
lean_object* v_res_419_; 
v_res_419_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1(v_step_406_, v_e_407_, v_val_408_, v_inst_409_, v_a_410_, v___y_411_, v___y_412_, v___y_413_, v___y_414_, v___y_415_, v___y_416_, v___y_417_);
lean_dec(v___y_417_);
lean_dec_ref(v___y_416_);
lean_dec(v___y_415_);
lean_dec_ref(v___y_414_);
lean_dec(v___y_413_);
lean_dec_ref(v___y_412_);
lean_dec(v___y_411_);
return v_res_419_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___lam__0(lean_object* v_a_420_, lean_object* v_val_421_, lean_object* v_a_x3f_422_){
_start:
{
lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; 
v___x_424_ = lean_st_ref_take(v_a_420_);
lean_dec(v___x_424_);
v___x_425_ = lean_box(0);
v___x_426_ = lean_st_ref_put(v_a_420_, v_val_421_);
v___x_427_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_427_, 0, v___x_425_);
return v___x_427_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___lam__0___boxed(lean_object* v_a_428_, lean_object* v_val_429_, lean_object* v_a_x3f_430_, lean_object* v___y_431_){
_start:
{
lean_object* v_res_432_; 
v_res_432_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___lam__0(v_a_428_, v_val_429_, v_a_x3f_430_);
lean_dec(v_a_x3f_430_);
lean_dec(v_a_428_);
return v_res_432_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__0(void){
_start:
{
lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; 
v___x_433_ = lean_box(0);
v___x_434_ = lean_unsigned_to_nat(16u);
v___x_435_ = lean_mk_array(v___x_434_, v___x_433_);
return v___x_435_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__1(void){
_start:
{
lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; 
v___x_436_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__0, &l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__0);
v___x_437_ = lean_unsigned_to_nat(0u);
v___x_438_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_438_, 0, v___x_437_);
lean_ctor_set(v___x_438_, 1, v___x_436_);
return v___x_438_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg(lean_object* v_numLocalInstances_439_, lean_object* v_x_440_, lean_object* v_a_441_, lean_object* v_a_442_, lean_object* v_a_443_, lean_object* v_a_444_, lean_object* v_a_445_, lean_object* v_a_446_, lean_object* v_a_447_, lean_object* v_a_448_){
_start:
{
lean_object* v_localInstances_450_; lean_object* v___x_451_; uint8_t v___x_452_; 
v_localInstances_450_ = lean_ctor_get(v_a_445_, 3);
v___x_451_ = lean_array_get_size(v_localInstances_450_);
v___x_452_ = lean_nat_dec_eq(v___x_451_, v_numLocalInstances_439_);
if (v___x_452_ == 0)
{
lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v_r_457_; 
v___x_453_ = lean_st_ref_get(v_a_441_);
v___x_454_ = lean_st_ref_take(v_a_441_);
lean_dec(v___x_454_);
v___x_455_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__1, &l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__1);
v___x_456_ = lean_st_ref_put(v_a_441_, v___x_455_);
lean_inc(v_a_448_);
lean_inc_ref(v_a_447_);
lean_inc(v_a_446_);
lean_inc_ref(v_a_445_);
lean_inc(v_a_444_);
lean_inc_ref(v_a_443_);
lean_inc(v_a_442_);
lean_inc(v_a_441_);
v_r_457_ = lean_apply_9(v_x_440_, v_a_441_, v_a_442_, v_a_443_, v_a_444_, v_a_445_, v_a_446_, v_a_447_, v_a_448_, lean_box(0));
if (lean_obj_tag(v_r_457_) == 0)
{
lean_object* v_a_458_; lean_object* v___x_460_; uint8_t v_isShared_461_; uint8_t v_isSharedCheck_474_; 
v_a_458_ = lean_ctor_get(v_r_457_, 0);
v_isSharedCheck_474_ = !lean_is_exclusive(v_r_457_);
if (v_isSharedCheck_474_ == 0)
{
v___x_460_ = v_r_457_;
v_isShared_461_ = v_isSharedCheck_474_;
goto v_resetjp_459_;
}
else
{
lean_inc(v_a_458_);
lean_dec(v_r_457_);
v___x_460_ = lean_box(0);
v_isShared_461_ = v_isSharedCheck_474_;
goto v_resetjp_459_;
}
v_resetjp_459_:
{
lean_object* v___x_463_; 
lean_inc(v_a_458_);
if (v_isShared_461_ == 0)
{
lean_ctor_set_tag(v___x_460_, 1);
v___x_463_ = v___x_460_;
goto v_reusejp_462_;
}
else
{
lean_object* v_reuseFailAlloc_473_; 
v_reuseFailAlloc_473_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_473_, 0, v_a_458_);
v___x_463_ = v_reuseFailAlloc_473_;
goto v_reusejp_462_;
}
v_reusejp_462_:
{
lean_object* v___x_464_; lean_object* v___x_466_; uint8_t v_isShared_467_; uint8_t v_isSharedCheck_471_; 
v___x_464_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___lam__0(v_a_441_, v___x_453_, v___x_463_);
lean_dec_ref(v___x_463_);
v_isSharedCheck_471_ = !lean_is_exclusive(v___x_464_);
if (v_isSharedCheck_471_ == 0)
{
lean_object* v_unused_472_; 
v_unused_472_ = lean_ctor_get(v___x_464_, 0);
lean_dec(v_unused_472_);
v___x_466_ = v___x_464_;
v_isShared_467_ = v_isSharedCheck_471_;
goto v_resetjp_465_;
}
else
{
lean_dec(v___x_464_);
v___x_466_ = lean_box(0);
v_isShared_467_ = v_isSharedCheck_471_;
goto v_resetjp_465_;
}
v_resetjp_465_:
{
lean_object* v___x_469_; 
if (v_isShared_467_ == 0)
{
lean_ctor_set(v___x_466_, 0, v_a_458_);
v___x_469_ = v___x_466_;
goto v_reusejp_468_;
}
else
{
lean_object* v_reuseFailAlloc_470_; 
v_reuseFailAlloc_470_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_470_, 0, v_a_458_);
v___x_469_ = v_reuseFailAlloc_470_;
goto v_reusejp_468_;
}
v_reusejp_468_:
{
return v___x_469_;
}
}
}
}
}
else
{
lean_object* v_a_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_479_; uint8_t v_isShared_480_; uint8_t v_isSharedCheck_484_; 
v_a_475_ = lean_ctor_get(v_r_457_, 0);
lean_inc(v_a_475_);
lean_dec_ref_known(v_r_457_, 1);
v___x_476_ = lean_box(0);
v___x_477_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___lam__0(v_a_441_, v___x_453_, v___x_476_);
v_isSharedCheck_484_ = !lean_is_exclusive(v___x_477_);
if (v_isSharedCheck_484_ == 0)
{
lean_object* v_unused_485_; 
v_unused_485_ = lean_ctor_get(v___x_477_, 0);
lean_dec(v_unused_485_);
v___x_479_ = v___x_477_;
v_isShared_480_ = v_isSharedCheck_484_;
goto v_resetjp_478_;
}
else
{
lean_dec(v___x_477_);
v___x_479_ = lean_box(0);
v_isShared_480_ = v_isSharedCheck_484_;
goto v_resetjp_478_;
}
v_resetjp_478_:
{
lean_object* v___x_482_; 
if (v_isShared_480_ == 0)
{
lean_ctor_set_tag(v___x_479_, 1);
lean_ctor_set(v___x_479_, 0, v_a_475_);
v___x_482_ = v___x_479_;
goto v_reusejp_481_;
}
else
{
lean_object* v_reuseFailAlloc_483_; 
v_reuseFailAlloc_483_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_483_, 0, v_a_475_);
v___x_482_ = v_reuseFailAlloc_483_;
goto v_reusejp_481_;
}
v_reusejp_481_:
{
return v___x_482_;
}
}
}
}
else
{
lean_object* v___x_486_; 
lean_inc(v_a_448_);
lean_inc_ref(v_a_447_);
lean_inc(v_a_446_);
lean_inc_ref(v_a_445_);
lean_inc(v_a_444_);
lean_inc_ref(v_a_443_);
lean_inc(v_a_442_);
lean_inc(v_a_441_);
v___x_486_ = lean_apply_9(v_x_440_, v_a_441_, v_a_442_, v_a_443_, v_a_444_, v_a_445_, v_a_446_, v_a_447_, v_a_448_, lean_box(0));
return v___x_486_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___boxed(lean_object* v_numLocalInstances_487_, lean_object* v_x_488_, lean_object* v_a_489_, lean_object* v_a_490_, lean_object* v_a_491_, lean_object* v_a_492_, lean_object* v_a_493_, lean_object* v_a_494_, lean_object* v_a_495_, lean_object* v_a_496_, lean_object* v_a_497_){
_start:
{
lean_object* v_res_498_; 
v_res_498_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg(v_numLocalInstances_487_, v_x_488_, v_a_489_, v_a_490_, v_a_491_, v_a_492_, v_a_493_, v_a_494_, v_a_495_, v_a_496_);
lean_dec(v_a_496_);
lean_dec_ref(v_a_495_);
lean_dec(v_a_494_);
lean_dec_ref(v_a_493_);
lean_dec(v_a_492_);
lean_dec_ref(v_a_491_);
lean_dec(v_a_490_);
lean_dec(v_a_489_);
lean_dec(v_numLocalInstances_487_);
return v_res_498_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder(lean_object* v_00_u03b1_499_, lean_object* v_numLocalInstances_500_, lean_object* v_x_501_, lean_object* v_a_502_, lean_object* v_a_503_, lean_object* v_a_504_, lean_object* v_a_505_, lean_object* v_a_506_, lean_object* v_a_507_, lean_object* v_a_508_, lean_object* v_a_509_){
_start:
{
lean_object* v___x_511_; 
v___x_511_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg(v_numLocalInstances_500_, v_x_501_, v_a_502_, v_a_503_, v_a_504_, v_a_505_, v_a_506_, v_a_507_, v_a_508_, v_a_509_);
return v___x_511_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___boxed(lean_object* v_00_u03b1_512_, lean_object* v_numLocalInstances_513_, lean_object* v_x_514_, lean_object* v_a_515_, lean_object* v_a_516_, lean_object* v_a_517_, lean_object* v_a_518_, lean_object* v_a_519_, lean_object* v_a_520_, lean_object* v_a_521_, lean_object* v_a_522_, lean_object* v_a_523_){
_start:
{
lean_object* v_res_524_; 
v_res_524_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder(v_00_u03b1_512_, v_numLocalInstances_513_, v_x_514_, v_a_515_, v_a_516_, v_a_517_, v_a_518_, v_a_519_, v_a_520_, v_a_521_, v_a_522_);
lean_dec(v_a_522_);
lean_dec_ref(v_a_521_);
lean_dec(v_a_520_);
lean_dec_ref(v_a_519_);
lean_dec(v_a_518_);
lean_dec_ref(v_a_517_);
lean_dec(v_a_516_);
lean_dec(v_a_515_);
lean_dec(v_numLocalInstances_513_);
return v_res_524_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16_spec__23___redArg(lean_object* v_x_525_, lean_object* v_x_526_){
_start:
{
if (lean_obj_tag(v_x_526_) == 0)
{
return v_x_525_;
}
else
{
lean_object* v_key_527_; lean_object* v_value_528_; lean_object* v_tail_529_; lean_object* v___x_531_; uint8_t v_isShared_532_; uint8_t v_isSharedCheck_552_; 
v_key_527_ = lean_ctor_get(v_x_526_, 0);
v_value_528_ = lean_ctor_get(v_x_526_, 1);
v_tail_529_ = lean_ctor_get(v_x_526_, 2);
v_isSharedCheck_552_ = !lean_is_exclusive(v_x_526_);
if (v_isSharedCheck_552_ == 0)
{
v___x_531_ = v_x_526_;
v_isShared_532_ = v_isSharedCheck_552_;
goto v_resetjp_530_;
}
else
{
lean_inc(v_tail_529_);
lean_inc(v_value_528_);
lean_inc(v_key_527_);
lean_dec(v_x_526_);
v___x_531_ = lean_box(0);
v_isShared_532_ = v_isSharedCheck_552_;
goto v_resetjp_530_;
}
v_resetjp_530_:
{
lean_object* v___x_533_; uint64_t v___x_534_; uint64_t v___x_535_; uint64_t v___x_536_; uint64_t v_fold_537_; uint64_t v___x_538_; uint64_t v___x_539_; uint64_t v___x_540_; size_t v___x_541_; size_t v___x_542_; size_t v___x_543_; size_t v___x_544_; size_t v___x_545_; lean_object* v___x_546_; lean_object* v___x_548_; 
v___x_533_ = lean_array_get_size(v_x_525_);
v___x_534_ = l_Lean_ExprStructEq_hash(v_key_527_);
v___x_535_ = 32ULL;
v___x_536_ = lean_uint64_shift_right(v___x_534_, v___x_535_);
v_fold_537_ = lean_uint64_xor(v___x_534_, v___x_536_);
v___x_538_ = 16ULL;
v___x_539_ = lean_uint64_shift_right(v_fold_537_, v___x_538_);
v___x_540_ = lean_uint64_xor(v_fold_537_, v___x_539_);
v___x_541_ = lean_uint64_to_usize(v___x_540_);
v___x_542_ = lean_usize_of_nat(v___x_533_);
v___x_543_ = ((size_t)1ULL);
v___x_544_ = lean_usize_sub(v___x_542_, v___x_543_);
v___x_545_ = lean_usize_land(v___x_541_, v___x_544_);
v___x_546_ = lean_array_uget_borrowed(v_x_525_, v___x_545_);
lean_inc(v___x_546_);
if (v_isShared_532_ == 0)
{
lean_ctor_set(v___x_531_, 2, v___x_546_);
v___x_548_ = v___x_531_;
goto v_reusejp_547_;
}
else
{
lean_object* v_reuseFailAlloc_551_; 
v_reuseFailAlloc_551_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_551_, 0, v_key_527_);
lean_ctor_set(v_reuseFailAlloc_551_, 1, v_value_528_);
lean_ctor_set(v_reuseFailAlloc_551_, 2, v___x_546_);
v___x_548_ = v_reuseFailAlloc_551_;
goto v_reusejp_547_;
}
v_reusejp_547_:
{
lean_object* v___x_549_; 
v___x_549_ = lean_array_uset(v_x_525_, v___x_545_, v___x_548_);
v_x_525_ = v___x_549_;
v_x_526_ = v_tail_529_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16___redArg(lean_object* v_i_553_, lean_object* v_source_554_, lean_object* v_target_555_){
_start:
{
lean_object* v___x_556_; uint8_t v___x_557_; 
v___x_556_ = lean_array_get_size(v_source_554_);
v___x_557_ = lean_nat_dec_lt(v_i_553_, v___x_556_);
if (v___x_557_ == 0)
{
lean_dec_ref(v_source_554_);
lean_dec(v_i_553_);
return v_target_555_;
}
else
{
lean_object* v_es_558_; lean_object* v___x_559_; lean_object* v_source_560_; lean_object* v_target_561_; lean_object* v___x_562_; lean_object* v___x_563_; 
v_es_558_ = lean_array_fget(v_source_554_, v_i_553_);
v___x_559_ = lean_box(0);
v_source_560_ = lean_array_fset(v_source_554_, v_i_553_, v___x_559_);
v_target_561_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16_spec__23___redArg(v_target_555_, v_es_558_);
v___x_562_ = lean_unsigned_to_nat(1u);
v___x_563_ = lean_nat_add(v_i_553_, v___x_562_);
lean_dec(v_i_553_);
v_i_553_ = v___x_563_;
v_source_554_ = v_source_560_;
v_target_555_ = v_target_561_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4___redArg(lean_object* v_data_565_){
_start:
{
lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v_nbuckets_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; 
v___x_566_ = lean_array_get_size(v_data_565_);
v___x_567_ = lean_unsigned_to_nat(2u);
v_nbuckets_568_ = lean_nat_mul(v___x_566_, v___x_567_);
v___x_569_ = lean_unsigned_to_nat(0u);
v___x_570_ = lean_box(0);
v___x_571_ = lean_mk_array(v_nbuckets_568_, v___x_570_);
v___x_572_ = lean_array_propagate_mark(v_data_565_, v___x_571_);
v___x_573_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16___redArg(v___x_569_, v_data_565_, v___x_572_);
return v___x_573_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__5___redArg(lean_object* v_a_574_, lean_object* v_b_575_, lean_object* v_x_576_){
_start:
{
if (lean_obj_tag(v_x_576_) == 0)
{
lean_dec(v_b_575_);
lean_dec_ref(v_a_574_);
return v_x_576_;
}
else
{
lean_object* v_key_577_; lean_object* v_value_578_; lean_object* v_tail_579_; lean_object* v___x_581_; uint8_t v_isShared_582_; uint8_t v_isSharedCheck_591_; 
v_key_577_ = lean_ctor_get(v_x_576_, 0);
v_value_578_ = lean_ctor_get(v_x_576_, 1);
v_tail_579_ = lean_ctor_get(v_x_576_, 2);
v_isSharedCheck_591_ = !lean_is_exclusive(v_x_576_);
if (v_isSharedCheck_591_ == 0)
{
v___x_581_ = v_x_576_;
v_isShared_582_ = v_isSharedCheck_591_;
goto v_resetjp_580_;
}
else
{
lean_inc(v_tail_579_);
lean_inc(v_value_578_);
lean_inc(v_key_577_);
lean_dec(v_x_576_);
v___x_581_ = lean_box(0);
v_isShared_582_ = v_isSharedCheck_591_;
goto v_resetjp_580_;
}
v_resetjp_580_:
{
uint8_t v___x_583_; 
v___x_583_ = l_Lean_ExprStructEq_beq(v_key_577_, v_a_574_);
if (v___x_583_ == 0)
{
lean_object* v___x_584_; lean_object* v___x_586_; 
v___x_584_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__5___redArg(v_a_574_, v_b_575_, v_tail_579_);
if (v_isShared_582_ == 0)
{
lean_ctor_set(v___x_581_, 2, v___x_584_);
v___x_586_ = v___x_581_;
goto v_reusejp_585_;
}
else
{
lean_object* v_reuseFailAlloc_587_; 
v_reuseFailAlloc_587_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_587_, 0, v_key_577_);
lean_ctor_set(v_reuseFailAlloc_587_, 1, v_value_578_);
lean_ctor_set(v_reuseFailAlloc_587_, 2, v___x_584_);
v___x_586_ = v_reuseFailAlloc_587_;
goto v_reusejp_585_;
}
v_reusejp_585_:
{
return v___x_586_;
}
}
else
{
lean_object* v___x_589_; 
lean_dec(v_value_578_);
lean_dec(v_key_577_);
if (v_isShared_582_ == 0)
{
lean_ctor_set(v___x_581_, 1, v_b_575_);
lean_ctor_set(v___x_581_, 0, v_a_574_);
v___x_589_ = v___x_581_;
goto v_reusejp_588_;
}
else
{
lean_object* v_reuseFailAlloc_590_; 
v_reuseFailAlloc_590_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_590_, 0, v_a_574_);
lean_ctor_set(v_reuseFailAlloc_590_, 1, v_b_575_);
lean_ctor_set(v_reuseFailAlloc_590_, 2, v_tail_579_);
v___x_589_ = v_reuseFailAlloc_590_;
goto v_reusejp_588_;
}
v_reusejp_588_:
{
return v___x_589_;
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3___redArg(lean_object* v_a_592_, lean_object* v_x_593_){
_start:
{
if (lean_obj_tag(v_x_593_) == 0)
{
uint8_t v___x_594_; 
v___x_594_ = 0;
return v___x_594_;
}
else
{
lean_object* v_key_595_; lean_object* v_tail_596_; uint8_t v___x_597_; 
v_key_595_ = lean_ctor_get(v_x_593_, 0);
v_tail_596_ = lean_ctor_get(v_x_593_, 2);
v___x_597_ = l_Lean_ExprStructEq_beq(v_key_595_, v_a_592_);
if (v___x_597_ == 0)
{
v_x_593_ = v_tail_596_;
goto _start;
}
else
{
return v___x_597_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3___redArg___boxed(lean_object* v_a_599_, lean_object* v_x_600_){
_start:
{
uint8_t v_res_601_; lean_object* v_r_602_; 
v_res_601_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3___redArg(v_a_599_, v_x_600_);
lean_dec(v_x_600_);
lean_dec_ref(v_a_599_);
v_r_602_ = lean_box(v_res_601_);
return v_r_602_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1___redArg(lean_object* v_m_603_, lean_object* v_a_604_, lean_object* v_b_605_){
_start:
{
lean_object* v_size_606_; lean_object* v_buckets_607_; lean_object* v___x_609_; uint8_t v_isShared_610_; uint8_t v_isSharedCheck_650_; 
v_size_606_ = lean_ctor_get(v_m_603_, 0);
v_buckets_607_ = lean_ctor_get(v_m_603_, 1);
v_isSharedCheck_650_ = !lean_is_exclusive(v_m_603_);
if (v_isSharedCheck_650_ == 0)
{
v___x_609_ = v_m_603_;
v_isShared_610_ = v_isSharedCheck_650_;
goto v_resetjp_608_;
}
else
{
lean_inc(v_buckets_607_);
lean_inc(v_size_606_);
lean_dec(v_m_603_);
v___x_609_ = lean_box(0);
v_isShared_610_ = v_isSharedCheck_650_;
goto v_resetjp_608_;
}
v_resetjp_608_:
{
lean_object* v___x_611_; uint64_t v___x_612_; uint64_t v___x_613_; uint64_t v___x_614_; uint64_t v_fold_615_; uint64_t v___x_616_; uint64_t v___x_617_; uint64_t v___x_618_; size_t v___x_619_; size_t v___x_620_; size_t v___x_621_; size_t v___x_622_; size_t v___x_623_; lean_object* v_bkt_624_; uint8_t v___x_625_; 
v___x_611_ = lean_array_get_size(v_buckets_607_);
v___x_612_ = l_Lean_ExprStructEq_hash(v_a_604_);
v___x_613_ = 32ULL;
v___x_614_ = lean_uint64_shift_right(v___x_612_, v___x_613_);
v_fold_615_ = lean_uint64_xor(v___x_612_, v___x_614_);
v___x_616_ = 16ULL;
v___x_617_ = lean_uint64_shift_right(v_fold_615_, v___x_616_);
v___x_618_ = lean_uint64_xor(v_fold_615_, v___x_617_);
v___x_619_ = lean_uint64_to_usize(v___x_618_);
v___x_620_ = lean_usize_of_nat(v___x_611_);
v___x_621_ = ((size_t)1ULL);
v___x_622_ = lean_usize_sub(v___x_620_, v___x_621_);
v___x_623_ = lean_usize_land(v___x_619_, v___x_622_);
v_bkt_624_ = lean_array_uget_borrowed(v_buckets_607_, v___x_623_);
v___x_625_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3___redArg(v_a_604_, v_bkt_624_);
if (v___x_625_ == 0)
{
lean_object* v___x_626_; lean_object* v_size_x27_627_; lean_object* v___x_628_; lean_object* v_buckets_x27_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; uint8_t v___x_635_; 
v___x_626_ = lean_unsigned_to_nat(1u);
v_size_x27_627_ = lean_nat_add(v_size_606_, v___x_626_);
lean_dec(v_size_606_);
lean_inc(v_bkt_624_);
v___x_628_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_628_, 0, v_a_604_);
lean_ctor_set(v___x_628_, 1, v_b_605_);
lean_ctor_set(v___x_628_, 2, v_bkt_624_);
v_buckets_x27_629_ = lean_array_uset(v_buckets_607_, v___x_623_, v___x_628_);
v___x_630_ = lean_unsigned_to_nat(4u);
v___x_631_ = lean_nat_mul(v_size_x27_627_, v___x_630_);
v___x_632_ = lean_unsigned_to_nat(3u);
v___x_633_ = lean_nat_div(v___x_631_, v___x_632_);
lean_dec(v___x_631_);
v___x_634_ = lean_array_get_size(v_buckets_x27_629_);
v___x_635_ = lean_nat_dec_le(v___x_633_, v___x_634_);
lean_dec(v___x_633_);
if (v___x_635_ == 0)
{
lean_object* v_val_636_; lean_object* v___x_638_; 
v_val_636_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4___redArg(v_buckets_x27_629_);
if (v_isShared_610_ == 0)
{
lean_ctor_set(v___x_609_, 1, v_val_636_);
lean_ctor_set(v___x_609_, 0, v_size_x27_627_);
v___x_638_ = v___x_609_;
goto v_reusejp_637_;
}
else
{
lean_object* v_reuseFailAlloc_639_; 
v_reuseFailAlloc_639_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_639_, 0, v_size_x27_627_);
lean_ctor_set(v_reuseFailAlloc_639_, 1, v_val_636_);
v___x_638_ = v_reuseFailAlloc_639_;
goto v_reusejp_637_;
}
v_reusejp_637_:
{
return v___x_638_;
}
}
else
{
lean_object* v___x_641_; 
if (v_isShared_610_ == 0)
{
lean_ctor_set(v___x_609_, 1, v_buckets_x27_629_);
lean_ctor_set(v___x_609_, 0, v_size_x27_627_);
v___x_641_ = v___x_609_;
goto v_reusejp_640_;
}
else
{
lean_object* v_reuseFailAlloc_642_; 
v_reuseFailAlloc_642_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_642_, 0, v_size_x27_627_);
lean_ctor_set(v_reuseFailAlloc_642_, 1, v_buckets_x27_629_);
v___x_641_ = v_reuseFailAlloc_642_;
goto v_reusejp_640_;
}
v_reusejp_640_:
{
return v___x_641_;
}
}
}
else
{
lean_object* v___x_643_; lean_object* v_buckets_x27_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_648_; 
lean_inc(v_bkt_624_);
v___x_643_ = lean_box(0);
v_buckets_x27_644_ = lean_array_uset(v_buckets_607_, v___x_623_, v___x_643_);
v___x_645_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__5___redArg(v_a_604_, v_b_605_, v_bkt_624_);
v___x_646_ = lean_array_uset(v_buckets_x27_644_, v___x_623_, v___x_645_);
if (v_isShared_610_ == 0)
{
lean_ctor_set(v___x_609_, 1, v___x_646_);
v___x_648_ = v___x_609_;
goto v_reusejp_647_;
}
else
{
lean_object* v_reuseFailAlloc_649_; 
v_reuseFailAlloc_649_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_649_, 0, v_size_606_);
lean_ctor_set(v_reuseFailAlloc_649_, 1, v___x_646_);
v___x_648_ = v_reuseFailAlloc_649_;
goto v_reusejp_647_;
}
v_reusejp_647_:
{
return v___x_648_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1___redArg(lean_object* v_a_651_, lean_object* v_x_652_){
_start:
{
if (lean_obj_tag(v_x_652_) == 0)
{
lean_object* v___x_653_; 
v___x_653_ = lean_box(0);
return v___x_653_;
}
else
{
lean_object* v_key_654_; lean_object* v_value_655_; lean_object* v_tail_656_; uint8_t v___x_657_; 
v_key_654_ = lean_ctor_get(v_x_652_, 0);
v_value_655_ = lean_ctor_get(v_x_652_, 1);
v_tail_656_ = lean_ctor_get(v_x_652_, 2);
v___x_657_ = l_Lean_ExprStructEq_beq(v_key_654_, v_a_651_);
if (v___x_657_ == 0)
{
v_x_652_ = v_tail_656_;
goto _start;
}
else
{
lean_object* v___x_659_; 
lean_inc(v_value_655_);
v___x_659_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_659_, 0, v_value_655_);
return v___x_659_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1___redArg___boxed(lean_object* v_a_660_, lean_object* v_x_661_){
_start:
{
lean_object* v_res_662_; 
v_res_662_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1___redArg(v_a_660_, v_x_661_);
lean_dec(v_x_661_);
lean_dec_ref(v_a_660_);
return v_res_662_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0___redArg(lean_object* v_m_663_, lean_object* v_a_664_){
_start:
{
lean_object* v_buckets_665_; lean_object* v___x_666_; uint64_t v___x_667_; uint64_t v___x_668_; uint64_t v___x_669_; uint64_t v_fold_670_; uint64_t v___x_671_; uint64_t v___x_672_; uint64_t v___x_673_; size_t v___x_674_; size_t v___x_675_; size_t v___x_676_; size_t v___x_677_; size_t v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; 
v_buckets_665_ = lean_ctor_get(v_m_663_, 1);
v___x_666_ = lean_array_get_size(v_buckets_665_);
v___x_667_ = l_Lean_ExprStructEq_hash(v_a_664_);
v___x_668_ = 32ULL;
v___x_669_ = lean_uint64_shift_right(v___x_667_, v___x_668_);
v_fold_670_ = lean_uint64_xor(v___x_667_, v___x_669_);
v___x_671_ = 16ULL;
v___x_672_ = lean_uint64_shift_right(v_fold_670_, v___x_671_);
v___x_673_ = lean_uint64_xor(v_fold_670_, v___x_672_);
v___x_674_ = lean_uint64_to_usize(v___x_673_);
v___x_675_ = lean_usize_of_nat(v___x_666_);
v___x_676_ = ((size_t)1ULL);
v___x_677_ = lean_usize_sub(v___x_675_, v___x_676_);
v___x_678_ = lean_usize_land(v___x_674_, v___x_677_);
v___x_679_ = lean_array_uget_borrowed(v_buckets_665_, v___x_678_);
v___x_680_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1___redArg(v_a_664_, v___x_679_);
return v___x_680_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0___redArg___boxed(lean_object* v_m_681_, lean_object* v_a_682_){
_start:
{
lean_object* v_res_683_; 
v_res_683_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0___redArg(v_m_681_, v_a_682_);
lean_dec_ref(v_a_682_);
lean_dec_ref(v_m_681_);
return v_res_683_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__8(lean_object* v_as_684_, size_t v_i_685_, size_t v_stop_686_){
_start:
{
uint8_t v___x_687_; 
v___x_687_ = lean_usize_dec_eq(v_i_685_, v_stop_686_);
if (v___x_687_ == 0)
{
lean_object* v___x_688_; uint8_t v___x_689_; 
v___x_688_ = lean_array_uget_borrowed(v_as_684_, v_i_685_);
v___x_689_ = l_Lean_Meta_Simp_Guarded_couldBeInstanceParam(v___x_688_);
if (v___x_689_ == 0)
{
size_t v___x_690_; size_t v___x_691_; 
v___x_690_ = ((size_t)1ULL);
v___x_691_ = lean_usize_add(v_i_685_, v___x_690_);
v_i_685_ = v___x_691_;
goto _start;
}
else
{
return v___x_689_;
}
}
else
{
uint8_t v___x_693_; 
v___x_693_ = 0;
return v___x_693_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__8___boxed(lean_object* v_as_694_, lean_object* v_i_695_, lean_object* v_stop_696_){
_start:
{
size_t v_i_boxed_697_; size_t v_stop_boxed_698_; uint8_t v_res_699_; lean_object* v_r_700_; 
v_i_boxed_697_ = lean_unbox_usize(v_i_695_);
lean_dec(v_i_695_);
v_stop_boxed_698_ = lean_unbox_usize(v_stop_696_);
lean_dec(v_stop_696_);
v_res_699_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__8(v_as_694_, v_i_boxed_697_, v_stop_boxed_698_);
lean_dec_ref(v_as_694_);
v_r_700_ = lean_box(v_res_699_);
return v_r_700_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__11___lam__0(lean_object* v___x_701_, lean_object* v_infos_702_){
_start:
{
lean_object* v___x_703_; uint8_t v___x_704_; 
v___x_703_ = lean_array_get_size(v_infos_702_);
v___x_704_ = lean_nat_dec_lt(v___x_703_, v___x_701_);
if (v___x_704_ == 0)
{
lean_object* v___x_705_; uint8_t v___x_706_; 
v___x_705_ = lean_unsigned_to_nat(0u);
v___x_706_ = lean_nat_dec_lt(v___x_705_, v___x_703_);
if (v___x_706_ == 0)
{
return v___x_706_;
}
else
{
if (v___x_706_ == 0)
{
return v___x_706_;
}
else
{
size_t v___x_707_; size_t v___x_708_; uint8_t v___x_709_; 
v___x_707_ = ((size_t)0ULL);
v___x_708_ = lean_usize_of_nat(v___x_703_);
v___x_709_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__8(v_infos_702_, v___x_707_, v___x_708_);
return v___x_709_;
}
}
}
else
{
return v___x_704_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__11___lam__0___boxed(lean_object* v___x_710_, lean_object* v_infos_711_){
_start:
{
uint8_t v_res_712_; lean_object* v_r_713_; 
v_res_712_ = l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__11___lam__0(v___x_710_, v_infos_711_);
lean_dec_ref(v_infos_711_);
lean_dec(v___x_710_);
v_r_713_ = lean_box(v_res_712_);
return v_r_713_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___redArg(lean_object* v_xs_714_, lean_object* v_ys_715_, lean_object* v_x_716_){
_start:
{
lean_object* v_zero_717_; uint8_t v_isZero_718_; 
v_zero_717_ = lean_unsigned_to_nat(0u);
v_isZero_718_ = lean_nat_dec_eq(v_x_716_, v_zero_717_);
if (v_isZero_718_ == 1)
{
lean_dec(v_x_716_);
return v_isZero_718_;
}
else
{
lean_object* v_one_719_; lean_object* v_n_720_; lean_object* v___x_721_; lean_object* v___x_722_; uint8_t v___x_723_; 
v_one_719_ = lean_unsigned_to_nat(1u);
v_n_720_ = lean_nat_sub(v_x_716_, v_one_719_);
lean_dec(v_x_716_);
v___x_721_ = lean_array_fget_borrowed(v_xs_714_, v_n_720_);
v___x_722_ = lean_array_fget_borrowed(v_ys_715_, v_n_720_);
v___x_723_ = lean_expr_eqv(v___x_721_, v___x_722_);
if (v___x_723_ == 0)
{
lean_dec(v_n_720_);
return v___x_723_;
}
else
{
v_x_716_ = v_n_720_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___redArg___boxed(lean_object* v_xs_725_, lean_object* v_ys_726_, lean_object* v_x_727_){
_start:
{
uint8_t v_res_728_; lean_object* v_r_729_; 
v_res_728_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___redArg(v_xs_725_, v_ys_726_, v_x_727_);
lean_dec_ref(v_ys_726_);
lean_dec_ref(v_xs_725_);
v_r_729_ = lean_box(v_res_728_);
return v_r_729_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__16___redArg___lam__0(lean_object* v_k_730_, lean_object* v___y_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v_b_735_, lean_object* v___y_736_, lean_object* v___y_737_, lean_object* v___y_738_, lean_object* v___y_739_){
_start:
{
lean_object* v___x_741_; 
lean_inc(v___y_739_);
lean_inc_ref(v___y_738_);
lean_inc(v___y_737_);
lean_inc_ref(v___y_736_);
lean_inc(v___y_734_);
lean_inc_ref(v___y_733_);
lean_inc(v___y_732_);
lean_inc(v___y_731_);
v___x_741_ = lean_apply_10(v_k_730_, v_b_735_, v___y_731_, v___y_732_, v___y_733_, v___y_734_, v___y_736_, v___y_737_, v___y_738_, v___y_739_, lean_box(0));
return v___x_741_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__16___redArg___lam__0___boxed(lean_object* v_k_742_, lean_object* v___y_743_, lean_object* v___y_744_, lean_object* v___y_745_, lean_object* v___y_746_, lean_object* v_b_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_, lean_object* v___y_752_){
_start:
{
lean_object* v_res_753_; 
v_res_753_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__16___redArg___lam__0(v_k_742_, v___y_743_, v___y_744_, v___y_745_, v___y_746_, v_b_747_, v___y_748_, v___y_749_, v___y_750_, v___y_751_);
lean_dec(v___y_751_);
lean_dec_ref(v___y_750_);
lean_dec(v___y_749_);
lean_dec_ref(v___y_748_);
lean_dec(v___y_746_);
lean_dec_ref(v___y_745_);
lean_dec(v___y_744_);
lean_dec(v___y_743_);
return v_res_753_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__16___redArg(lean_object* v_name_754_, lean_object* v_type_755_, lean_object* v_val_756_, lean_object* v_k_757_, uint8_t v_nondep_758_, uint8_t v_kind_759_, lean_object* v___y_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_, lean_object* v___y_764_, lean_object* v___y_765_, lean_object* v___y_766_, lean_object* v___y_767_){
_start:
{
lean_object* v___f_769_; lean_object* v___x_770_; 
lean_inc(v___y_763_);
lean_inc_ref(v___y_762_);
lean_inc(v___y_761_);
lean_inc(v___y_760_);
v___f_769_ = lean_alloc_closure((void*)(l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__16___redArg___lam__0___boxed), 11, 5);
lean_closure_set(v___f_769_, 0, v_k_757_);
lean_closure_set(v___f_769_, 1, v___y_760_);
lean_closure_set(v___f_769_, 2, v___y_761_);
lean_closure_set(v___f_769_, 3, v___y_762_);
lean_closure_set(v___f_769_, 4, v___y_763_);
v___x_770_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_754_, v_type_755_, v_val_756_, v___f_769_, v_nondep_758_, v_kind_759_, v___y_764_, v___y_765_, v___y_766_, v___y_767_);
if (lean_obj_tag(v___x_770_) == 0)
{
return v___x_770_;
}
else
{
lean_object* v_a_771_; lean_object* v___x_773_; uint8_t v_isShared_774_; uint8_t v_isSharedCheck_778_; 
v_a_771_ = lean_ctor_get(v___x_770_, 0);
v_isSharedCheck_778_ = !lean_is_exclusive(v___x_770_);
if (v_isSharedCheck_778_ == 0)
{
v___x_773_ = v___x_770_;
v_isShared_774_ = v_isSharedCheck_778_;
goto v_resetjp_772_;
}
else
{
lean_inc(v_a_771_);
lean_dec(v___x_770_);
v___x_773_ = lean_box(0);
v_isShared_774_ = v_isSharedCheck_778_;
goto v_resetjp_772_;
}
v_resetjp_772_:
{
lean_object* v___x_776_; 
if (v_isShared_774_ == 0)
{
v___x_776_ = v___x_773_;
goto v_reusejp_775_;
}
else
{
lean_object* v_reuseFailAlloc_777_; 
v_reuseFailAlloc_777_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_777_, 0, v_a_771_);
v___x_776_ = v_reuseFailAlloc_777_;
goto v_reusejp_775_;
}
v_reusejp_775_:
{
return v___x_776_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__16___redArg___boxed(lean_object* v_name_779_, lean_object* v_type_780_, lean_object* v_val_781_, lean_object* v_k_782_, lean_object* v_nondep_783_, lean_object* v_kind_784_, lean_object* v___y_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_){
_start:
{
uint8_t v_nondep_boxed_794_; uint8_t v_kind_boxed_795_; lean_object* v_res_796_; 
v_nondep_boxed_794_ = lean_unbox(v_nondep_783_);
v_kind_boxed_795_ = lean_unbox(v_kind_784_);
v_res_796_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__16___redArg(v_name_779_, v_type_780_, v_val_781_, v_k_782_, v_nondep_boxed_794_, v_kind_boxed_795_, v___y_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_, v___y_790_, v___y_791_, v___y_792_);
lean_dec(v___y_792_);
lean_dec_ref(v___y_791_);
lean_dec(v___y_790_);
lean_dec_ref(v___y_789_);
lean_dec(v___y_788_);
lean_dec_ref(v___y_787_);
lean_dec(v___y_786_);
lean_dec(v___y_785_);
return v_res_796_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren_spec__5(lean_object* v_msg_797_){
_start:
{
lean_object* v___x_798_; lean_object* v___x_799_; 
v___x_798_ = l_Lean_instInhabitedExpr;
v___x_799_ = lean_panic_fn_borrowed(v___x_798_, v_msg_797_);
return v___x_799_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__3(void){
_start:
{
lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; 
v___x_803_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__2));
v___x_804_ = lean_unsigned_to_nat(27u);
v___x_805_ = lean_unsigned_to_nat(2082u);
v___x_806_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__1));
v___x_807_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__0));
v___x_808_ = l_mkPanicMessageWithDecl(v___x_807_, v___x_806_, v___x_805_, v___x_804_, v___x_803_);
return v___x_808_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0(lean_object* v_w_809_, lean_object* v_fvars_810_, lean_object* v_eInst_811_, lean_object* v_t_812_, lean_object* v_v_813_, lean_object* v___y_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_){
_start:
{
lean_object* v___y_820_; 
if (lean_obj_tag(v_eInst_811_) == 8)
{
lean_object* v_declName_825_; lean_object* v_type_826_; lean_object* v_value_827_; lean_object* v_body_828_; uint8_t v_nondep_829_; lean_object* v___x_830_; size_t v___x_831_; size_t v___x_832_; uint8_t v___x_833_; 
v_declName_825_ = lean_ctor_get(v_eInst_811_, 0);
v_type_826_ = lean_ctor_get(v_eInst_811_, 1);
v_value_827_ = lean_ctor_get(v_eInst_811_, 2);
v_body_828_ = lean_ctor_get(v_eInst_811_, 3);
v_nondep_829_ = lean_ctor_get_uint8(v_eInst_811_, sizeof(void*)*4 + 8);
v___x_830_ = l_Lean_Expr_letBody_x21(v_eInst_811_);
v___x_831_ = lean_ptr_addr(v_type_826_);
v___x_832_ = lean_ptr_addr(v_t_812_);
v___x_833_ = lean_usize_dec_eq(v___x_831_, v___x_832_);
if (v___x_833_ == 0)
{
lean_object* v___x_834_; 
lean_inc(v_declName_825_);
lean_dec_ref_known(v_eInst_811_, 4);
v___x_834_ = l_Lean_Expr_letE___override(v_declName_825_, v_t_812_, v_v_813_, v___x_830_, v_nondep_829_);
v___y_820_ = v___x_834_;
goto v___jp_819_;
}
else
{
size_t v___x_835_; size_t v___x_836_; uint8_t v___x_837_; 
v___x_835_ = lean_ptr_addr(v_value_827_);
v___x_836_ = lean_ptr_addr(v_v_813_);
v___x_837_ = lean_usize_dec_eq(v___x_835_, v___x_836_);
if (v___x_837_ == 0)
{
lean_object* v___x_838_; 
lean_inc(v_declName_825_);
lean_dec_ref_known(v_eInst_811_, 4);
v___x_838_ = l_Lean_Expr_letE___override(v_declName_825_, v_t_812_, v_v_813_, v___x_830_, v_nondep_829_);
v___y_820_ = v___x_838_;
goto v___jp_819_;
}
else
{
size_t v___x_839_; size_t v___x_840_; uint8_t v___x_841_; 
v___x_839_ = lean_ptr_addr(v_body_828_);
v___x_840_ = lean_ptr_addr(v___x_830_);
v___x_841_ = lean_usize_dec_eq(v___x_839_, v___x_840_);
if (v___x_841_ == 0)
{
lean_object* v___x_842_; 
lean_inc(v_declName_825_);
lean_dec_ref_known(v_eInst_811_, 4);
v___x_842_ = l_Lean_Expr_letE___override(v_declName_825_, v_t_812_, v_v_813_, v___x_830_, v_nondep_829_);
v___y_820_ = v___x_842_;
goto v___jp_819_;
}
else
{
lean_dec_ref(v___x_830_);
lean_dec_ref(v_v_813_);
lean_dec_ref(v_t_812_);
v___y_820_ = v_eInst_811_;
goto v___jp_819_;
}
}
}
}
else
{
lean_object* v___x_843_; lean_object* v___x_844_; 
lean_dec_ref(v_v_813_);
lean_dec_ref(v_t_812_);
lean_dec_ref(v_eInst_811_);
v___x_843_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__3, &l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__3);
v___x_844_ = l_panic___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren_spec__5(v___x_843_);
v___y_820_ = v___x_844_;
goto v___jp_819_;
}
v___jp_819_:
{
uint8_t v_usedLetOnly_821_; uint8_t v___x_822_; uint8_t v___x_823_; lean_object* v___x_824_; 
v_usedLetOnly_821_ = lean_ctor_get_uint8(v_w_809_, sizeof(void*)*2);
v___x_822_ = 0;
v___x_823_ = 1;
v___x_824_ = l_Lean_Meta_mkLetFVars(v_fvars_810_, v___y_820_, v_usedLetOnly_821_, v___x_822_, v___x_823_, v___y_814_, v___y_815_, v___y_816_, v___y_817_);
return v___x_824_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___boxed(lean_object* v_w_845_, lean_object* v_fvars_846_, lean_object* v_eInst_847_, lean_object* v_t_848_, lean_object* v_v_849_, lean_object* v___y_850_, lean_object* v___y_851_, lean_object* v___y_852_, lean_object* v___y_853_, lean_object* v___y_854_){
_start:
{
lean_object* v_res_855_; 
v_res_855_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0(v_w_845_, v_fvars_846_, v_eInst_847_, v_t_848_, v_v_849_, v___y_850_, v___y_851_, v___y_852_, v___y_853_);
lean_dec(v___y_853_);
lean_dec_ref(v___y_852_);
lean_dec(v___y_851_);
lean_dec_ref(v___y_850_);
lean_dec_ref(v_fvars_846_);
lean_dec_ref(v_w_845_);
return v_res_855_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__2(lean_object* v_rebuild_856_, lean_object* v_a_857_, lean_object* v_v_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_){
_start:
{
lean_object* v___x_864_; 
lean_inc(v___y_862_);
lean_inc_ref(v___y_861_);
lean_inc(v___y_860_);
lean_inc_ref(v___y_859_);
v___x_864_ = lean_apply_7(v_rebuild_856_, v_a_857_, v_v_858_, v___y_859_, v___y_860_, v___y_861_, v___y_862_, lean_box(0));
return v___x_864_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__2___boxed(lean_object* v_rebuild_865_, lean_object* v_a_866_, lean_object* v_v_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_, lean_object* v___y_872_){
_start:
{
lean_object* v_res_873_; 
v_res_873_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__2(v_rebuild_865_, v_a_866_, v_v_867_, v___y_868_, v___y_869_, v___y_870_, v___y_871_);
lean_dec(v___y_871_);
lean_dec_ref(v___y_870_);
lean_dec(v___y_869_);
lean_dec_ref(v___y_868_);
return v_res_873_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__1(lean_object* v_rebuild_874_, lean_object* v_v_875_, lean_object* v_t_876_, lean_object* v___y_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_){
_start:
{
lean_object* v___x_882_; 
lean_inc(v___y_880_);
lean_inc_ref(v___y_879_);
lean_inc(v___y_878_);
lean_inc_ref(v___y_877_);
v___x_882_ = lean_apply_7(v_rebuild_874_, v_t_876_, v_v_875_, v___y_877_, v___y_878_, v___y_879_, v___y_880_, lean_box(0));
return v___x_882_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__1___boxed(lean_object* v_rebuild_883_, lean_object* v_v_884_, lean_object* v_t_885_, lean_object* v___y_886_, lean_object* v___y_887_, lean_object* v___y_888_, lean_object* v___y_889_, lean_object* v___y_890_){
_start:
{
lean_object* v_res_891_; 
v_res_891_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__1(v_rebuild_883_, v_v_884_, v_t_885_, v___y_886_, v___y_887_, v___y_888_, v___y_889_);
lean_dec(v___y_889_);
lean_dec_ref(v___y_888_);
lean_dec(v___y_887_);
lean_dec_ref(v___y_886_);
return v_res_891_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__4(lean_object* v_w_892_, lean_object* v_fvars_893_, lean_object* v_b_894_, lean_object* v___y_895_, lean_object* v___y_896_, lean_object* v___y_897_, lean_object* v___y_898_){
_start:
{
uint8_t v_usedLetOnly_900_; uint8_t v___x_901_; uint8_t v___x_902_; lean_object* v___x_903_; 
v_usedLetOnly_900_ = lean_ctor_get_uint8(v_w_892_, sizeof(void*)*2);
v___x_901_ = 0;
v___x_902_ = 1;
v___x_903_ = l_Lean_Meta_mkLetFVars(v_fvars_893_, v_b_894_, v_usedLetOnly_900_, v___x_901_, v___x_902_, v___y_895_, v___y_896_, v___y_897_, v___y_898_);
return v___x_903_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__4___boxed(lean_object* v_w_904_, lean_object* v_fvars_905_, lean_object* v_b_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_){
_start:
{
lean_object* v_res_912_; 
v_res_912_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__4(v_w_904_, v_fvars_905_, v_b_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_);
lean_dec(v___y_910_);
lean_dec_ref(v___y_909_);
lean_dec(v___y_908_);
lean_dec_ref(v___y_907_);
lean_dec_ref(v_fvars_905_);
lean_dec_ref(v_w_904_);
return v_res_912_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__0(lean_object* v_expr_913_, lean_object* v_data_914_, lean_object* v_e_915_, lean_object* v_b_916_, lean_object* v___y_917_, lean_object* v___y_918_, lean_object* v___y_919_, lean_object* v___y_920_){
_start:
{
size_t v___x_922_; size_t v___x_923_; uint8_t v___x_924_; 
v___x_922_ = lean_ptr_addr(v_expr_913_);
v___x_923_ = lean_ptr_addr(v_b_916_);
v___x_924_ = lean_usize_dec_eq(v___x_922_, v___x_923_);
if (v___x_924_ == 0)
{
lean_object* v___x_925_; lean_object* v___x_926_; 
lean_dec_ref(v_e_915_);
v___x_925_ = l_Lean_Expr_mdata___override(v_data_914_, v_b_916_);
v___x_926_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_926_, 0, v___x_925_);
return v___x_926_;
}
else
{
lean_object* v___x_927_; 
lean_dec_ref(v_b_916_);
lean_dec(v_data_914_);
v___x_927_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_927_, 0, v_e_915_);
return v___x_927_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__0___boxed(lean_object* v_expr_928_, lean_object* v_data_929_, lean_object* v_e_930_, lean_object* v_b_931_, lean_object* v___y_932_, lean_object* v___y_933_, lean_object* v___y_934_, lean_object* v___y_935_, lean_object* v___y_936_){
_start:
{
lean_object* v_res_937_; 
v_res_937_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__0(v_expr_928_, v_data_929_, v_e_930_, v_b_931_, v___y_932_, v___y_933_, v___y_934_, v___y_935_);
lean_dec(v___y_935_);
lean_dec_ref(v___y_934_);
lean_dec(v___y_933_);
lean_dec_ref(v___y_932_);
lean_dec_ref(v_expr_928_);
return v_res_937_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__2(void){
_start:
{
lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; 
v___x_940_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__1));
v___x_941_ = lean_unsigned_to_nat(20u);
v___x_942_ = lean_unsigned_to_nat(2060u);
v___x_943_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__0));
v___x_944_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__0));
v___x_945_ = l_mkPanicMessageWithDecl(v___x_944_, v___x_943_, v___x_942_, v___x_941_, v___x_940_);
return v___x_945_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0(lean_object* v_fvars_946_, lean_object* v_eInst_947_, lean_object* v_d_948_, lean_object* v___y_949_, lean_object* v___y_950_, lean_object* v___y_951_, lean_object* v___y_952_){
_start:
{
lean_object* v___y_955_; 
if (lean_obj_tag(v_eInst_947_) == 6)
{
lean_object* v_binderName_960_; lean_object* v_binderType_961_; lean_object* v_body_962_; uint8_t v_binderInfo_963_; lean_object* v___x_964_; size_t v___x_965_; size_t v___x_966_; uint8_t v___x_967_; 
v_binderName_960_ = lean_ctor_get(v_eInst_947_, 0);
v_binderType_961_ = lean_ctor_get(v_eInst_947_, 1);
v_body_962_ = lean_ctor_get(v_eInst_947_, 2);
v_binderInfo_963_ = lean_ctor_get_uint8(v_eInst_947_, sizeof(void*)*3 + 8);
v___x_964_ = l_Lean_Expr_bindingBody_x21(v_eInst_947_);
v___x_965_ = lean_ptr_addr(v_binderType_961_);
v___x_966_ = lean_ptr_addr(v_d_948_);
v___x_967_ = lean_usize_dec_eq(v___x_965_, v___x_966_);
if (v___x_967_ == 0)
{
lean_object* v___x_968_; 
lean_inc(v_binderName_960_);
lean_dec_ref_known(v_eInst_947_, 3);
v___x_968_ = l_Lean_Expr_lam___override(v_binderName_960_, v_d_948_, v___x_964_, v_binderInfo_963_);
v___y_955_ = v___x_968_;
goto v___jp_954_;
}
else
{
size_t v___x_969_; size_t v___x_970_; uint8_t v___x_971_; 
v___x_969_ = lean_ptr_addr(v_body_962_);
v___x_970_ = lean_ptr_addr(v___x_964_);
v___x_971_ = lean_usize_dec_eq(v___x_969_, v___x_970_);
if (v___x_971_ == 0)
{
lean_object* v___x_972_; 
lean_inc(v_binderName_960_);
lean_dec_ref_known(v_eInst_947_, 3);
v___x_972_ = l_Lean_Expr_lam___override(v_binderName_960_, v_d_948_, v___x_964_, v_binderInfo_963_);
v___y_955_ = v___x_972_;
goto v___jp_954_;
}
else
{
uint8_t v___x_973_; 
v___x_973_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_963_, v_binderInfo_963_);
if (v___x_973_ == 0)
{
lean_object* v___x_974_; 
lean_inc(v_binderName_960_);
lean_dec_ref_known(v_eInst_947_, 3);
v___x_974_ = l_Lean_Expr_lam___override(v_binderName_960_, v_d_948_, v___x_964_, v_binderInfo_963_);
v___y_955_ = v___x_974_;
goto v___jp_954_;
}
else
{
lean_dec_ref(v___x_964_);
lean_dec_ref(v_d_948_);
v___y_955_ = v_eInst_947_;
goto v___jp_954_;
}
}
}
}
else
{
lean_object* v___x_975_; lean_object* v___x_976_; 
lean_dec_ref(v_d_948_);
lean_dec_ref(v_eInst_947_);
v___x_975_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__2, &l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__2_once, _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__2);
v___x_976_ = l_panic___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren_spec__5(v___x_975_);
v___y_955_ = v___x_976_;
goto v___jp_954_;
}
v___jp_954_:
{
uint8_t v___x_956_; uint8_t v___x_957_; uint8_t v___x_958_; lean_object* v___x_959_; 
v___x_956_ = 0;
v___x_957_ = 1;
v___x_958_ = 1;
v___x_959_ = l_Lean_Meta_mkLambdaFVars(v_fvars_946_, v___y_955_, v___x_956_, v___x_957_, v___x_956_, v___x_957_, v___x_958_, v___y_949_, v___y_950_, v___y_951_, v___y_952_);
return v___x_959_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___boxed(lean_object* v_fvars_977_, lean_object* v_eInst_978_, lean_object* v_d_979_, lean_object* v___y_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_){
_start:
{
lean_object* v_res_985_; 
v_res_985_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0(v_fvars_977_, v_eInst_978_, v_d_979_, v___y_980_, v___y_981_, v___y_982_, v___y_983_);
lean_dec(v___y_983_);
lean_dec_ref(v___y_982_);
lean_dec(v___y_981_);
lean_dec_ref(v___y_980_);
lean_dec_ref(v_fvars_977_);
return v_res_985_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__18___redArg(lean_object* v_name_986_, uint8_t v_bi_987_, lean_object* v_type_988_, lean_object* v_k_989_, uint8_t v_kind_990_, lean_object* v___y_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_){
_start:
{
lean_object* v___f_1000_; lean_object* v___x_1001_; 
lean_inc(v___y_994_);
lean_inc_ref(v___y_993_);
lean_inc(v___y_992_);
lean_inc(v___y_991_);
v___f_1000_ = lean_alloc_closure((void*)(l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__16___redArg___lam__0___boxed), 11, 5);
lean_closure_set(v___f_1000_, 0, v_k_989_);
lean_closure_set(v___f_1000_, 1, v___y_991_);
lean_closure_set(v___f_1000_, 2, v___y_992_);
lean_closure_set(v___f_1000_, 3, v___y_993_);
lean_closure_set(v___f_1000_, 4, v___y_994_);
v___x_1001_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_986_, v_bi_987_, v_type_988_, v___f_1000_, v_kind_990_, v___y_995_, v___y_996_, v___y_997_, v___y_998_);
if (lean_obj_tag(v___x_1001_) == 0)
{
return v___x_1001_;
}
else
{
lean_object* v_a_1002_; lean_object* v___x_1004_; uint8_t v_isShared_1005_; uint8_t v_isSharedCheck_1009_; 
v_a_1002_ = lean_ctor_get(v___x_1001_, 0);
v_isSharedCheck_1009_ = !lean_is_exclusive(v___x_1001_);
if (v_isSharedCheck_1009_ == 0)
{
v___x_1004_ = v___x_1001_;
v_isShared_1005_ = v_isSharedCheck_1009_;
goto v_resetjp_1003_;
}
else
{
lean_inc(v_a_1002_);
lean_dec(v___x_1001_);
v___x_1004_ = lean_box(0);
v_isShared_1005_ = v_isSharedCheck_1009_;
goto v_resetjp_1003_;
}
v_resetjp_1003_:
{
lean_object* v___x_1007_; 
if (v_isShared_1005_ == 0)
{
v___x_1007_ = v___x_1004_;
goto v_reusejp_1006_;
}
else
{
lean_object* v_reuseFailAlloc_1008_; 
v_reuseFailAlloc_1008_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1008_, 0, v_a_1002_);
v___x_1007_ = v_reuseFailAlloc_1008_;
goto v_reusejp_1006_;
}
v_reusejp_1006_:
{
return v___x_1007_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__18___redArg___boxed(lean_object* v_name_1010_, lean_object* v_bi_1011_, lean_object* v_type_1012_, lean_object* v_k_1013_, lean_object* v_kind_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_){
_start:
{
uint8_t v_bi_boxed_1024_; uint8_t v_kind_boxed_1025_; lean_object* v_res_1026_; 
v_bi_boxed_1024_ = lean_unbox(v_bi_1011_);
v_kind_boxed_1025_ = lean_unbox(v_kind_1014_);
v_res_1026_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__18___redArg(v_name_1010_, v_bi_boxed_1024_, v_type_1012_, v_k_1013_, v_kind_boxed_1025_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_, v___y_1022_);
lean_dec(v___y_1022_);
lean_dec_ref(v___y_1021_);
lean_dec(v___y_1020_);
lean_dec_ref(v___y_1019_);
lean_dec(v___y_1018_);
lean_dec_ref(v___y_1017_);
lean_dec(v___y_1016_);
lean_dec(v___y_1015_);
return v_res_1026_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__2(lean_object* v_w_1027_, lean_object* v_fvars_1028_, lean_object* v_b_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_){
_start:
{
uint8_t v_usedLetOnly_1035_; uint8_t v___x_1036_; uint8_t v___x_1037_; uint8_t v___x_1038_; lean_object* v___x_1039_; 
v_usedLetOnly_1035_ = lean_ctor_get_uint8(v_w_1027_, sizeof(void*)*2);
v___x_1036_ = 0;
v___x_1037_ = 1;
v___x_1038_ = 1;
v___x_1039_ = l_Lean_Meta_mkLambdaFVars(v_fvars_1028_, v_b_1029_, v___x_1036_, v_usedLetOnly_1035_, v___x_1036_, v___x_1037_, v___x_1038_, v___y_1030_, v___y_1031_, v___y_1032_, v___y_1033_);
return v___x_1039_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__2___boxed(lean_object* v_w_1040_, lean_object* v_fvars_1041_, lean_object* v_b_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_){
_start:
{
lean_object* v_res_1048_; 
v_res_1048_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__2(v_w_1040_, v_fvars_1041_, v_b_1042_, v___y_1043_, v___y_1044_, v___y_1045_, v___y_1046_);
lean_dec(v___y_1046_);
lean_dec_ref(v___y_1045_);
lean_dec(v___y_1044_);
lean_dec_ref(v___y_1043_);
lean_dec_ref(v_fvars_1041_);
lean_dec_ref(v_w_1040_);
return v_res_1048_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__1(lean_object* v_struct_1049_, lean_object* v_typeName_1050_, lean_object* v_idx_1051_, lean_object* v_e_1052_, lean_object* v_b_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_){
_start:
{
size_t v___x_1059_; size_t v___x_1060_; uint8_t v___x_1061_; 
v___x_1059_ = lean_ptr_addr(v_struct_1049_);
v___x_1060_ = lean_ptr_addr(v_b_1053_);
v___x_1061_ = lean_usize_dec_eq(v___x_1059_, v___x_1060_);
if (v___x_1061_ == 0)
{
lean_object* v___x_1062_; lean_object* v___x_1063_; 
lean_dec_ref(v_e_1052_);
v___x_1062_ = l_Lean_Expr_proj___override(v_typeName_1050_, v_idx_1051_, v_b_1053_);
v___x_1063_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1063_, 0, v___x_1062_);
return v___x_1063_;
}
else
{
lean_object* v___x_1064_; 
lean_dec_ref(v_b_1053_);
lean_dec(v_idx_1051_);
lean_dec(v_typeName_1050_);
v___x_1064_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1064_, 0, v_e_1052_);
return v___x_1064_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__1___boxed(lean_object* v_struct_1065_, lean_object* v_typeName_1066_, lean_object* v_idx_1067_, lean_object* v_e_1068_, lean_object* v_b_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_){
_start:
{
lean_object* v_res_1075_; 
v_res_1075_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__1(v_struct_1065_, v_typeName_1066_, v_idx_1067_, v_e_1068_, v_b_1069_, v___y_1070_, v___y_1071_, v___y_1072_, v___y_1073_);
lean_dec(v___y_1073_);
lean_dec_ref(v___y_1072_);
lean_dec(v___y_1071_);
lean_dec_ref(v___y_1070_);
lean_dec_ref(v_struct_1065_);
return v_res_1075_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__2(lean_object* v_w_1076_, lean_object* v_fvars_1077_, lean_object* v_b_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_){
_start:
{
uint8_t v_usedLetOnly_1084_; uint8_t v___x_1085_; uint8_t v___x_1086_; uint8_t v___x_1087_; lean_object* v___x_1088_; 
v_usedLetOnly_1084_ = lean_ctor_get_uint8(v_w_1076_, sizeof(void*)*2);
v___x_1085_ = 0;
v___x_1086_ = 1;
v___x_1087_ = 1;
v___x_1088_ = l_Lean_Meta_mkForallFVars(v_fvars_1077_, v_b_1078_, v___x_1085_, v_usedLetOnly_1084_, v___x_1086_, v___x_1087_, v___y_1079_, v___y_1080_, v___y_1081_, v___y_1082_);
return v___x_1088_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__2___boxed(lean_object* v_w_1089_, lean_object* v_fvars_1090_, lean_object* v_b_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_){
_start:
{
lean_object* v_res_1097_; 
v_res_1097_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__2(v_w_1089_, v_fvars_1090_, v_b_1091_, v___y_1092_, v___y_1093_, v___y_1094_, v___y_1095_);
lean_dec(v___y_1095_);
lean_dec_ref(v___y_1094_);
lean_dec(v___y_1093_);
lean_dec_ref(v___y_1092_);
lean_dec_ref(v_fvars_1090_);
lean_dec_ref(v_w_1089_);
return v_res_1097_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__2(void){
_start:
{
lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; 
v___x_1100_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__1));
v___x_1101_ = lean_unsigned_to_nat(24u);
v___x_1102_ = lean_unsigned_to_nat(2040u);
v___x_1103_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__0));
v___x_1104_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__0));
v___x_1105_ = l_mkPanicMessageWithDecl(v___x_1104_, v___x_1103_, v___x_1102_, v___x_1101_, v___x_1100_);
return v___x_1105_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0(lean_object* v_fvars_1106_, lean_object* v_eInst_1107_, lean_object* v_d_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_){
_start:
{
lean_object* v___y_1115_; 
if (lean_obj_tag(v_eInst_1107_) == 7)
{
lean_object* v_binderName_1120_; lean_object* v_binderType_1121_; lean_object* v_body_1122_; uint8_t v_binderInfo_1123_; lean_object* v___x_1124_; size_t v___x_1125_; size_t v___x_1126_; uint8_t v___x_1127_; 
v_binderName_1120_ = lean_ctor_get(v_eInst_1107_, 0);
v_binderType_1121_ = lean_ctor_get(v_eInst_1107_, 1);
v_body_1122_ = lean_ctor_get(v_eInst_1107_, 2);
v_binderInfo_1123_ = lean_ctor_get_uint8(v_eInst_1107_, sizeof(void*)*3 + 8);
v___x_1124_ = l_Lean_Expr_bindingBody_x21(v_eInst_1107_);
v___x_1125_ = lean_ptr_addr(v_binderType_1121_);
v___x_1126_ = lean_ptr_addr(v_d_1108_);
v___x_1127_ = lean_usize_dec_eq(v___x_1125_, v___x_1126_);
if (v___x_1127_ == 0)
{
lean_object* v___x_1128_; 
lean_inc(v_binderName_1120_);
lean_dec_ref_known(v_eInst_1107_, 3);
v___x_1128_ = l_Lean_Expr_forallE___override(v_binderName_1120_, v_d_1108_, v___x_1124_, v_binderInfo_1123_);
v___y_1115_ = v___x_1128_;
goto v___jp_1114_;
}
else
{
size_t v___x_1129_; size_t v___x_1130_; uint8_t v___x_1131_; 
v___x_1129_ = lean_ptr_addr(v_body_1122_);
v___x_1130_ = lean_ptr_addr(v___x_1124_);
v___x_1131_ = lean_usize_dec_eq(v___x_1129_, v___x_1130_);
if (v___x_1131_ == 0)
{
lean_object* v___x_1132_; 
lean_inc(v_binderName_1120_);
lean_dec_ref_known(v_eInst_1107_, 3);
v___x_1132_ = l_Lean_Expr_forallE___override(v_binderName_1120_, v_d_1108_, v___x_1124_, v_binderInfo_1123_);
v___y_1115_ = v___x_1132_;
goto v___jp_1114_;
}
else
{
uint8_t v___x_1133_; 
v___x_1133_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1123_, v_binderInfo_1123_);
if (v___x_1133_ == 0)
{
lean_object* v___x_1134_; 
lean_inc(v_binderName_1120_);
lean_dec_ref_known(v_eInst_1107_, 3);
v___x_1134_ = l_Lean_Expr_forallE___override(v_binderName_1120_, v_d_1108_, v___x_1124_, v_binderInfo_1123_);
v___y_1115_ = v___x_1134_;
goto v___jp_1114_;
}
else
{
lean_dec_ref(v___x_1124_);
lean_dec_ref(v_d_1108_);
v___y_1115_ = v_eInst_1107_;
goto v___jp_1114_;
}
}
}
}
else
{
lean_object* v___x_1135_; lean_object* v___x_1136_; 
lean_dec_ref(v_d_1108_);
lean_dec_ref(v_eInst_1107_);
v___x_1135_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__2, &l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__2_once, _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__2);
v___x_1136_ = l_panic___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren_spec__5(v___x_1135_);
v___y_1115_ = v___x_1136_;
goto v___jp_1114_;
}
v___jp_1114_:
{
uint8_t v___x_1116_; uint8_t v___x_1117_; uint8_t v___x_1118_; lean_object* v___x_1119_; 
v___x_1116_ = 0;
v___x_1117_ = 1;
v___x_1118_ = 1;
v___x_1119_ = l_Lean_Meta_mkForallFVars(v_fvars_1106_, v___y_1115_, v___x_1116_, v___x_1117_, v___x_1117_, v___x_1118_, v___y_1109_, v___y_1110_, v___y_1111_, v___y_1112_);
return v___x_1119_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___boxed(lean_object* v_fvars_1137_, lean_object* v_eInst_1138_, lean_object* v_d_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_){
_start:
{
lean_object* v_res_1145_; 
v_res_1145_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0(v_fvars_1137_, v_eInst_1138_, v_d_1139_, v___y_1140_, v___y_1141_, v___y_1142_, v___y_1143_);
lean_dec(v___y_1143_);
lean_dec_ref(v___y_1142_);
lean_dec(v___y_1141_);
lean_dec_ref(v___y_1140_);
lean_dec_ref(v_fvars_1137_);
return v_res_1145_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__3(void){
_start:
{
lean_object* v___x_1151_; lean_object* v___x_1152_; 
v___x_1151_ = l_Lean_maxRecDepthErrorMessage;
v___x_1152_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1152_, 0, v___x_1151_);
return v___x_1152_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__4(void){
_start:
{
lean_object* v___x_1153_; lean_object* v___x_1154_; 
v___x_1153_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__3);
v___x_1154_ = l_Lean_MessageData_ofFormat(v___x_1153_);
return v___x_1154_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__5(void){
_start:
{
lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; 
v___x_1155_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__4);
v___x_1156_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__2));
v___x_1157_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1157_, 0, v___x_1156_);
lean_ctor_set(v___x_1157_, 1, v___x_1155_);
return v___x_1157_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg(lean_object* v_ref_1158_){
_start:
{
lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; 
v___x_1160_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__5);
v___x_1161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1161_, 0, v_ref_1158_);
lean_ctor_set(v___x_1161_, 1, v___x_1160_);
v___x_1162_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1162_, 0, v___x_1161_);
return v___x_1162_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___boxed(lean_object* v_ref_1163_, lean_object* v___y_1164_){
_start:
{
lean_object* v_res_1165_; 
v_res_1165_ = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg(v_ref_1163_);
return v_res_1165_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__1___boxed(lean_object* v_fvars_1166_, lean_object* v_w_1167_, lean_object* v_guard_x3f_1168_, lean_object* v_body_1169_, lean_object* v___x_1170_, lean_object* v_x_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_){
_start:
{
lean_object* v_res_1181_; 
v_res_1181_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__1(v_fvars_1166_, v_w_1167_, v_guard_x3f_1168_, v_body_1169_, v___x_1170_, v_x_1171_, v___y_1172_, v___y_1173_, v___y_1174_, v___y_1175_, v___y_1176_, v___y_1177_, v___y_1178_, v___y_1179_);
lean_dec(v___y_1179_);
lean_dec_ref(v___y_1178_);
lean_dec(v___y_1177_);
lean_dec_ref(v___y_1176_);
lean_dec(v___y_1175_);
lean_dec_ref(v___y_1174_);
lean_dec(v___y_1173_);
lean_dec(v___y_1172_);
lean_dec(v___x_1170_);
return v_res_1181_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___boxed(lean_object* v_w_1185_, lean_object* v_guard_x3f_1186_, lean_object* v_fvars_1187_, lean_object* v_e_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_, lean_object* v_a_1194_, lean_object* v_a_1195_, lean_object* v_a_1196_, lean_object* v_a_1197_){
_start:
{
lean_object* v_res_1198_; 
v_res_1198_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda(v_w_1185_, v_guard_x3f_1186_, v_fvars_1187_, v_e_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_, v_a_1196_);
lean_dec(v_a_1196_);
lean_dec_ref(v_a_1195_);
lean_dec(v_a_1194_);
lean_dec_ref(v_a_1193_);
lean_dec(v_a_1192_);
lean_dec_ref(v_a_1191_);
lean_dec(v_a_1190_);
lean_dec(v_a_1189_);
return v_res_1198_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__1(lean_object* v_fvars_1199_, lean_object* v_w_1200_, lean_object* v_guard_x3f_1201_, lean_object* v_body_1202_, lean_object* v___x_1203_, lean_object* v_x_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_){
_start:
{
lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v___x_1216_; 
v___x_1214_ = lean_array_push(v_fvars_1199_, v_x_1204_);
v___x_1215_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___boxed), 13, 4);
lean_closure_set(v___x_1215_, 0, v_w_1200_);
lean_closure_set(v___x_1215_, 1, v_guard_x3f_1201_);
lean_closure_set(v___x_1215_, 2, v___x_1214_);
lean_closure_set(v___x_1215_, 3, v_body_1202_);
v___x_1216_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg(v___x_1203_, v___x_1215_, v___y_1205_, v___y_1206_, v___y_1207_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_);
return v___x_1216_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__1___boxed(lean_object* v_fvars_1217_, lean_object* v_w_1218_, lean_object* v_guard_x3f_1219_, lean_object* v_body_1220_, lean_object* v___x_1221_, lean_object* v_x_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_){
_start:
{
lean_object* v_res_1232_; 
v_res_1232_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__1(v_fvars_1217_, v_w_1218_, v_guard_x3f_1219_, v_body_1220_, v___x_1221_, v_x_1222_, v___y_1223_, v___y_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_);
lean_dec(v___y_1230_);
lean_dec_ref(v___y_1229_);
lean_dec(v___y_1228_);
lean_dec_ref(v___y_1227_);
lean_dec(v___y_1226_);
lean_dec_ref(v___y_1225_);
lean_dec(v___y_1224_);
lean_dec(v___y_1223_);
lean_dec(v___x_1221_);
return v_res_1232_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(lean_object* v_w_1233_, lean_object* v_guard_x3f_1234_, lean_object* v_e_1235_, lean_object* v_a_1236_, lean_object* v_a_1237_, lean_object* v_a_1238_, lean_object* v_a_1239_, lean_object* v_a_1240_, lean_object* v_a_1241_, lean_object* v_a_1242_, lean_object* v_a_1243_){
_start:
{
lean_object* v_post_1245_; lean_object* v___x_1246_; 
v_post_1245_ = lean_ctor_get(v_w_1233_, 1);
lean_inc_ref(v_post_1245_);
lean_inc(v_a_1243_);
lean_inc_ref(v_a_1242_);
lean_inc(v_a_1241_);
lean_inc_ref(v_a_1240_);
lean_inc(v_a_1239_);
lean_inc_ref(v_a_1238_);
lean_inc(v_a_1237_);
lean_inc_ref(v_e_1235_);
lean_inc(v_guard_x3f_1234_);
v___x_1246_ = lean_apply_10(v_post_1245_, v_guard_x3f_1234_, v_e_1235_, v_a_1237_, v_a_1238_, v_a_1239_, v_a_1240_, v_a_1241_, v_a_1242_, v_a_1243_, lean_box(0));
if (lean_obj_tag(v___x_1246_) == 0)
{
lean_object* v_a_1247_; lean_object* v___x_1249_; uint8_t v_isShared_1250_; uint8_t v_isSharedCheck_1265_; 
v_a_1247_ = lean_ctor_get(v___x_1246_, 0);
v_isSharedCheck_1265_ = !lean_is_exclusive(v___x_1246_);
if (v_isSharedCheck_1265_ == 0)
{
v___x_1249_ = v___x_1246_;
v_isShared_1250_ = v_isSharedCheck_1265_;
goto v_resetjp_1248_;
}
else
{
lean_inc(v_a_1247_);
lean_dec(v___x_1246_);
v___x_1249_ = lean_box(0);
v_isShared_1250_ = v_isSharedCheck_1265_;
goto v_resetjp_1248_;
}
v_resetjp_1248_:
{
switch(lean_obj_tag(v_a_1247_))
{
case 0:
{
lean_object* v_e_1251_; lean_object* v___x_1253_; 
lean_dec_ref(v_e_1235_);
lean_dec(v_guard_x3f_1234_);
lean_dec_ref(v_w_1233_);
v_e_1251_ = lean_ctor_get(v_a_1247_, 0);
lean_inc_ref(v_e_1251_);
lean_dec_ref_known(v_a_1247_, 1);
if (v_isShared_1250_ == 0)
{
lean_ctor_set(v___x_1249_, 0, v_e_1251_);
v___x_1253_ = v___x_1249_;
goto v_reusejp_1252_;
}
else
{
lean_object* v_reuseFailAlloc_1254_; 
v_reuseFailAlloc_1254_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1254_, 0, v_e_1251_);
v___x_1253_ = v_reuseFailAlloc_1254_;
goto v_reusejp_1252_;
}
v_reusejp_1252_:
{
return v___x_1253_;
}
}
case 1:
{
lean_object* v_e_1255_; lean_object* v___x_1256_; 
lean_del_object(v___x_1249_);
lean_dec_ref(v_e_1235_);
v_e_1255_ = lean_ctor_get(v_a_1247_, 0);
lean_inc_ref(v_e_1255_);
lean_dec_ref_known(v_a_1247_, 1);
v___x_1256_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1233_, v_guard_x3f_1234_, v_e_1255_, v_a_1236_, v_a_1237_, v_a_1238_, v_a_1239_, v_a_1240_, v_a_1241_, v_a_1242_, v_a_1243_);
return v___x_1256_;
}
default: 
{
lean_object* v_e_x3f_1257_; 
lean_dec(v_guard_x3f_1234_);
lean_dec_ref(v_w_1233_);
v_e_x3f_1257_ = lean_ctor_get(v_a_1247_, 0);
lean_inc(v_e_x3f_1257_);
lean_dec_ref_known(v_a_1247_, 1);
if (lean_obj_tag(v_e_x3f_1257_) == 0)
{
lean_object* v___x_1259_; 
if (v_isShared_1250_ == 0)
{
lean_ctor_set(v___x_1249_, 0, v_e_1235_);
v___x_1259_ = v___x_1249_;
goto v_reusejp_1258_;
}
else
{
lean_object* v_reuseFailAlloc_1260_; 
v_reuseFailAlloc_1260_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1260_, 0, v_e_1235_);
v___x_1259_ = v_reuseFailAlloc_1260_;
goto v_reusejp_1258_;
}
v_reusejp_1258_:
{
return v___x_1259_;
}
}
else
{
lean_object* v_val_1261_; lean_object* v___x_1263_; 
lean_dec_ref(v_e_1235_);
v_val_1261_ = lean_ctor_get(v_e_x3f_1257_, 0);
lean_inc(v_val_1261_);
lean_dec_ref_known(v_e_x3f_1257_, 1);
if (v_isShared_1250_ == 0)
{
lean_ctor_set(v___x_1249_, 0, v_val_1261_);
v___x_1263_ = v___x_1249_;
goto v_reusejp_1262_;
}
else
{
lean_object* v_reuseFailAlloc_1264_; 
v_reuseFailAlloc_1264_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1264_, 0, v_val_1261_);
v___x_1263_ = v_reuseFailAlloc_1264_;
goto v_reusejp_1262_;
}
v_reusejp_1262_:
{
return v___x_1263_;
}
}
}
}
}
}
else
{
lean_object* v_a_1266_; lean_object* v___x_1268_; uint8_t v_isShared_1269_; uint8_t v_isSharedCheck_1273_; 
lean_dec_ref(v_e_1235_);
lean_dec(v_guard_x3f_1234_);
lean_dec_ref(v_w_1233_);
v_a_1266_ = lean_ctor_get(v___x_1246_, 0);
v_isSharedCheck_1273_ = !lean_is_exclusive(v___x_1246_);
if (v_isSharedCheck_1273_ == 0)
{
v___x_1268_ = v___x_1246_;
v_isShared_1269_ = v_isSharedCheck_1273_;
goto v_resetjp_1267_;
}
else
{
lean_inc(v_a_1266_);
lean_dec(v___x_1246_);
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
v_reuseFailAlloc_1272_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1272_, 0, v_a_1266_);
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
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda(lean_object* v_w_1274_, lean_object* v_guard_x3f_1275_, lean_object* v_fvars_1276_, lean_object* v_e_1277_, lean_object* v_a_1278_, lean_object* v_a_1279_, lean_object* v_a_1280_, lean_object* v_a_1281_, lean_object* v_a_1282_, lean_object* v_a_1283_, lean_object* v_a_1284_, lean_object* v_a_1285_){
_start:
{
if (lean_obj_tag(v_e_1277_) == 6)
{
lean_object* v_binderName_1287_; lean_object* v_binderType_1288_; lean_object* v_body_1289_; uint8_t v_binderInfo_1290_; lean_object* v_localInstances_1291_; lean_object* v_eInst_1292_; lean_object* v___f_1293_; lean_object* v_dGuard_x3f_1294_; lean_object* v___x_1295_; lean_object* v___f_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; 
v_binderName_1287_ = lean_ctor_get(v_e_1277_, 0);
lean_inc(v_binderName_1287_);
v_binderType_1288_ = lean_ctor_get(v_e_1277_, 1);
lean_inc_ref(v_binderType_1288_);
v_body_1289_ = lean_ctor_get(v_e_1277_, 2);
lean_inc_ref(v_body_1289_);
v_binderInfo_1290_ = lean_ctor_get_uint8(v_e_1277_, sizeof(void*)*3 + 8);
v_localInstances_1291_ = lean_ctor_get(v_a_1282_, 3);
v_eInst_1292_ = lean_expr_instantiate_rev(v_e_1277_, v_fvars_1276_);
lean_dec_ref_known(v_e_1277_, 3);
lean_inc_ref_n(v_fvars_1276_, 2);
v___f_1293_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1293_, 0, v_fvars_1276_);
lean_closure_set(v___f_1293_, 1, v_eInst_1292_);
lean_inc(v_guard_x3f_1275_);
v_dGuard_x3f_1294_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_1275_, v___f_1293_);
v___x_1295_ = lean_array_get_size(v_localInstances_1291_);
lean_inc_ref(v_w_1274_);
v___f_1296_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__1___boxed), 15, 5);
lean_closure_set(v___f_1296_, 0, v_fvars_1276_);
lean_closure_set(v___f_1296_, 1, v_w_1274_);
lean_closure_set(v___f_1296_, 2, v_guard_x3f_1275_);
lean_closure_set(v___f_1296_, 3, v_body_1289_);
lean_closure_set(v___f_1296_, 4, v___x_1295_);
v___x_1297_ = lean_expr_instantiate_rev(v_binderType_1288_, v_fvars_1276_);
lean_dec_ref(v_fvars_1276_);
lean_dec_ref(v_binderType_1288_);
v___x_1298_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1274_, v_dGuard_x3f_1294_, v___x_1297_, v_a_1278_, v_a_1279_, v_a_1280_, v_a_1281_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_);
if (lean_obj_tag(v___x_1298_) == 0)
{
lean_object* v_a_1299_; uint8_t v___x_1300_; lean_object* v___x_1301_; 
v_a_1299_ = lean_ctor_get(v___x_1298_, 0);
lean_inc(v_a_1299_);
lean_dec_ref_known(v___x_1298_, 1);
v___x_1300_ = 0;
v___x_1301_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__18___redArg(v_binderName_1287_, v_binderInfo_1290_, v_a_1299_, v___f_1296_, v___x_1300_, v_a_1278_, v_a_1279_, v_a_1280_, v_a_1281_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_);
return v___x_1301_;
}
else
{
lean_dec_ref(v___f_1296_);
lean_dec(v_binderName_1287_);
return v___x_1298_;
}
}
else
{
lean_object* v_rebuild_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; 
lean_inc_ref(v_fvars_1276_);
lean_inc_ref_n(v_w_1274_, 2);
v_rebuild_1302_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__2___boxed), 8, 2);
lean_closure_set(v_rebuild_1302_, 0, v_w_1274_);
lean_closure_set(v_rebuild_1302_, 1, v_fvars_1276_);
lean_inc(v_guard_x3f_1275_);
v___x_1303_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_1275_, v_rebuild_1302_);
v___x_1304_ = lean_expr_instantiate_rev(v_e_1277_, v_fvars_1276_);
lean_dec_ref(v_e_1277_);
v___x_1305_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1274_, v___x_1303_, v___x_1304_, v_a_1278_, v_a_1279_, v_a_1280_, v_a_1281_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_);
if (lean_obj_tag(v___x_1305_) == 0)
{
lean_object* v_a_1306_; lean_object* v___x_1307_; 
v_a_1306_ = lean_ctor_get(v___x_1305_, 0);
lean_inc(v_a_1306_);
lean_dec_ref_known(v___x_1305_, 1);
v___x_1307_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__2(v_w_1274_, v_fvars_1276_, v_a_1306_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_);
lean_dec_ref(v_fvars_1276_);
if (lean_obj_tag(v___x_1307_) == 0)
{
lean_object* v_a_1308_; lean_object* v___x_1309_; 
v_a_1308_ = lean_ctor_get(v___x_1307_, 0);
lean_inc(v_a_1308_);
lean_dec_ref_known(v___x_1307_, 1);
v___x_1309_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1274_, v_guard_x3f_1275_, v_a_1308_, v_a_1278_, v_a_1279_, v_a_1280_, v_a_1281_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_);
return v___x_1309_;
}
else
{
lean_dec(v_guard_x3f_1275_);
lean_dec_ref(v_w_1274_);
return v___x_1307_;
}
}
else
{
lean_dec_ref(v_fvars_1276_);
lean_dec(v_guard_x3f_1275_);
lean_dec_ref(v_w_1274_);
return v___x_1305_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___boxed(lean_object* v_w_1310_, lean_object* v_guard_x3f_1311_, lean_object* v_fvars_1312_, lean_object* v_e_1313_, lean_object* v_a_1314_, lean_object* v_a_1315_, lean_object* v_a_1316_, lean_object* v_a_1317_, lean_object* v_a_1318_, lean_object* v_a_1319_, lean_object* v_a_1320_, lean_object* v_a_1321_, lean_object* v_a_1322_){
_start:
{
lean_object* v_res_1323_; 
v_res_1323_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet(v_w_1310_, v_guard_x3f_1311_, v_fvars_1312_, v_e_1313_, v_a_1314_, v_a_1315_, v_a_1316_, v_a_1317_, v_a_1318_, v_a_1319_, v_a_1320_, v_a_1321_);
lean_dec(v_a_1321_);
lean_dec_ref(v_a_1320_);
lean_dec(v_a_1319_);
lean_dec_ref(v_a_1318_);
lean_dec(v_a_1317_);
lean_dec_ref(v_a_1316_);
lean_dec(v_a_1315_);
lean_dec(v_a_1314_);
return v_res_1323_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__3(lean_object* v_fvars_1324_, lean_object* v_w_1325_, lean_object* v_guard_x3f_1326_, lean_object* v_body_1327_, lean_object* v___x_1328_, lean_object* v_x_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_){
_start:
{
lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; 
v___x_1339_ = lean_array_push(v_fvars_1324_, v_x_1329_);
v___x_1340_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___boxed), 13, 4);
lean_closure_set(v___x_1340_, 0, v_w_1325_);
lean_closure_set(v___x_1340_, 1, v_guard_x3f_1326_);
lean_closure_set(v___x_1340_, 2, v___x_1339_);
lean_closure_set(v___x_1340_, 3, v_body_1327_);
v___x_1341_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg(v___x_1328_, v___x_1340_, v___y_1330_, v___y_1331_, v___y_1332_, v___y_1333_, v___y_1334_, v___y_1335_, v___y_1336_, v___y_1337_);
return v___x_1341_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__3___boxed(lean_object* v_fvars_1342_, lean_object* v_w_1343_, lean_object* v_guard_x3f_1344_, lean_object* v_body_1345_, lean_object* v___x_1346_, lean_object* v_x_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_){
_start:
{
lean_object* v_res_1357_; 
v_res_1357_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__3(v_fvars_1342_, v_w_1343_, v_guard_x3f_1344_, v_body_1345_, v___x_1346_, v_x_1347_, v___y_1348_, v___y_1349_, v___y_1350_, v___y_1351_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_);
lean_dec(v___y_1355_);
lean_dec_ref(v___y_1354_);
lean_dec(v___y_1353_);
lean_dec_ref(v___y_1352_);
lean_dec(v___y_1351_);
lean_dec_ref(v___y_1350_);
lean_dec(v___y_1349_);
lean_dec(v___y_1348_);
lean_dec(v___x_1346_);
return v_res_1357_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet(lean_object* v_w_1358_, lean_object* v_guard_x3f_1359_, lean_object* v_fvars_1360_, lean_object* v_e_1361_, lean_object* v_a_1362_, lean_object* v_a_1363_, lean_object* v_a_1364_, lean_object* v_a_1365_, lean_object* v_a_1366_, lean_object* v_a_1367_, lean_object* v_a_1368_, lean_object* v_a_1369_){
_start:
{
if (lean_obj_tag(v_e_1361_) == 8)
{
lean_object* v_declName_1371_; lean_object* v_type_1372_; lean_object* v_value_1373_; lean_object* v_body_1374_; uint8_t v_nondep_1375_; lean_object* v_eInst_1376_; lean_object* v_rebuild_1377_; lean_object* v_t_1378_; lean_object* v_v_1379_; lean_object* v___f_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; 
v_declName_1371_ = lean_ctor_get(v_e_1361_, 0);
lean_inc(v_declName_1371_);
v_type_1372_ = lean_ctor_get(v_e_1361_, 1);
lean_inc_ref(v_type_1372_);
v_value_1373_ = lean_ctor_get(v_e_1361_, 2);
lean_inc_ref(v_value_1373_);
v_body_1374_ = lean_ctor_get(v_e_1361_, 3);
lean_inc_ref(v_body_1374_);
v_nondep_1375_ = lean_ctor_get_uint8(v_e_1361_, sizeof(void*)*4 + 8);
v_eInst_1376_ = lean_expr_instantiate_rev(v_e_1361_, v_fvars_1360_);
lean_dec_ref_known(v_e_1361_, 4);
lean_inc_ref(v_fvars_1360_);
lean_inc_ref_n(v_w_1358_, 2);
v_rebuild_1377_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___boxed), 10, 3);
lean_closure_set(v_rebuild_1377_, 0, v_w_1358_);
lean_closure_set(v_rebuild_1377_, 1, v_fvars_1360_);
lean_closure_set(v_rebuild_1377_, 2, v_eInst_1376_);
v_t_1378_ = lean_expr_instantiate_rev(v_type_1372_, v_fvars_1360_);
lean_dec_ref(v_type_1372_);
v_v_1379_ = lean_expr_instantiate_rev(v_value_1373_, v_fvars_1360_);
lean_dec_ref(v_value_1373_);
lean_inc_ref(v_v_1379_);
lean_inc_ref(v_rebuild_1377_);
v___f_1380_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__1___boxed), 8, 2);
lean_closure_set(v___f_1380_, 0, v_rebuild_1377_);
lean_closure_set(v___f_1380_, 1, v_v_1379_);
lean_inc(v_guard_x3f_1359_);
v___x_1381_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_1359_, v___f_1380_);
v___x_1382_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1358_, v___x_1381_, v_t_1378_, v_a_1362_, v_a_1363_, v_a_1364_, v_a_1365_, v_a_1366_, v_a_1367_, v_a_1368_, v_a_1369_);
if (lean_obj_tag(v___x_1382_) == 0)
{
lean_object* v_a_1383_; lean_object* v___f_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; 
v_a_1383_ = lean_ctor_get(v___x_1382_, 0);
lean_inc_n(v_a_1383_, 2);
lean_dec_ref_known(v___x_1382_, 1);
v___f_1384_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__2___boxed), 8, 2);
lean_closure_set(v___f_1384_, 0, v_rebuild_1377_);
lean_closure_set(v___f_1384_, 1, v_a_1383_);
lean_inc(v_guard_x3f_1359_);
v___x_1385_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_1359_, v___f_1384_);
lean_inc_ref(v_w_1358_);
v___x_1386_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1358_, v___x_1385_, v_v_1379_, v_a_1362_, v_a_1363_, v_a_1364_, v_a_1365_, v_a_1366_, v_a_1367_, v_a_1368_, v_a_1369_);
if (lean_obj_tag(v___x_1386_) == 0)
{
lean_object* v_a_1387_; lean_object* v_localInstances_1388_; lean_object* v___x_1389_; lean_object* v___f_1390_; uint8_t v___x_1391_; lean_object* v___x_1392_; 
v_a_1387_ = lean_ctor_get(v___x_1386_, 0);
lean_inc(v_a_1387_);
lean_dec_ref_known(v___x_1386_, 1);
v_localInstances_1388_ = lean_ctor_get(v_a_1366_, 3);
v___x_1389_ = lean_array_get_size(v_localInstances_1388_);
v___f_1390_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__3___boxed), 15, 5);
lean_closure_set(v___f_1390_, 0, v_fvars_1360_);
lean_closure_set(v___f_1390_, 1, v_w_1358_);
lean_closure_set(v___f_1390_, 2, v_guard_x3f_1359_);
lean_closure_set(v___f_1390_, 3, v_body_1374_);
lean_closure_set(v___f_1390_, 4, v___x_1389_);
v___x_1391_ = 0;
v___x_1392_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__16___redArg(v_declName_1371_, v_a_1383_, v_a_1387_, v___f_1390_, v_nondep_1375_, v___x_1391_, v_a_1362_, v_a_1363_, v_a_1364_, v_a_1365_, v_a_1366_, v_a_1367_, v_a_1368_, v_a_1369_);
return v___x_1392_;
}
else
{
lean_dec(v_a_1383_);
lean_dec_ref(v_body_1374_);
lean_dec(v_declName_1371_);
lean_dec_ref(v_fvars_1360_);
lean_dec(v_guard_x3f_1359_);
lean_dec_ref(v_w_1358_);
return v___x_1386_;
}
}
else
{
lean_dec_ref(v_v_1379_);
lean_dec_ref(v_rebuild_1377_);
lean_dec_ref(v_body_1374_);
lean_dec(v_declName_1371_);
lean_dec_ref(v_fvars_1360_);
lean_dec(v_guard_x3f_1359_);
lean_dec_ref(v_w_1358_);
return v___x_1382_;
}
}
else
{
lean_object* v_rebuild_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; 
lean_inc_ref(v_fvars_1360_);
lean_inc_ref_n(v_w_1358_, 2);
v_rebuild_1393_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__4___boxed), 8, 2);
lean_closure_set(v_rebuild_1393_, 0, v_w_1358_);
lean_closure_set(v_rebuild_1393_, 1, v_fvars_1360_);
lean_inc(v_guard_x3f_1359_);
v___x_1394_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_1359_, v_rebuild_1393_);
v___x_1395_ = lean_expr_instantiate_rev(v_e_1361_, v_fvars_1360_);
lean_dec_ref(v_e_1361_);
v___x_1396_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1358_, v___x_1394_, v___x_1395_, v_a_1362_, v_a_1363_, v_a_1364_, v_a_1365_, v_a_1366_, v_a_1367_, v_a_1368_, v_a_1369_);
if (lean_obj_tag(v___x_1396_) == 0)
{
lean_object* v_a_1397_; lean_object* v___x_1398_; 
v_a_1397_ = lean_ctor_get(v___x_1396_, 0);
lean_inc(v_a_1397_);
lean_dec_ref_known(v___x_1396_, 1);
v___x_1398_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__4(v_w_1358_, v_fvars_1360_, v_a_1397_, v_a_1366_, v_a_1367_, v_a_1368_, v_a_1369_);
lean_dec_ref(v_fvars_1360_);
if (lean_obj_tag(v___x_1398_) == 0)
{
lean_object* v_a_1399_; lean_object* v___x_1400_; 
v_a_1399_ = lean_ctor_get(v___x_1398_, 0);
lean_inc(v_a_1399_);
lean_dec_ref_known(v___x_1398_, 1);
v___x_1400_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1358_, v_guard_x3f_1359_, v_a_1399_, v_a_1362_, v_a_1363_, v_a_1364_, v_a_1365_, v_a_1366_, v_a_1367_, v_a_1368_, v_a_1369_);
return v___x_1400_;
}
else
{
lean_dec(v_guard_x3f_1359_);
lean_dec_ref(v_w_1358_);
return v___x_1398_;
}
}
else
{
lean_dec_ref(v_fvars_1360_);
lean_dec(v_guard_x3f_1359_);
lean_dec_ref(v_w_1358_);
return v___x_1396_;
}
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp___closed__0(void){
_start:
{
lean_object* v___x_1401_; lean_object* v_dummy_1402_; 
v___x_1401_ = lean_box(0);
v_dummy_1402_ = l_Lean_Expr_sort___override(v___x_1401_);
return v_dummy_1402_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___redArg(lean_object* v_guard_x3f_1403_, lean_object* v_a_1404_, lean_object* v_w_1405_, lean_object* v___x_1406_, lean_object* v_upperBound_1407_, lean_object* v_a_1408_, lean_object* v_b_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_){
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
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__14___redArg(lean_object* v_guard_x3f_1467_, lean_object* v_w_1468_, lean_object* v_a_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_){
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
lean_object* v_fst_1501_; lean_object* v___x_1503_; uint8_t v_isShared_1504_; uint8_t v_isSharedCheck_1613_; 
v_fst_1501_ = lean_ctor_get(v_a_1469_, 0);
v_isSharedCheck_1613_ = !lean_is_exclusive(v_a_1469_);
if (v_isSharedCheck_1613_ == 0)
{
lean_object* v_unused_1614_; 
v_unused_1614_ = lean_ctor_get(v_a_1469_, 1);
lean_dec(v_unused_1614_);
v___x_1503_ = v_a_1469_;
v_isShared_1504_ = v_isSharedCheck_1613_;
goto v_resetjp_1502_;
}
else
{
lean_inc(v_fst_1501_);
lean_dec(v_a_1469_);
v___x_1503_ = lean_box(0);
v_isShared_1504_ = v_isSharedCheck_1613_;
goto v_resetjp_1502_;
}
v_resetjp_1502_:
{
lean_object* v_fst_1505_; lean_object* v___x_1507_; uint8_t v_isShared_1508_; uint8_t v_isSharedCheck_1611_; 
v_fst_1505_ = lean_ctor_get(v_snd_1479_, 0);
v_isSharedCheck_1611_ = !lean_is_exclusive(v_snd_1479_);
if (v_isSharedCheck_1611_ == 0)
{
lean_object* v_unused_1612_; 
v_unused_1612_ = lean_ctor_get(v_snd_1479_, 1);
lean_dec(v_unused_1612_);
v___x_1507_ = v_snd_1479_;
v_isShared_1508_ = v_isSharedCheck_1611_;
goto v_resetjp_1506_;
}
else
{
lean_inc(v_fst_1505_);
lean_dec(v_snd_1479_);
v___x_1507_ = lean_box(0);
v_isShared_1508_ = v_isSharedCheck_1611_;
goto v_resetjp_1506_;
}
v_resetjp_1506_:
{
uint8_t v_again_1509_; lean_object* v___x_1510_; lean_object* v_numRefused_1511_; lean_object* v___x_1512_; lean_object* v_refusal_x3f_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; 
v_again_1509_ = 1;
v___x_1510_ = lean_st_ref_get(v___y_1473_);
v_numRefused_1511_ = lean_ctor_get(v___x_1510_, 6);
lean_inc(v_numRefused_1511_);
lean_dec(v___x_1510_);
v___x_1512_ = lean_st_ref_get(v___y_1473_);
v_refusal_x3f_1513_ = lean_ctor_get(v___x_1512_, 7);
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
lean_object* v_a_1521_; lean_object* v_paramInfo_1522_; lean_object* v___x_1524_; uint8_t v_isShared_1525_; uint8_t v_isSharedCheck_1585_; 
v_a_1521_ = lean_ctor_get(v___x_1520_, 0);
lean_inc(v_a_1521_);
lean_dec_ref_known(v___x_1520_, 1);
v_paramInfo_1522_ = lean_ctor_get(v_a_1521_, 0);
v_isSharedCheck_1585_ = !lean_is_exclusive(v_a_1521_);
if (v_isSharedCheck_1585_ == 0)
{
lean_object* v_unused_1586_; 
v_unused_1586_ = lean_ctor_get(v_a_1521_, 1);
lean_dec(v_unused_1586_);
v___x_1524_ = v_a_1521_;
v_isShared_1525_ = v_isSharedCheck_1585_;
goto v_resetjp_1523_;
}
else
{
lean_inc(v_paramInfo_1522_);
lean_dec(v_a_1521_);
v___x_1524_ = lean_box(0);
v_isShared_1525_ = v_isSharedCheck_1585_;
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
v___x_1527_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___redArg(v_guard_x3f_1467_, v_a_1518_, v_w_1468_, v_paramInfo_1522_, v___x_1519_, v___x_1526_, v_fst_1505_, v___y_1470_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_, v___y_1477_);
lean_dec_ref(v_paramInfo_1522_);
if (lean_obj_tag(v___x_1527_) == 0)
{
lean_object* v_a_1528_; lean_object* v___x_1529_; uint8_t v___y_1531_; uint8_t v___y_1561_; lean_object* v_numRefused_1568_; uint8_t v___x_1569_; 
v_a_1528_ = lean_ctor_get(v___x_1527_, 0);
lean_inc(v_a_1528_);
lean_dec_ref_known(v___x_1527_, 1);
v___x_1529_ = lean_st_ref_get(v___y_1473_);
v_numRefused_1568_ = lean_ctor_get(v___x_1529_, 6);
lean_inc(v_numRefused_1568_);
lean_dec(v___x_1529_);
v___x_1569_ = lean_nat_dec_lt(v_numRefused_1511_, v_numRefused_1568_);
lean_dec(v_numRefused_1568_);
lean_dec(v_numRefused_1511_);
if (v___x_1569_ == 0)
{
lean_dec(v_refusal_x3f_1513_);
lean_del_object(v___x_1507_);
lean_dec(v_fst_1505_);
lean_del_object(v___x_1503_);
lean_dec(v_fst_1501_);
lean_dec(v_snd_1480_);
v___y_1561_ = v___x_1569_;
goto v___jp_1560_;
}
else
{
uint8_t v___x_1570_; 
v___x_1570_ = lean_expr_eqv(v_a_1518_, v_fst_1501_);
lean_dec(v_fst_1501_);
if (v___x_1570_ == 0)
{
lean_del_object(v___x_1524_);
lean_dec(v_fst_1505_);
lean_dec(v_snd_1480_);
v___y_1531_ = v_again_1509_;
goto v___jp_1530_;
}
else
{
lean_object* v___x_1571_; uint8_t v___x_1572_; 
v___x_1571_ = lean_array_get_size(v_a_1528_);
v___x_1572_ = lean_nat_dec_eq(v___x_1571_, v___x_1519_);
if (v___x_1572_ == 0)
{
uint8_t v___x_1573_; 
lean_del_object(v___x_1524_);
lean_dec(v_fst_1505_);
v___x_1573_ = lean_unbox(v_snd_1480_);
lean_dec(v_snd_1480_);
v___y_1531_ = v___x_1573_;
goto v___jp_1530_;
}
else
{
uint8_t v___x_1574_; 
v___x_1574_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___redArg(v_a_1528_, v_fst_1505_, v___x_1571_);
lean_dec(v_fst_1505_);
if (v___x_1574_ == 0)
{
uint8_t v___x_1575_; 
lean_del_object(v___x_1524_);
v___x_1575_ = lean_unbox(v_snd_1480_);
lean_dec(v_snd_1480_);
v___y_1531_ = v___x_1575_;
goto v___jp_1530_;
}
else
{
uint8_t v___x_1576_; 
lean_dec(v_refusal_x3f_1513_);
lean_del_object(v___x_1507_);
lean_del_object(v___x_1503_);
lean_dec(v_snd_1480_);
v___x_1576_ = 0;
v___y_1561_ = v___x_1576_;
goto v___jp_1560_;
}
}
}
}
v___jp_1530_:
{
lean_object* v___x_1532_; lean_object* v_cache_1533_; lean_object* v_congrCache_1534_; lean_object* v_dsimpCache_1535_; lean_object* v_usedTheorems_1536_; lean_object* v_numSteps_1537_; lean_object* v_diag_1538_; lean_object* v_numRefused_1539_; lean_object* v_resumeRewrite_x3f_1540_; lean_object* v_lastRewrite_x3f_1541_; lean_object* v_nextGuard_x3f_1542_; lean_object* v___x_1544_; uint8_t v_isShared_1545_; uint8_t v_isSharedCheck_1558_; 
v___x_1532_ = lean_st_ref_take(v___y_1473_);
v_cache_1533_ = lean_ctor_get(v___x_1532_, 0);
v_congrCache_1534_ = lean_ctor_get(v___x_1532_, 1);
v_dsimpCache_1535_ = lean_ctor_get(v___x_1532_, 2);
v_usedTheorems_1536_ = lean_ctor_get(v___x_1532_, 3);
v_numSteps_1537_ = lean_ctor_get(v___x_1532_, 4);
v_diag_1538_ = lean_ctor_get(v___x_1532_, 5);
v_numRefused_1539_ = lean_ctor_get(v___x_1532_, 6);
v_resumeRewrite_x3f_1540_ = lean_ctor_get(v___x_1532_, 8);
v_lastRewrite_x3f_1541_ = lean_ctor_get(v___x_1532_, 9);
v_nextGuard_x3f_1542_ = lean_ctor_get(v___x_1532_, 10);
v_isSharedCheck_1558_ = !lean_is_exclusive(v___x_1532_);
if (v_isSharedCheck_1558_ == 0)
{
lean_object* v_unused_1559_; 
v_unused_1559_ = lean_ctor_get(v___x_1532_, 7);
lean_dec(v_unused_1559_);
v___x_1544_ = v___x_1532_;
v_isShared_1545_ = v_isSharedCheck_1558_;
goto v_resetjp_1543_;
}
else
{
lean_inc(v_nextGuard_x3f_1542_);
lean_inc(v_lastRewrite_x3f_1541_);
lean_inc(v_resumeRewrite_x3f_1540_);
lean_inc(v_numRefused_1539_);
lean_inc(v_diag_1538_);
lean_inc(v_numSteps_1537_);
lean_inc(v_usedTheorems_1536_);
lean_inc(v_dsimpCache_1535_);
lean_inc(v_congrCache_1534_);
lean_inc(v_cache_1533_);
lean_dec(v___x_1532_);
v___x_1544_ = lean_box(0);
v_isShared_1545_ = v_isSharedCheck_1558_;
goto v_resetjp_1543_;
}
v_resetjp_1543_:
{
lean_object* v___x_1547_; 
if (v_isShared_1545_ == 0)
{
lean_ctor_set(v___x_1544_, 7, v_refusal_x3f_1513_);
v___x_1547_ = v___x_1544_;
goto v_reusejp_1546_;
}
else
{
lean_object* v_reuseFailAlloc_1557_; 
v_reuseFailAlloc_1557_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1557_, 0, v_cache_1533_);
lean_ctor_set(v_reuseFailAlloc_1557_, 1, v_congrCache_1534_);
lean_ctor_set(v_reuseFailAlloc_1557_, 2, v_dsimpCache_1535_);
lean_ctor_set(v_reuseFailAlloc_1557_, 3, v_usedTheorems_1536_);
lean_ctor_set(v_reuseFailAlloc_1557_, 4, v_numSteps_1537_);
lean_ctor_set(v_reuseFailAlloc_1557_, 5, v_diag_1538_);
lean_ctor_set(v_reuseFailAlloc_1557_, 6, v_numRefused_1539_);
lean_ctor_set(v_reuseFailAlloc_1557_, 7, v_refusal_x3f_1513_);
lean_ctor_set(v_reuseFailAlloc_1557_, 8, v_resumeRewrite_x3f_1540_);
lean_ctor_set(v_reuseFailAlloc_1557_, 9, v_lastRewrite_x3f_1541_);
lean_ctor_set(v_reuseFailAlloc_1557_, 10, v_nextGuard_x3f_1542_);
v___x_1547_ = v_reuseFailAlloc_1557_;
goto v_reusejp_1546_;
}
v_reusejp_1546_:
{
lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1551_; 
v___x_1548_ = lean_st_ref_put(v___y_1473_, v___x_1547_);
v___x_1549_ = lean_box(v___y_1531_);
if (v_isShared_1508_ == 0)
{
lean_ctor_set(v___x_1507_, 1, v___x_1549_);
lean_ctor_set(v___x_1507_, 0, v_a_1528_);
v___x_1551_ = v___x_1507_;
goto v_reusejp_1550_;
}
else
{
lean_object* v_reuseFailAlloc_1556_; 
v_reuseFailAlloc_1556_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1556_, 0, v_a_1528_);
lean_ctor_set(v_reuseFailAlloc_1556_, 1, v___x_1549_);
v___x_1551_ = v_reuseFailAlloc_1556_;
goto v_reusejp_1550_;
}
v_reusejp_1550_:
{
lean_object* v___x_1553_; 
if (v_isShared_1504_ == 0)
{
lean_ctor_set(v___x_1503_, 1, v___x_1551_);
lean_ctor_set(v___x_1503_, 0, v_a_1518_);
v___x_1553_ = v___x_1503_;
goto v_reusejp_1552_;
}
else
{
lean_object* v_reuseFailAlloc_1555_; 
v_reuseFailAlloc_1555_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1555_, 0, v_a_1518_);
lean_ctor_set(v_reuseFailAlloc_1555_, 1, v___x_1551_);
v___x_1553_ = v_reuseFailAlloc_1555_;
goto v_reusejp_1552_;
}
v_reusejp_1552_:
{
v_a_1469_ = v___x_1553_;
goto _start;
}
}
}
}
}
v___jp_1560_:
{
lean_object* v___x_1562_; lean_object* v___x_1564_; 
v___x_1562_ = lean_box(v___y_1561_);
if (v_isShared_1525_ == 0)
{
lean_ctor_set(v___x_1524_, 1, v___x_1562_);
lean_ctor_set(v___x_1524_, 0, v_a_1528_);
v___x_1564_ = v___x_1524_;
goto v_reusejp_1563_;
}
else
{
lean_object* v_reuseFailAlloc_1567_; 
v_reuseFailAlloc_1567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1567_, 0, v_a_1528_);
lean_ctor_set(v_reuseFailAlloc_1567_, 1, v___x_1562_);
v___x_1564_ = v_reuseFailAlloc_1567_;
goto v_reusejp_1563_;
}
v_reusejp_1563_:
{
lean_object* v___x_1565_; 
v___x_1565_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1565_, 0, v_a_1518_);
lean_ctor_set(v___x_1565_, 1, v___x_1564_);
v_a_1469_ = v___x_1565_;
goto _start;
}
}
}
else
{
lean_object* v_a_1577_; lean_object* v___x_1579_; uint8_t v_isShared_1580_; uint8_t v_isSharedCheck_1584_; 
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
v_a_1577_ = lean_ctor_get(v___x_1527_, 0);
v_isSharedCheck_1584_ = !lean_is_exclusive(v___x_1527_);
if (v_isSharedCheck_1584_ == 0)
{
v___x_1579_ = v___x_1527_;
v_isShared_1580_ = v_isSharedCheck_1584_;
goto v_resetjp_1578_;
}
else
{
lean_inc(v_a_1577_);
lean_dec(v___x_1527_);
v___x_1579_ = lean_box(0);
v_isShared_1580_ = v_isSharedCheck_1584_;
goto v_resetjp_1578_;
}
v_resetjp_1578_:
{
lean_object* v___x_1582_; 
if (v_isShared_1580_ == 0)
{
v___x_1582_ = v___x_1579_;
goto v_reusejp_1581_;
}
else
{
lean_object* v_reuseFailAlloc_1583_; 
v_reuseFailAlloc_1583_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1583_, 0, v_a_1577_);
v___x_1582_ = v_reuseFailAlloc_1583_;
goto v_reusejp_1581_;
}
v_reusejp_1581_:
{
return v___x_1582_;
}
}
}
}
}
else
{
lean_object* v_a_1587_; lean_object* v___x_1589_; uint8_t v_isShared_1590_; uint8_t v_isSharedCheck_1594_; 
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
v_a_1587_ = lean_ctor_get(v___x_1520_, 0);
v_isSharedCheck_1594_ = !lean_is_exclusive(v___x_1520_);
if (v_isSharedCheck_1594_ == 0)
{
v___x_1589_ = v___x_1520_;
v_isShared_1590_ = v_isSharedCheck_1594_;
goto v_resetjp_1588_;
}
else
{
lean_inc(v_a_1587_);
lean_dec(v___x_1520_);
v___x_1589_ = lean_box(0);
v_isShared_1590_ = v_isSharedCheck_1594_;
goto v_resetjp_1588_;
}
v_resetjp_1588_:
{
lean_object* v___x_1592_; 
if (v_isShared_1590_ == 0)
{
v___x_1592_ = v___x_1589_;
goto v_reusejp_1591_;
}
else
{
lean_object* v_reuseFailAlloc_1593_; 
v_reuseFailAlloc_1593_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1593_, 0, v_a_1587_);
v___x_1592_ = v_reuseFailAlloc_1593_;
goto v_reusejp_1591_;
}
v_reusejp_1591_:
{
return v___x_1592_;
}
}
}
}
else
{
lean_object* v_a_1595_; lean_object* v___x_1597_; uint8_t v_isShared_1598_; uint8_t v_isSharedCheck_1602_; 
lean_dec(v_refusal_x3f_1513_);
lean_dec(v_numRefused_1511_);
lean_del_object(v___x_1507_);
lean_dec(v_fst_1505_);
lean_del_object(v___x_1503_);
lean_dec(v_fst_1501_);
lean_dec(v_snd_1480_);
lean_dec_ref(v_w_1468_);
lean_dec(v_guard_x3f_1467_);
v_a_1595_ = lean_ctor_get(v___x_1517_, 0);
v_isSharedCheck_1602_ = !lean_is_exclusive(v___x_1517_);
if (v_isSharedCheck_1602_ == 0)
{
v___x_1597_ = v___x_1517_;
v_isShared_1598_ = v_isSharedCheck_1602_;
goto v_resetjp_1596_;
}
else
{
lean_inc(v_a_1595_);
lean_dec(v___x_1517_);
v___x_1597_ = lean_box(0);
v_isShared_1598_ = v_isSharedCheck_1602_;
goto v_resetjp_1596_;
}
v_resetjp_1596_:
{
lean_object* v___x_1600_; 
if (v_isShared_1598_ == 0)
{
v___x_1600_ = v___x_1597_;
goto v_reusejp_1599_;
}
else
{
lean_object* v_reuseFailAlloc_1601_; 
v_reuseFailAlloc_1601_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1601_, 0, v_a_1595_);
v___x_1600_ = v_reuseFailAlloc_1601_;
goto v_reusejp_1599_;
}
v_reusejp_1599_:
{
return v___x_1600_;
}
}
}
}
else
{
lean_object* v_a_1603_; lean_object* v___x_1605_; uint8_t v_isShared_1606_; uint8_t v_isSharedCheck_1610_; 
lean_dec(v_refusal_x3f_1513_);
lean_dec(v_numRefused_1511_);
lean_del_object(v___x_1507_);
lean_dec(v_fst_1505_);
lean_del_object(v___x_1503_);
lean_dec(v_fst_1501_);
lean_dec(v_snd_1480_);
lean_dec_ref(v_w_1468_);
lean_dec(v_guard_x3f_1467_);
v_a_1603_ = lean_ctor_get(v___x_1515_, 0);
v_isSharedCheck_1610_ = !lean_is_exclusive(v___x_1515_);
if (v_isSharedCheck_1610_ == 0)
{
v___x_1605_ = v___x_1515_;
v_isShared_1606_ = v_isSharedCheck_1610_;
goto v_resetjp_1604_;
}
else
{
lean_inc(v_a_1603_);
lean_dec(v___x_1515_);
v___x_1605_ = lean_box(0);
v_isShared_1606_ = v_isSharedCheck_1610_;
goto v_resetjp_1604_;
}
v_resetjp_1604_:
{
lean_object* v___x_1608_; 
if (v_isShared_1606_ == 0)
{
v___x_1608_ = v___x_1605_;
goto v_reusejp_1607_;
}
else
{
lean_object* v_reuseFailAlloc_1609_; 
v_reuseFailAlloc_1609_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1609_, 0, v_a_1603_);
v___x_1608_ = v_reuseFailAlloc_1609_;
goto v_reusejp_1607_;
}
v_reusejp_1607_:
{
return v___x_1608_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded(lean_object* v_w_1615_, lean_object* v_guard_x3f_1616_, lean_object* v_f_1617_, lean_object* v_args_1618_, lean_object* v_a_1619_, lean_object* v_a_1620_, lean_object* v_a_1621_, lean_object* v_a_1622_, lean_object* v_a_1623_, lean_object* v_a_1624_, lean_object* v_a_1625_, lean_object* v_a_1626_){
_start:
{
uint8_t v_again_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; lean_object* v___x_1632_; 
v_again_1628_ = 1;
v___x_1629_ = lean_box(v_again_1628_);
v___x_1630_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1630_, 0, v_args_1618_);
lean_ctor_set(v___x_1630_, 1, v___x_1629_);
v___x_1631_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1631_, 0, v_f_1617_);
lean_ctor_set(v___x_1631_, 1, v___x_1630_);
v___x_1632_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__14___redArg(v_guard_x3f_1616_, v_w_1615_, v___x_1631_, v_a_1619_, v_a_1620_, v_a_1621_, v_a_1622_, v_a_1623_, v_a_1624_, v_a_1625_, v_a_1626_);
if (lean_obj_tag(v___x_1632_) == 0)
{
lean_object* v_a_1633_; lean_object* v___x_1635_; uint8_t v_isShared_1636_; uint8_t v_isSharedCheck_1651_; 
v_a_1633_ = lean_ctor_get(v___x_1632_, 0);
v_isSharedCheck_1651_ = !lean_is_exclusive(v___x_1632_);
if (v_isSharedCheck_1651_ == 0)
{
v___x_1635_ = v___x_1632_;
v_isShared_1636_ = v_isSharedCheck_1651_;
goto v_resetjp_1634_;
}
else
{
lean_inc(v_a_1633_);
lean_dec(v___x_1632_);
v___x_1635_ = lean_box(0);
v_isShared_1636_ = v_isSharedCheck_1651_;
goto v_resetjp_1634_;
}
v_resetjp_1634_:
{
lean_object* v_snd_1637_; lean_object* v_fst_1638_; lean_object* v_fst_1639_; lean_object* v___x_1641_; uint8_t v_isShared_1642_; uint8_t v_isSharedCheck_1649_; 
v_snd_1637_ = lean_ctor_get(v_a_1633_, 1);
lean_inc(v_snd_1637_);
v_fst_1638_ = lean_ctor_get(v_a_1633_, 0);
lean_inc(v_fst_1638_);
lean_dec(v_a_1633_);
v_fst_1639_ = lean_ctor_get(v_snd_1637_, 0);
v_isSharedCheck_1649_ = !lean_is_exclusive(v_snd_1637_);
if (v_isSharedCheck_1649_ == 0)
{
lean_object* v_unused_1650_; 
v_unused_1650_ = lean_ctor_get(v_snd_1637_, 1);
lean_dec(v_unused_1650_);
v___x_1641_ = v_snd_1637_;
v_isShared_1642_ = v_isSharedCheck_1649_;
goto v_resetjp_1640_;
}
else
{
lean_inc(v_fst_1639_);
lean_dec(v_snd_1637_);
v___x_1641_ = lean_box(0);
v_isShared_1642_ = v_isSharedCheck_1649_;
goto v_resetjp_1640_;
}
v_resetjp_1640_:
{
lean_object* v___x_1644_; 
if (v_isShared_1642_ == 0)
{
lean_ctor_set(v___x_1641_, 1, v_fst_1639_);
lean_ctor_set(v___x_1641_, 0, v_fst_1638_);
v___x_1644_ = v___x_1641_;
goto v_reusejp_1643_;
}
else
{
lean_object* v_reuseFailAlloc_1648_; 
v_reuseFailAlloc_1648_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1648_, 0, v_fst_1638_);
lean_ctor_set(v_reuseFailAlloc_1648_, 1, v_fst_1639_);
v___x_1644_ = v_reuseFailAlloc_1648_;
goto v_reusejp_1643_;
}
v_reusejp_1643_:
{
lean_object* v___x_1646_; 
if (v_isShared_1636_ == 0)
{
lean_ctor_set(v___x_1635_, 0, v___x_1644_);
v___x_1646_ = v___x_1635_;
goto v_reusejp_1645_;
}
else
{
lean_object* v_reuseFailAlloc_1647_; 
v_reuseFailAlloc_1647_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1647_, 0, v___x_1644_);
v___x_1646_ = v_reuseFailAlloc_1647_;
goto v_reusejp_1645_;
}
v_reusejp_1645_:
{
return v___x_1646_;
}
}
}
}
}
else
{
lean_object* v_a_1652_; lean_object* v___x_1654_; uint8_t v_isShared_1655_; uint8_t v_isSharedCheck_1659_; 
v_a_1652_ = lean_ctor_get(v___x_1632_, 0);
v_isSharedCheck_1659_ = !lean_is_exclusive(v___x_1632_);
if (v_isSharedCheck_1659_ == 0)
{
v___x_1654_ = v___x_1632_;
v_isShared_1655_ = v_isSharedCheck_1659_;
goto v_resetjp_1653_;
}
else
{
lean_inc(v_a_1652_);
lean_dec(v___x_1632_);
v___x_1654_ = lean_box(0);
v_isShared_1655_ = v_isSharedCheck_1659_;
goto v_resetjp_1653_;
}
v_resetjp_1653_:
{
lean_object* v___x_1657_; 
if (v_isShared_1655_ == 0)
{
v___x_1657_ = v___x_1654_;
goto v_reusejp_1656_;
}
else
{
lean_object* v_reuseFailAlloc_1658_; 
v_reuseFailAlloc_1658_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1658_, 0, v_a_1652_);
v___x_1657_ = v_reuseFailAlloc_1658_;
goto v_reusejp_1656_;
}
v_reusejp_1656_:
{
return v___x_1657_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___redArg(lean_object* v_guard_x3f_1660_, lean_object* v_a_1661_, lean_object* v_args_1662_, lean_object* v_w_1663_, lean_object* v_upperBound_1664_, lean_object* v_infosNew_1665_, lean_object* v_a_1666_, lean_object* v_b_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_){
_start:
{
lean_object* v_a_1678_; uint8_t v___x_1682_; 
v___x_1682_ = lean_nat_dec_lt(v_a_1666_, v_upperBound_1664_);
if (v___x_1682_ == 0)
{
lean_object* v___x_1683_; 
lean_dec(v_a_1666_);
lean_dec_ref(v_w_1663_);
lean_dec_ref(v_a_1661_);
lean_dec(v_guard_x3f_1660_);
v___x_1683_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1683_, 0, v_b_1667_);
return v___x_1683_;
}
else
{
uint8_t v_skipInstances_1684_; uint8_t v___x_1685_; lean_object* v___x_1686_; 
v_skipInstances_1684_ = lean_ctor_get_uint8(v_w_1663_, sizeof(void*)*2 + 1);
v___x_1685_ = 0;
v___x_1686_ = l_Lean_instInhabitedExpr;
if (v_skipInstances_1684_ == 0)
{
goto v___jp_1687_;
}
else
{
lean_object* v___x_1711_; uint8_t v___x_1712_; 
v___x_1711_ = lean_array_get_size(v_infosNew_1665_);
v___x_1712_ = lean_nat_dec_lt(v_a_1666_, v___x_1711_);
if (v___x_1712_ == 0)
{
goto v___jp_1687_;
}
else
{
lean_object* v___x_1713_; uint8_t v_isInstance_1714_; 
v___x_1713_ = lean_array_fget_borrowed(v_infosNew_1665_, v_a_1666_);
v_isInstance_1714_ = lean_ctor_get_uint8(v___x_1713_, sizeof(void*)*1 + 4);
if (v_isInstance_1714_ == 0)
{
goto v___jp_1687_;
}
else
{
v_a_1678_ = v_b_1667_;
goto v___jp_1677_;
}
}
}
v___jp_1687_:
{
lean_object* v___x_1688_; lean_object* v___x_1689_; 
lean_inc(v_a_1666_);
v___x_1688_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1688_, 0, v_a_1666_);
lean_inc_ref(v_b_1667_);
lean_inc_ref(v_a_1661_);
lean_inc(v_guard_x3f_1660_);
v___x_1689_ = l_Lean_Meta_Simp_Guarded_appGuard___redArg(v_guard_x3f_1660_, v_a_1661_, v_b_1667_, v___x_1688_, v___x_1685_, v___y_1672_);
if (lean_obj_tag(v___x_1689_) == 0)
{
lean_object* v_a_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; 
v_a_1690_ = lean_ctor_get(v___x_1689_, 0);
lean_inc(v_a_1690_);
lean_dec_ref_known(v___x_1689_, 1);
v___x_1691_ = lean_array_get_borrowed(v___x_1686_, v_args_1662_, v_a_1666_);
lean_inc(v___x_1691_);
lean_inc_ref(v_w_1663_);
v___x_1692_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1663_, v_a_1690_, v___x_1691_, v___y_1668_, v___y_1669_, v___y_1670_, v___y_1671_, v___y_1672_, v___y_1673_, v___y_1674_, v___y_1675_);
if (lean_obj_tag(v___x_1692_) == 0)
{
lean_object* v_a_1693_; lean_object* v___x_1694_; 
v_a_1693_ = lean_ctor_get(v___x_1692_, 0);
lean_inc(v_a_1693_);
lean_dec_ref_known(v___x_1692_, 1);
v___x_1694_ = lean_array_set(v_b_1667_, v_a_1666_, v_a_1693_);
v_a_1678_ = v___x_1694_;
goto v___jp_1677_;
}
else
{
lean_object* v_a_1695_; lean_object* v___x_1697_; uint8_t v_isShared_1698_; uint8_t v_isSharedCheck_1702_; 
lean_dec_ref(v_b_1667_);
lean_dec(v_a_1666_);
lean_dec_ref(v_w_1663_);
lean_dec_ref(v_a_1661_);
lean_dec(v_guard_x3f_1660_);
v_a_1695_ = lean_ctor_get(v___x_1692_, 0);
v_isSharedCheck_1702_ = !lean_is_exclusive(v___x_1692_);
if (v_isSharedCheck_1702_ == 0)
{
v___x_1697_ = v___x_1692_;
v_isShared_1698_ = v_isSharedCheck_1702_;
goto v_resetjp_1696_;
}
else
{
lean_inc(v_a_1695_);
lean_dec(v___x_1692_);
v___x_1697_ = lean_box(0);
v_isShared_1698_ = v_isSharedCheck_1702_;
goto v_resetjp_1696_;
}
v_resetjp_1696_:
{
lean_object* v___x_1700_; 
if (v_isShared_1698_ == 0)
{
v___x_1700_ = v___x_1697_;
goto v_reusejp_1699_;
}
else
{
lean_object* v_reuseFailAlloc_1701_; 
v_reuseFailAlloc_1701_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1701_, 0, v_a_1695_);
v___x_1700_ = v_reuseFailAlloc_1701_;
goto v_reusejp_1699_;
}
v_reusejp_1699_:
{
return v___x_1700_;
}
}
}
}
else
{
lean_object* v_a_1703_; lean_object* v___x_1705_; uint8_t v_isShared_1706_; uint8_t v_isSharedCheck_1710_; 
lean_dec_ref(v_b_1667_);
lean_dec(v_a_1666_);
lean_dec_ref(v_w_1663_);
lean_dec_ref(v_a_1661_);
lean_dec(v_guard_x3f_1660_);
v_a_1703_ = lean_ctor_get(v___x_1689_, 0);
v_isSharedCheck_1710_ = !lean_is_exclusive(v___x_1689_);
if (v_isSharedCheck_1710_ == 0)
{
v___x_1705_ = v___x_1689_;
v_isShared_1706_ = v_isSharedCheck_1710_;
goto v_resetjp_1704_;
}
else
{
lean_inc(v_a_1703_);
lean_dec(v___x_1689_);
v___x_1705_ = lean_box(0);
v_isShared_1706_ = v_isSharedCheck_1710_;
goto v_resetjp_1704_;
}
v_resetjp_1704_:
{
lean_object* v___x_1708_; 
if (v_isShared_1706_ == 0)
{
v___x_1708_ = v___x_1705_;
goto v_reusejp_1707_;
}
else
{
lean_object* v_reuseFailAlloc_1709_; 
v_reuseFailAlloc_1709_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1709_, 0, v_a_1703_);
v___x_1708_ = v_reuseFailAlloc_1709_;
goto v_reusejp_1707_;
}
v_reusejp_1707_:
{
return v___x_1708_;
}
}
}
}
}
v___jp_1677_:
{
lean_object* v___x_1679_; lean_object* v___x_1680_; 
v___x_1679_ = lean_unsigned_to_nat(1u);
v___x_1680_ = lean_nat_add(v_a_1666_, v___x_1679_);
lean_dec(v_a_1666_);
v_a_1666_ = v___x_1680_;
v_b_1667_ = v_a_1678_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__11(lean_object* v_guard_x3f_1715_, lean_object* v_w_1716_, lean_object* v_x_1717_, lean_object* v_x_1718_, lean_object* v_x_1719_, lean_object* v___y_1720_, lean_object* v___y_1721_, lean_object* v___y_1722_, lean_object* v___y_1723_, lean_object* v___y_1724_, lean_object* v___y_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_){
_start:
{
if (lean_obj_tag(v_x_1717_) == 5)
{
lean_object* v_fn_1729_; lean_object* v_arg_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; 
v_fn_1729_ = lean_ctor_get(v_x_1717_, 0);
lean_inc_ref(v_fn_1729_);
v_arg_1730_ = lean_ctor_get(v_x_1717_, 1);
lean_inc_ref(v_arg_1730_);
lean_dec_ref_known(v_x_1717_, 2);
v___x_1731_ = lean_array_set(v_x_1718_, v_x_1719_, v_arg_1730_);
v___x_1732_ = lean_unsigned_to_nat(1u);
v___x_1733_ = lean_nat_sub(v_x_1719_, v___x_1732_);
lean_dec(v_x_1719_);
v_x_1717_ = v_fn_1729_;
v_x_1718_ = v___x_1731_;
v_x_1719_ = v___x_1733_;
goto _start;
}
else
{
lean_object* v___x_1735_; lean_object* v___x_1736_; 
lean_dec(v_x_1719_);
v___x_1735_ = lean_array_get_size(v_x_1718_);
lean_inc_ref(v_x_1717_);
v___x_1736_ = l_Lean_Meta_getFunInfoNArgs(v_x_1717_, v___x_1735_, v___y_1724_, v___y_1725_, v___y_1726_, v___y_1727_);
if (lean_obj_tag(v___x_1736_) == 0)
{
lean_object* v_a_1737_; lean_object* v_paramInfo_1738_; lean_object* v___x_1739_; lean_object* v_refusal_x3f_1740_; lean_object* v___x_1741_; uint8_t v___x_1742_; lean_object* v___x_1743_; 
v_a_1737_ = lean_ctor_get(v___x_1736_, 0);
lean_inc(v_a_1737_);
lean_dec_ref_known(v___x_1736_, 1);
v_paramInfo_1738_ = lean_ctor_get(v_a_1737_, 0);
lean_inc_ref(v_paramInfo_1738_);
lean_dec(v_a_1737_);
v___x_1739_ = lean_st_ref_get(v___y_1723_);
v_refusal_x3f_1740_ = lean_ctor_get(v___x_1739_, 7);
lean_inc(v_refusal_x3f_1740_);
lean_dec(v___x_1739_);
v___x_1741_ = lean_box(0);
v___x_1742_ = 0;
lean_inc_ref(v_x_1718_);
lean_inc_ref(v_x_1717_);
lean_inc(v_guard_x3f_1715_);
v___x_1743_ = l_Lean_Meta_Simp_Guarded_appGuard___redArg(v_guard_x3f_1715_, v_x_1717_, v_x_1718_, v___x_1741_, v___x_1742_, v___y_1724_);
if (lean_obj_tag(v___x_1743_) == 0)
{
lean_object* v_a_1744_; lean_object* v___x_1745_; 
v_a_1744_ = lean_ctor_get(v___x_1743_, 0);
lean_inc(v_a_1744_);
lean_dec_ref_known(v___x_1743_, 1);
lean_inc_ref(v_x_1717_);
lean_inc_ref(v_w_1716_);
v___x_1745_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1716_, v_a_1744_, v_x_1717_, v___y_1720_, v___y_1721_, v___y_1722_, v___y_1723_, v___y_1724_, v___y_1725_, v___y_1726_, v___y_1727_);
if (lean_obj_tag(v___x_1745_) == 0)
{
lean_object* v_a_1746_; lean_object* v___y_1748_; lean_object* v___y_1749_; lean_object* v___y_1750_; lean_object* v___y_1751_; lean_object* v___y_1752_; lean_object* v___y_1753_; lean_object* v___y_1754_; lean_object* v___y_1755_; lean_object* v___y_1756_; lean_object* v___y_1760_; lean_object* v___y_1761_; lean_object* v___y_1762_; lean_object* v___y_1763_; lean_object* v___y_1764_; lean_object* v___y_1765_; lean_object* v___y_1766_; lean_object* v___y_1767_; lean_object* v___y_1768_; lean_object* v___y_1769_; lean_object* v___y_1805_; lean_object* v___y_1806_; lean_object* v___y_1807_; lean_object* v___y_1808_; lean_object* v___y_1809_; lean_object* v___y_1810_; lean_object* v___y_1811_; lean_object* v___y_1812_; lean_object* v___y_1813_; lean_object* v_infosNew_1829_; lean_object* v___y_1830_; lean_object* v___y_1831_; lean_object* v___y_1832_; lean_object* v___y_1833_; lean_object* v___y_1834_; lean_object* v___y_1835_; lean_object* v___y_1836_; lean_object* v___y_1837_; uint8_t v___x_1853_; 
v_a_1746_ = lean_ctor_get(v___x_1745_, 0);
lean_inc(v_a_1746_);
lean_dec_ref_known(v___x_1745_, 1);
v___x_1853_ = lean_expr_eqv(v_a_1746_, v_x_1717_);
if (v___x_1853_ == 0)
{
lean_object* v___x_1854_; 
lean_inc(v_a_1746_);
v___x_1854_ = l_Lean_Meta_getFunInfoNArgs(v_a_1746_, v___x_1735_, v___y_1724_, v___y_1725_, v___y_1726_, v___y_1727_);
if (lean_obj_tag(v___x_1854_) == 0)
{
lean_object* v_a_1855_; lean_object* v_paramInfo_1856_; 
v_a_1855_ = lean_ctor_get(v___x_1854_, 0);
lean_inc(v_a_1855_);
lean_dec_ref_known(v___x_1854_, 1);
v_paramInfo_1856_ = lean_ctor_get(v_a_1855_, 0);
lean_inc_ref(v_paramInfo_1856_);
lean_dec(v_a_1855_);
v_infosNew_1829_ = v_paramInfo_1856_;
v___y_1830_ = v___y_1720_;
v___y_1831_ = v___y_1721_;
v___y_1832_ = v___y_1722_;
v___y_1833_ = v___y_1723_;
v___y_1834_ = v___y_1724_;
v___y_1835_ = v___y_1725_;
v___y_1836_ = v___y_1726_;
v___y_1837_ = v___y_1727_;
goto v___jp_1828_;
}
else
{
lean_object* v_a_1857_; lean_object* v___x_1859_; uint8_t v_isShared_1860_; uint8_t v_isSharedCheck_1864_; 
lean_dec(v_a_1746_);
lean_dec(v_refusal_x3f_1740_);
lean_dec_ref(v_paramInfo_1738_);
lean_dec_ref(v_x_1718_);
lean_dec_ref(v_x_1717_);
lean_dec_ref(v_w_1716_);
lean_dec(v_guard_x3f_1715_);
v_a_1857_ = lean_ctor_get(v___x_1854_, 0);
v_isSharedCheck_1864_ = !lean_is_exclusive(v___x_1854_);
if (v_isSharedCheck_1864_ == 0)
{
v___x_1859_ = v___x_1854_;
v_isShared_1860_ = v_isSharedCheck_1864_;
goto v_resetjp_1858_;
}
else
{
lean_inc(v_a_1857_);
lean_dec(v___x_1854_);
v___x_1859_ = lean_box(0);
v_isShared_1860_ = v_isSharedCheck_1864_;
goto v_resetjp_1858_;
}
v_resetjp_1858_:
{
lean_object* v___x_1862_; 
if (v_isShared_1860_ == 0)
{
v___x_1862_ = v___x_1859_;
goto v_reusejp_1861_;
}
else
{
lean_object* v_reuseFailAlloc_1863_; 
v_reuseFailAlloc_1863_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1863_, 0, v_a_1857_);
v___x_1862_ = v_reuseFailAlloc_1863_;
goto v_reusejp_1861_;
}
v_reusejp_1861_:
{
return v___x_1862_;
}
}
}
}
else
{
lean_inc_ref(v_paramInfo_1738_);
v_infosNew_1829_ = v_paramInfo_1738_;
v___y_1830_ = v___y_1720_;
v___y_1831_ = v___y_1721_;
v___y_1832_ = v___y_1722_;
v___y_1833_ = v___y_1723_;
v___y_1834_ = v___y_1724_;
v___y_1835_ = v___y_1725_;
v___y_1836_ = v___y_1726_;
v___y_1837_ = v___y_1727_;
goto v___jp_1828_;
}
v___jp_1747_:
{
lean_object* v___x_1757_; lean_object* v___x_1758_; 
v___x_1757_ = l_Lean_mkAppN(v_a_1746_, v___y_1751_);
lean_dec_ref(v___y_1751_);
v___x_1758_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1716_, v_guard_x3f_1715_, v___x_1757_, v___y_1755_, v___y_1749_, v___y_1753_, v___y_1752_, v___y_1756_, v___y_1750_, v___y_1748_, v___y_1754_);
return v___x_1758_;
}
v___jp_1759_:
{
if (lean_obj_tag(v___y_1768_) == 0)
{
lean_dec(v_refusal_x3f_1740_);
lean_dec_ref(v_x_1718_);
lean_dec_ref(v_x_1717_);
v___y_1748_ = v___y_1760_;
v___y_1749_ = v___y_1761_;
v___y_1750_ = v___y_1762_;
v___y_1751_ = v___y_1763_;
v___y_1752_ = v___y_1764_;
v___y_1753_ = v___y_1765_;
v___y_1754_ = v___y_1767_;
v___y_1755_ = v___y_1766_;
v___y_1756_ = v___y_1769_;
goto v___jp_1747_;
}
else
{
lean_object* v___x_1770_; lean_object* v_cache_1771_; lean_object* v_congrCache_1772_; lean_object* v_dsimpCache_1773_; lean_object* v_usedTheorems_1774_; lean_object* v_numSteps_1775_; lean_object* v_diag_1776_; lean_object* v_numRefused_1777_; lean_object* v_resumeRewrite_x3f_1778_; lean_object* v_lastRewrite_x3f_1779_; lean_object* v_nextGuard_x3f_1780_; lean_object* v___x_1782_; uint8_t v_isShared_1783_; uint8_t v_isSharedCheck_1802_; 
lean_dec_ref_known(v___y_1768_, 1);
lean_dec_ref(v___y_1763_);
lean_dec(v_a_1746_);
v___x_1770_ = lean_st_ref_take(v___y_1764_);
v_cache_1771_ = lean_ctor_get(v___x_1770_, 0);
v_congrCache_1772_ = lean_ctor_get(v___x_1770_, 1);
v_dsimpCache_1773_ = lean_ctor_get(v___x_1770_, 2);
v_usedTheorems_1774_ = lean_ctor_get(v___x_1770_, 3);
v_numSteps_1775_ = lean_ctor_get(v___x_1770_, 4);
v_diag_1776_ = lean_ctor_get(v___x_1770_, 5);
v_numRefused_1777_ = lean_ctor_get(v___x_1770_, 6);
v_resumeRewrite_x3f_1778_ = lean_ctor_get(v___x_1770_, 8);
v_lastRewrite_x3f_1779_ = lean_ctor_get(v___x_1770_, 9);
v_nextGuard_x3f_1780_ = lean_ctor_get(v___x_1770_, 10);
v_isSharedCheck_1802_ = !lean_is_exclusive(v___x_1770_);
if (v_isSharedCheck_1802_ == 0)
{
lean_object* v_unused_1803_; 
v_unused_1803_ = lean_ctor_get(v___x_1770_, 7);
lean_dec(v_unused_1803_);
v___x_1782_ = v___x_1770_;
v_isShared_1783_ = v_isSharedCheck_1802_;
goto v_resetjp_1781_;
}
else
{
lean_inc(v_nextGuard_x3f_1780_);
lean_inc(v_lastRewrite_x3f_1779_);
lean_inc(v_resumeRewrite_x3f_1778_);
lean_inc(v_numRefused_1777_);
lean_inc(v_diag_1776_);
lean_inc(v_numSteps_1775_);
lean_inc(v_usedTheorems_1774_);
lean_inc(v_dsimpCache_1773_);
lean_inc(v_congrCache_1772_);
lean_inc(v_cache_1771_);
lean_dec(v___x_1770_);
v___x_1782_ = lean_box(0);
v_isShared_1783_ = v_isSharedCheck_1802_;
goto v_resetjp_1781_;
}
v_resetjp_1781_:
{
lean_object* v___x_1785_; 
if (v_isShared_1783_ == 0)
{
lean_ctor_set(v___x_1782_, 7, v_refusal_x3f_1740_);
v___x_1785_ = v___x_1782_;
goto v_reusejp_1784_;
}
else
{
lean_object* v_reuseFailAlloc_1801_; 
v_reuseFailAlloc_1801_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1801_, 0, v_cache_1771_);
lean_ctor_set(v_reuseFailAlloc_1801_, 1, v_congrCache_1772_);
lean_ctor_set(v_reuseFailAlloc_1801_, 2, v_dsimpCache_1773_);
lean_ctor_set(v_reuseFailAlloc_1801_, 3, v_usedTheorems_1774_);
lean_ctor_set(v_reuseFailAlloc_1801_, 4, v_numSteps_1775_);
lean_ctor_set(v_reuseFailAlloc_1801_, 5, v_diag_1776_);
lean_ctor_set(v_reuseFailAlloc_1801_, 6, v_numRefused_1777_);
lean_ctor_set(v_reuseFailAlloc_1801_, 7, v_refusal_x3f_1740_);
lean_ctor_set(v_reuseFailAlloc_1801_, 8, v_resumeRewrite_x3f_1778_);
lean_ctor_set(v_reuseFailAlloc_1801_, 9, v_lastRewrite_x3f_1779_);
lean_ctor_set(v_reuseFailAlloc_1801_, 10, v_nextGuard_x3f_1780_);
v___x_1785_ = v_reuseFailAlloc_1801_;
goto v_reusejp_1784_;
}
v_reusejp_1784_:
{
lean_object* v___x_1786_; lean_object* v___x_1787_; 
v___x_1786_ = lean_st_ref_put(v___y_1764_, v___x_1785_);
lean_inc(v_guard_x3f_1715_);
lean_inc_ref(v_w_1716_);
v___x_1787_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded(v_w_1716_, v_guard_x3f_1715_, v_x_1717_, v_x_1718_, v___y_1766_, v___y_1761_, v___y_1765_, v___y_1764_, v___y_1769_, v___y_1762_, v___y_1760_, v___y_1767_);
if (lean_obj_tag(v___x_1787_) == 0)
{
lean_object* v_a_1788_; lean_object* v_fst_1789_; lean_object* v_snd_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; 
v_a_1788_ = lean_ctor_get(v___x_1787_, 0);
lean_inc(v_a_1788_);
lean_dec_ref_known(v___x_1787_, 1);
v_fst_1789_ = lean_ctor_get(v_a_1788_, 0);
lean_inc(v_fst_1789_);
v_snd_1790_ = lean_ctor_get(v_a_1788_, 1);
lean_inc(v_snd_1790_);
lean_dec(v_a_1788_);
v___x_1791_ = l_Lean_mkAppN(v_fst_1789_, v_snd_1790_);
lean_dec(v_snd_1790_);
v___x_1792_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1716_, v_guard_x3f_1715_, v___x_1791_, v___y_1766_, v___y_1761_, v___y_1765_, v___y_1764_, v___y_1769_, v___y_1762_, v___y_1760_, v___y_1767_);
return v___x_1792_;
}
else
{
lean_object* v_a_1793_; lean_object* v___x_1795_; uint8_t v_isShared_1796_; uint8_t v_isSharedCheck_1800_; 
lean_dec_ref(v_w_1716_);
lean_dec(v_guard_x3f_1715_);
v_a_1793_ = lean_ctor_get(v___x_1787_, 0);
v_isSharedCheck_1800_ = !lean_is_exclusive(v___x_1787_);
if (v_isSharedCheck_1800_ == 0)
{
v___x_1795_ = v___x_1787_;
v_isShared_1796_ = v_isSharedCheck_1800_;
goto v_resetjp_1794_;
}
else
{
lean_inc(v_a_1793_);
lean_dec(v___x_1787_);
v___x_1795_ = lean_box(0);
v_isShared_1796_ = v_isSharedCheck_1800_;
goto v_resetjp_1794_;
}
v_resetjp_1794_:
{
lean_object* v___x_1798_; 
if (v_isShared_1796_ == 0)
{
v___x_1798_ = v___x_1795_;
goto v_reusejp_1797_;
}
else
{
lean_object* v_reuseFailAlloc_1799_; 
v_reuseFailAlloc_1799_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1799_, 0, v_a_1793_);
v___x_1798_ = v_reuseFailAlloc_1799_;
goto v_reusejp_1797_;
}
v_reusejp_1797_:
{
return v___x_1798_;
}
}
}
}
}
}
}
v___jp_1804_:
{
lean_object* v___x_1814_; 
lean_inc_ref(v___y_1808_);
lean_inc(v_a_1746_);
lean_inc_ref(v_x_1718_);
lean_inc_ref(v_x_1717_);
v___x_1814_ = l_Lean_Meta_Simp_Guarded_checkInstanceArgs(v_x_1717_, v_x_1718_, v_a_1746_, v___y_1808_, v___y_1813_, v___y_1807_, v___y_1805_, v___y_1812_);
if (lean_obj_tag(v___x_1814_) == 0)
{
lean_object* v_a_1815_; uint8_t v___x_1816_; 
v_a_1815_ = lean_ctor_get(v___x_1814_, 0);
lean_inc(v_a_1815_);
lean_dec_ref_known(v___x_1814_, 1);
v___x_1816_ = lean_expr_eqv(v_a_1746_, v_x_1717_);
if (v___x_1816_ == 0)
{
v___y_1760_ = v___y_1805_;
v___y_1761_ = v___y_1806_;
v___y_1762_ = v___y_1807_;
v___y_1763_ = v___y_1808_;
v___y_1764_ = v___y_1809_;
v___y_1765_ = v___y_1810_;
v___y_1766_ = v___y_1811_;
v___y_1767_ = v___y_1812_;
v___y_1768_ = v_a_1815_;
v___y_1769_ = v___y_1813_;
goto v___jp_1759_;
}
else
{
lean_object* v___x_1817_; uint8_t v___x_1818_; 
v___x_1817_ = lean_array_get_size(v___y_1808_);
v___x_1818_ = lean_nat_dec_eq(v___x_1817_, v___x_1735_);
if (v___x_1818_ == 0)
{
v___y_1760_ = v___y_1805_;
v___y_1761_ = v___y_1806_;
v___y_1762_ = v___y_1807_;
v___y_1763_ = v___y_1808_;
v___y_1764_ = v___y_1809_;
v___y_1765_ = v___y_1810_;
v___y_1766_ = v___y_1811_;
v___y_1767_ = v___y_1812_;
v___y_1768_ = v_a_1815_;
v___y_1769_ = v___y_1813_;
goto v___jp_1759_;
}
else
{
uint8_t v___x_1819_; 
v___x_1819_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___redArg(v___y_1808_, v_x_1718_, v___x_1817_);
if (v___x_1819_ == 0)
{
v___y_1760_ = v___y_1805_;
v___y_1761_ = v___y_1806_;
v___y_1762_ = v___y_1807_;
v___y_1763_ = v___y_1808_;
v___y_1764_ = v___y_1809_;
v___y_1765_ = v___y_1810_;
v___y_1766_ = v___y_1811_;
v___y_1767_ = v___y_1812_;
v___y_1768_ = v_a_1815_;
v___y_1769_ = v___y_1813_;
goto v___jp_1759_;
}
else
{
lean_dec(v_a_1815_);
lean_dec(v_refusal_x3f_1740_);
lean_dec_ref(v_x_1718_);
lean_dec_ref(v_x_1717_);
v___y_1748_ = v___y_1805_;
v___y_1749_ = v___y_1806_;
v___y_1750_ = v___y_1807_;
v___y_1751_ = v___y_1808_;
v___y_1752_ = v___y_1809_;
v___y_1753_ = v___y_1810_;
v___y_1754_ = v___y_1812_;
v___y_1755_ = v___y_1811_;
v___y_1756_ = v___y_1813_;
goto v___jp_1747_;
}
}
}
}
else
{
lean_object* v_a_1820_; lean_object* v___x_1822_; uint8_t v_isShared_1823_; uint8_t v_isSharedCheck_1827_; 
lean_dec_ref(v___y_1808_);
lean_dec(v_a_1746_);
lean_dec(v_refusal_x3f_1740_);
lean_dec_ref(v_x_1718_);
lean_dec_ref(v_x_1717_);
lean_dec_ref(v_w_1716_);
lean_dec(v_guard_x3f_1715_);
v_a_1820_ = lean_ctor_get(v___x_1814_, 0);
v_isSharedCheck_1827_ = !lean_is_exclusive(v___x_1814_);
if (v_isSharedCheck_1827_ == 0)
{
v___x_1822_ = v___x_1814_;
v_isShared_1823_ = v_isSharedCheck_1827_;
goto v_resetjp_1821_;
}
else
{
lean_inc(v_a_1820_);
lean_dec(v___x_1814_);
v___x_1822_ = lean_box(0);
v_isShared_1823_ = v_isSharedCheck_1827_;
goto v_resetjp_1821_;
}
v_resetjp_1821_:
{
lean_object* v___x_1825_; 
if (v_isShared_1823_ == 0)
{
v___x_1825_ = v___x_1822_;
goto v_reusejp_1824_;
}
else
{
lean_object* v_reuseFailAlloc_1826_; 
v_reuseFailAlloc_1826_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1826_, 0, v_a_1820_);
v___x_1825_ = v_reuseFailAlloc_1826_;
goto v_reusejp_1824_;
}
v_reusejp_1824_:
{
return v___x_1825_;
}
}
}
}
v___jp_1828_:
{
lean_object* v___x_1838_; lean_object* v___x_1839_; 
v___x_1838_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_w_1716_);
lean_inc_ref(v_x_1718_);
lean_inc(v_a_1746_);
lean_inc(v_guard_x3f_1715_);
v___x_1839_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___redArg(v_guard_x3f_1715_, v_a_1746_, v_x_1718_, v_w_1716_, v___x_1735_, v_infosNew_1829_, v___x_1838_, v_x_1718_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_, v___y_1834_, v___y_1835_, v___y_1836_, v___y_1837_);
if (lean_obj_tag(v___x_1839_) == 0)
{
lean_object* v_a_1840_; uint8_t v___x_1841_; 
v_a_1840_ = lean_ctor_get(v___x_1839_, 0);
lean_inc(v_a_1840_);
lean_dec_ref_known(v___x_1839_, 1);
v___x_1841_ = l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__11___lam__0(v___x_1735_, v_paramInfo_1738_);
lean_dec_ref(v_paramInfo_1738_);
if (v___x_1841_ == 0)
{
uint8_t v___x_1842_; 
v___x_1842_ = l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__11___lam__0(v___x_1735_, v_infosNew_1829_);
lean_dec_ref(v_infosNew_1829_);
if (v___x_1842_ == 0)
{
lean_object* v___x_1843_; lean_object* v___x_1844_; 
lean_dec(v_refusal_x3f_1740_);
lean_dec_ref(v_x_1718_);
lean_dec_ref(v_x_1717_);
v___x_1843_ = l_Lean_mkAppN(v_a_1746_, v_a_1840_);
lean_dec(v_a_1840_);
v___x_1844_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1716_, v_guard_x3f_1715_, v___x_1843_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_, v___y_1834_, v___y_1835_, v___y_1836_, v___y_1837_);
return v___x_1844_;
}
else
{
v___y_1805_ = v___y_1836_;
v___y_1806_ = v___y_1831_;
v___y_1807_ = v___y_1835_;
v___y_1808_ = v_a_1840_;
v___y_1809_ = v___y_1833_;
v___y_1810_ = v___y_1832_;
v___y_1811_ = v___y_1830_;
v___y_1812_ = v___y_1837_;
v___y_1813_ = v___y_1834_;
goto v___jp_1804_;
}
}
else
{
lean_dec_ref(v_infosNew_1829_);
v___y_1805_ = v___y_1836_;
v___y_1806_ = v___y_1831_;
v___y_1807_ = v___y_1835_;
v___y_1808_ = v_a_1840_;
v___y_1809_ = v___y_1833_;
v___y_1810_ = v___y_1832_;
v___y_1811_ = v___y_1830_;
v___y_1812_ = v___y_1837_;
v___y_1813_ = v___y_1834_;
goto v___jp_1804_;
}
}
else
{
lean_object* v_a_1845_; lean_object* v___x_1847_; uint8_t v_isShared_1848_; uint8_t v_isSharedCheck_1852_; 
lean_dec_ref(v_infosNew_1829_);
lean_dec(v_a_1746_);
lean_dec(v_refusal_x3f_1740_);
lean_dec_ref(v_paramInfo_1738_);
lean_dec_ref(v_x_1718_);
lean_dec_ref(v_x_1717_);
lean_dec_ref(v_w_1716_);
lean_dec(v_guard_x3f_1715_);
v_a_1845_ = lean_ctor_get(v___x_1839_, 0);
v_isSharedCheck_1852_ = !lean_is_exclusive(v___x_1839_);
if (v_isSharedCheck_1852_ == 0)
{
v___x_1847_ = v___x_1839_;
v_isShared_1848_ = v_isSharedCheck_1852_;
goto v_resetjp_1846_;
}
else
{
lean_inc(v_a_1845_);
lean_dec(v___x_1839_);
v___x_1847_ = lean_box(0);
v_isShared_1848_ = v_isSharedCheck_1852_;
goto v_resetjp_1846_;
}
v_resetjp_1846_:
{
lean_object* v___x_1850_; 
if (v_isShared_1848_ == 0)
{
v___x_1850_ = v___x_1847_;
goto v_reusejp_1849_;
}
else
{
lean_object* v_reuseFailAlloc_1851_; 
v_reuseFailAlloc_1851_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1851_, 0, v_a_1845_);
v___x_1850_ = v_reuseFailAlloc_1851_;
goto v_reusejp_1849_;
}
v_reusejp_1849_:
{
return v___x_1850_;
}
}
}
}
}
else
{
lean_dec(v_refusal_x3f_1740_);
lean_dec_ref(v_paramInfo_1738_);
lean_dec_ref(v_x_1718_);
lean_dec_ref(v_x_1717_);
lean_dec_ref(v_w_1716_);
lean_dec(v_guard_x3f_1715_);
return v___x_1745_;
}
}
else
{
lean_object* v_a_1865_; lean_object* v___x_1867_; uint8_t v_isShared_1868_; uint8_t v_isSharedCheck_1872_; 
lean_dec(v_refusal_x3f_1740_);
lean_dec_ref(v_paramInfo_1738_);
lean_dec_ref(v_x_1718_);
lean_dec_ref(v_x_1717_);
lean_dec_ref(v_w_1716_);
lean_dec(v_guard_x3f_1715_);
v_a_1865_ = lean_ctor_get(v___x_1743_, 0);
v_isSharedCheck_1872_ = !lean_is_exclusive(v___x_1743_);
if (v_isSharedCheck_1872_ == 0)
{
v___x_1867_ = v___x_1743_;
v_isShared_1868_ = v_isSharedCheck_1872_;
goto v_resetjp_1866_;
}
else
{
lean_inc(v_a_1865_);
lean_dec(v___x_1743_);
v___x_1867_ = lean_box(0);
v_isShared_1868_ = v_isSharedCheck_1872_;
goto v_resetjp_1866_;
}
v_resetjp_1866_:
{
lean_object* v___x_1870_; 
if (v_isShared_1868_ == 0)
{
v___x_1870_ = v___x_1867_;
goto v_reusejp_1869_;
}
else
{
lean_object* v_reuseFailAlloc_1871_; 
v_reuseFailAlloc_1871_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1871_, 0, v_a_1865_);
v___x_1870_ = v_reuseFailAlloc_1871_;
goto v_reusejp_1869_;
}
v_reusejp_1869_:
{
return v___x_1870_;
}
}
}
}
else
{
lean_object* v_a_1873_; lean_object* v___x_1875_; uint8_t v_isShared_1876_; uint8_t v_isSharedCheck_1880_; 
lean_dec_ref(v_x_1718_);
lean_dec_ref(v_x_1717_);
lean_dec_ref(v_w_1716_);
lean_dec(v_guard_x3f_1715_);
v_a_1873_ = lean_ctor_get(v___x_1736_, 0);
v_isSharedCheck_1880_ = !lean_is_exclusive(v___x_1736_);
if (v_isSharedCheck_1880_ == 0)
{
v___x_1875_ = v___x_1736_;
v_isShared_1876_ = v_isSharedCheck_1880_;
goto v_resetjp_1874_;
}
else
{
lean_inc(v_a_1873_);
lean_dec(v___x_1736_);
v___x_1875_ = lean_box(0);
v_isShared_1876_ = v_isSharedCheck_1880_;
goto v_resetjp_1874_;
}
v_resetjp_1874_:
{
lean_object* v___x_1878_; 
if (v_isShared_1876_ == 0)
{
v___x_1878_ = v___x_1875_;
goto v_reusejp_1877_;
}
else
{
lean_object* v_reuseFailAlloc_1879_; 
v_reuseFailAlloc_1879_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1879_, 0, v_a_1873_);
v___x_1878_ = v_reuseFailAlloc_1879_;
goto v_reusejp_1877_;
}
v_reusejp_1877_:
{
return v___x_1878_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp(lean_object* v_w_1881_, lean_object* v_guard_x3f_1882_, lean_object* v_e_1883_, lean_object* v_a_1884_, lean_object* v_a_1885_, lean_object* v_a_1886_, lean_object* v_a_1887_, lean_object* v_a_1888_, lean_object* v_a_1889_, lean_object* v_a_1890_, lean_object* v_a_1891_){
_start:
{
lean_object* v_dummy_1893_; lean_object* v_nargs_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; 
v_dummy_1893_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp___closed__0, &l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp___closed__0_once, _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp___closed__0);
v_nargs_1894_ = l_Lean_Expr_getAppNumArgs(v_e_1883_);
lean_inc(v_nargs_1894_);
v___x_1895_ = lean_mk_array(v_nargs_1894_, v_dummy_1893_);
v___x_1896_ = lean_unsigned_to_nat(1u);
v___x_1897_ = lean_nat_sub(v_nargs_1894_, v___x_1896_);
lean_dec(v_nargs_1894_);
v___x_1898_ = l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__11(v_guard_x3f_1882_, v_w_1881_, v_e_1883_, v___x_1895_, v___x_1897_, v_a_1884_, v_a_1885_, v_a_1886_, v_a_1887_, v_a_1888_, v_a_1889_, v_a_1890_, v_a_1891_);
return v___x_1898_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren(lean_object* v_w_1899_, lean_object* v_guard_x3f_1900_, lean_object* v_e_1901_, lean_object* v_a_1902_, lean_object* v_a_1903_, lean_object* v_a_1904_, lean_object* v_a_1905_, lean_object* v_a_1906_, lean_object* v_a_1907_, lean_object* v_a_1908_, lean_object* v_a_1909_){
_start:
{
switch(lean_obj_tag(v_e_1901_))
{
case 7:
{
lean_object* v___x_1911_; lean_object* v___x_1912_; 
v___x_1911_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___closed__0));
v___x_1912_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall(v_w_1899_, v_guard_x3f_1900_, v___x_1911_, v_e_1901_, v_a_1902_, v_a_1903_, v_a_1904_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_, v_a_1909_);
return v___x_1912_;
}
case 6:
{
lean_object* v___x_1913_; lean_object* v___x_1914_; 
v___x_1913_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___closed__0));
v___x_1914_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda(v_w_1899_, v_guard_x3f_1900_, v___x_1913_, v_e_1901_, v_a_1902_, v_a_1903_, v_a_1904_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_, v_a_1909_);
return v___x_1914_;
}
case 8:
{
lean_object* v___x_1915_; lean_object* v___x_1916_; 
v___x_1915_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___closed__0));
v___x_1916_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet(v_w_1899_, v_guard_x3f_1900_, v___x_1915_, v_e_1901_, v_a_1902_, v_a_1903_, v_a_1904_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_, v_a_1909_);
return v___x_1916_;
}
case 5:
{
lean_object* v___x_1917_; 
v___x_1917_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp(v_w_1899_, v_guard_x3f_1900_, v_e_1901_, v_a_1902_, v_a_1903_, v_a_1904_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_, v_a_1909_);
return v___x_1917_;
}
case 10:
{
lean_object* v_data_1918_; lean_object* v_expr_1919_; lean_object* v___f_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; 
v_data_1918_ = lean_ctor_get(v_e_1901_, 0);
v_expr_1919_ = lean_ctor_get(v_e_1901_, 1);
lean_inc_ref(v_e_1901_);
lean_inc(v_data_1918_);
lean_inc_ref_n(v_expr_1919_, 2);
v___f_1920_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__0___boxed), 9, 3);
lean_closure_set(v___f_1920_, 0, v_expr_1919_);
lean_closure_set(v___f_1920_, 1, v_data_1918_);
lean_closure_set(v___f_1920_, 2, v_e_1901_);
lean_inc(v_guard_x3f_1900_);
v___x_1921_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_1900_, v___f_1920_);
lean_inc_ref(v_w_1899_);
v___x_1922_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1899_, v___x_1921_, v_expr_1919_, v_a_1902_, v_a_1903_, v_a_1904_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_, v_a_1909_);
if (lean_obj_tag(v___x_1922_) == 0)
{
lean_object* v_a_1923_; size_t v___x_1924_; size_t v___x_1925_; uint8_t v___x_1926_; 
v_a_1923_ = lean_ctor_get(v___x_1922_, 0);
lean_inc(v_a_1923_);
lean_dec_ref_known(v___x_1922_, 1);
v___x_1924_ = lean_ptr_addr(v_expr_1919_);
v___x_1925_ = lean_ptr_addr(v_a_1923_);
v___x_1926_ = lean_usize_dec_eq(v___x_1924_, v___x_1925_);
if (v___x_1926_ == 0)
{
lean_object* v___x_1927_; lean_object* v___x_1928_; 
lean_inc(v_data_1918_);
lean_dec_ref_known(v_e_1901_, 2);
v___x_1927_ = l_Lean_Expr_mdata___override(v_data_1918_, v_a_1923_);
v___x_1928_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1899_, v_guard_x3f_1900_, v___x_1927_, v_a_1902_, v_a_1903_, v_a_1904_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_, v_a_1909_);
return v___x_1928_;
}
else
{
lean_object* v___x_1929_; 
lean_dec(v_a_1923_);
v___x_1929_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1899_, v_guard_x3f_1900_, v_e_1901_, v_a_1902_, v_a_1903_, v_a_1904_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_, v_a_1909_);
return v___x_1929_;
}
}
else
{
lean_dec_ref_known(v_e_1901_, 2);
lean_dec(v_guard_x3f_1900_);
lean_dec_ref(v_w_1899_);
return v___x_1922_;
}
}
case 11:
{
lean_object* v_typeName_1930_; lean_object* v_idx_1931_; lean_object* v_struct_1932_; lean_object* v___f_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; 
v_typeName_1930_ = lean_ctor_get(v_e_1901_, 0);
v_idx_1931_ = lean_ctor_get(v_e_1901_, 1);
v_struct_1932_ = lean_ctor_get(v_e_1901_, 2);
lean_inc_ref(v_e_1901_);
lean_inc(v_idx_1931_);
lean_inc(v_typeName_1930_);
lean_inc_ref_n(v_struct_1932_, 2);
v___f_1933_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__1___boxed), 10, 4);
lean_closure_set(v___f_1933_, 0, v_struct_1932_);
lean_closure_set(v___f_1933_, 1, v_typeName_1930_);
lean_closure_set(v___f_1933_, 2, v_idx_1931_);
lean_closure_set(v___f_1933_, 3, v_e_1901_);
lean_inc(v_guard_x3f_1900_);
v___x_1934_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_1900_, v___f_1933_);
lean_inc_ref(v_w_1899_);
v___x_1935_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1899_, v___x_1934_, v_struct_1932_, v_a_1902_, v_a_1903_, v_a_1904_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_, v_a_1909_);
if (lean_obj_tag(v___x_1935_) == 0)
{
lean_object* v_a_1936_; size_t v___x_1937_; size_t v___x_1938_; uint8_t v___x_1939_; 
v_a_1936_ = lean_ctor_get(v___x_1935_, 0);
lean_inc(v_a_1936_);
lean_dec_ref_known(v___x_1935_, 1);
v___x_1937_ = lean_ptr_addr(v_struct_1932_);
v___x_1938_ = lean_ptr_addr(v_a_1936_);
v___x_1939_ = lean_usize_dec_eq(v___x_1937_, v___x_1938_);
if (v___x_1939_ == 0)
{
lean_object* v___x_1940_; lean_object* v___x_1941_; 
lean_inc(v_idx_1931_);
lean_inc(v_typeName_1930_);
lean_dec_ref_known(v_e_1901_, 3);
v___x_1940_ = l_Lean_Expr_proj___override(v_typeName_1930_, v_idx_1931_, v_a_1936_);
v___x_1941_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1899_, v_guard_x3f_1900_, v___x_1940_, v_a_1902_, v_a_1903_, v_a_1904_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_, v_a_1909_);
return v___x_1941_;
}
else
{
lean_object* v___x_1942_; 
lean_dec(v_a_1936_);
v___x_1942_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1899_, v_guard_x3f_1900_, v_e_1901_, v_a_1902_, v_a_1903_, v_a_1904_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_, v_a_1909_);
return v___x_1942_;
}
}
else
{
lean_dec_ref_known(v_e_1901_, 3);
lean_dec(v_guard_x3f_1900_);
lean_dec_ref(v_w_1899_);
return v___x_1935_;
}
}
default: 
{
lean_object* v___x_1943_; 
v___x_1943_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1899_, v_guard_x3f_1900_, v_e_1901_, v_a_1902_, v_a_1903_, v_a_1904_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_, v_a_1909_);
return v___x_1943_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps(lean_object* v_w_1944_, lean_object* v_guard_x3f_1945_, lean_object* v_e_1946_, lean_object* v_a_1947_, lean_object* v_a_1948_, lean_object* v_a_1949_, lean_object* v_a_1950_, lean_object* v_a_1951_, lean_object* v_a_1952_, lean_object* v_a_1953_, lean_object* v_a_1954_){
_start:
{
lean_object* v_toCold_1956_; lean_object* v_currRecDepth_1957_; lean_object* v_ref_1958_; uint16_t v_optionFlags_1959_; uint8_t v_suppressElabErrors_1960_; uint8_t v_checkDeprecated_1961_; uint8_t v_isRecordingDeps_1962_; lean_object* v_maxRecDepth_1963_; lean_object* v___x_1964_; lean_object* v___x_2003_; uint8_t v___x_2004_; 
v_toCold_1956_ = lean_ctor_get(v_a_1953_, 0);
v_currRecDepth_1957_ = lean_ctor_get(v_a_1953_, 1);
v_ref_1958_ = lean_ctor_get(v_a_1953_, 2);
v_optionFlags_1959_ = lean_ctor_get_uint16(v_a_1953_, sizeof(void*)*3);
v_suppressElabErrors_1960_ = lean_ctor_get_uint8(v_a_1953_, sizeof(void*)*3 + 2);
v_checkDeprecated_1961_ = lean_ctor_get_uint8(v_a_1953_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1962_ = lean_ctor_get_uint8(v_a_1953_, sizeof(void*)*3 + 4);
v_maxRecDepth_1963_ = lean_ctor_get(v_toCold_1956_, 3);
v___x_1964_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps___closed__0));
v___x_2003_ = lean_unsigned_to_nat(0u);
v___x_2004_ = lean_nat_dec_eq(v_maxRecDepth_1963_, v___x_2003_);
if (v___x_2004_ == 0)
{
uint8_t v___x_2005_; 
v___x_2005_ = lean_nat_dec_eq(v_currRecDepth_1957_, v_maxRecDepth_1963_);
if (v___x_2005_ == 0)
{
goto v___jp_1965_;
}
else
{
lean_object* v___x_2006_; 
lean_dec_ref(v_e_1946_);
lean_dec(v_guard_x3f_1945_);
lean_dec_ref(v_w_1944_);
lean_inc(v_ref_1958_);
v___x_2006_ = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg(v_ref_1958_);
return v___x_2006_;
}
}
else
{
goto v___jp_1965_;
}
v___jp_1965_:
{
lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; 
v___x_1966_ = lean_unsigned_to_nat(1u);
v___x_1967_ = lean_nat_add(v_currRecDepth_1957_, v___x_1966_);
lean_inc(v_ref_1958_);
lean_inc_ref(v_toCold_1956_);
v___x_1968_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1968_, 0, v_toCold_1956_);
lean_ctor_set(v___x_1968_, 1, v___x_1967_);
lean_ctor_set(v___x_1968_, 2, v_ref_1958_);
lean_ctor_set_uint16(v___x_1968_, sizeof(void*)*3, v_optionFlags_1959_);
lean_ctor_set_uint8(v___x_1968_, sizeof(void*)*3 + 2, v_suppressElabErrors_1960_);
lean_ctor_set_uint8(v___x_1968_, sizeof(void*)*3 + 3, v_checkDeprecated_1961_);
lean_ctor_set_uint8(v___x_1968_, sizeof(void*)*3 + 4, v_isRecordingDeps_1962_);
v___x_1969_ = l_Lean_Core_checkSystem(v___x_1964_, v___x_1968_, v_a_1954_);
if (lean_obj_tag(v___x_1969_) == 0)
{
lean_object* v_pre_1970_; lean_object* v___x_1971_; 
lean_dec_ref_known(v___x_1969_, 1);
v_pre_1970_ = lean_ctor_get(v_w_1944_, 0);
lean_inc_ref(v_pre_1970_);
lean_inc(v_a_1954_);
lean_inc_ref(v___x_1968_);
lean_inc(v_a_1952_);
lean_inc_ref(v_a_1951_);
lean_inc(v_a_1950_);
lean_inc_ref(v_a_1949_);
lean_inc(v_a_1948_);
lean_inc_ref(v_e_1946_);
lean_inc(v_guard_x3f_1945_);
v___x_1971_ = lean_apply_10(v_pre_1970_, v_guard_x3f_1945_, v_e_1946_, v_a_1948_, v_a_1949_, v_a_1950_, v_a_1951_, v_a_1952_, v___x_1968_, v_a_1954_, lean_box(0));
if (lean_obj_tag(v___x_1971_) == 0)
{
lean_object* v_a_1972_; lean_object* v___x_1974_; uint8_t v_isShared_1975_; uint8_t v_isSharedCheck_1986_; 
v_a_1972_ = lean_ctor_get(v___x_1971_, 0);
v_isSharedCheck_1986_ = !lean_is_exclusive(v___x_1971_);
if (v_isSharedCheck_1986_ == 0)
{
v___x_1974_ = v___x_1971_;
v_isShared_1975_ = v_isSharedCheck_1986_;
goto v_resetjp_1973_;
}
else
{
lean_inc(v_a_1972_);
lean_dec(v___x_1971_);
v___x_1974_ = lean_box(0);
v_isShared_1975_ = v_isSharedCheck_1986_;
goto v_resetjp_1973_;
}
v_resetjp_1973_:
{
switch(lean_obj_tag(v_a_1972_))
{
case 0:
{
lean_object* v_e_1976_; lean_object* v___x_1978_; 
lean_dec_ref_known(v___x_1968_, 3);
lean_dec_ref(v_e_1946_);
lean_dec(v_guard_x3f_1945_);
lean_dec_ref(v_w_1944_);
v_e_1976_ = lean_ctor_get(v_a_1972_, 0);
lean_inc_ref(v_e_1976_);
lean_dec_ref_known(v_a_1972_, 1);
if (v_isShared_1975_ == 0)
{
lean_ctor_set(v___x_1974_, 0, v_e_1976_);
v___x_1978_ = v___x_1974_;
goto v_reusejp_1977_;
}
else
{
lean_object* v_reuseFailAlloc_1979_; 
v_reuseFailAlloc_1979_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1979_, 0, v_e_1976_);
v___x_1978_ = v_reuseFailAlloc_1979_;
goto v_reusejp_1977_;
}
v_reusejp_1977_:
{
return v___x_1978_;
}
}
case 1:
{
lean_object* v_e_1980_; lean_object* v___x_1981_; 
lean_del_object(v___x_1974_);
lean_dec_ref(v_e_1946_);
v_e_1980_ = lean_ctor_get(v_a_1972_, 0);
lean_inc_ref(v_e_1980_);
lean_dec_ref_known(v_a_1972_, 1);
v___x_1981_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1944_, v_guard_x3f_1945_, v_e_1980_, v_a_1947_, v_a_1948_, v_a_1949_, v_a_1950_, v_a_1951_, v_a_1952_, v___x_1968_, v_a_1954_);
lean_dec_ref_known(v___x_1968_, 3);
return v___x_1981_;
}
default: 
{
lean_object* v_e_x3f_1982_; 
lean_del_object(v___x_1974_);
v_e_x3f_1982_ = lean_ctor_get(v_a_1972_, 0);
lean_inc(v_e_x3f_1982_);
lean_dec_ref_known(v_a_1972_, 1);
if (lean_obj_tag(v_e_x3f_1982_) == 0)
{
lean_object* v___x_1983_; 
v___x_1983_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren(v_w_1944_, v_guard_x3f_1945_, v_e_1946_, v_a_1947_, v_a_1948_, v_a_1949_, v_a_1950_, v_a_1951_, v_a_1952_, v___x_1968_, v_a_1954_);
lean_dec_ref_known(v___x_1968_, 3);
return v___x_1983_;
}
else
{
lean_object* v_val_1984_; lean_object* v___x_1985_; 
lean_dec_ref(v_e_1946_);
v_val_1984_ = lean_ctor_get(v_e_x3f_1982_, 0);
lean_inc(v_val_1984_);
lean_dec_ref_known(v_e_x3f_1982_, 1);
v___x_1985_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren(v_w_1944_, v_guard_x3f_1945_, v_val_1984_, v_a_1947_, v_a_1948_, v_a_1949_, v_a_1950_, v_a_1951_, v_a_1952_, v___x_1968_, v_a_1954_);
lean_dec_ref_known(v___x_1968_, 3);
return v___x_1985_;
}
}
}
}
}
else
{
lean_object* v_a_1987_; lean_object* v___x_1989_; uint8_t v_isShared_1990_; uint8_t v_isSharedCheck_1994_; 
lean_dec_ref_known(v___x_1968_, 3);
lean_dec_ref(v_e_1946_);
lean_dec(v_guard_x3f_1945_);
lean_dec_ref(v_w_1944_);
v_a_1987_ = lean_ctor_get(v___x_1971_, 0);
v_isSharedCheck_1994_ = !lean_is_exclusive(v___x_1971_);
if (v_isSharedCheck_1994_ == 0)
{
v___x_1989_ = v___x_1971_;
v_isShared_1990_ = v_isSharedCheck_1994_;
goto v_resetjp_1988_;
}
else
{
lean_inc(v_a_1987_);
lean_dec(v___x_1971_);
v___x_1989_ = lean_box(0);
v_isShared_1990_ = v_isSharedCheck_1994_;
goto v_resetjp_1988_;
}
v_resetjp_1988_:
{
lean_object* v___x_1992_; 
if (v_isShared_1990_ == 0)
{
v___x_1992_ = v___x_1989_;
goto v_reusejp_1991_;
}
else
{
lean_object* v_reuseFailAlloc_1993_; 
v_reuseFailAlloc_1993_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1993_, 0, v_a_1987_);
v___x_1992_ = v_reuseFailAlloc_1993_;
goto v_reusejp_1991_;
}
v_reusejp_1991_:
{
return v___x_1992_;
}
}
}
}
else
{
lean_object* v_a_1995_; lean_object* v___x_1997_; uint8_t v_isShared_1998_; uint8_t v_isSharedCheck_2002_; 
lean_dec_ref_known(v___x_1968_, 3);
lean_dec_ref(v_e_1946_);
lean_dec(v_guard_x3f_1945_);
lean_dec_ref(v_w_1944_);
v_a_1995_ = lean_ctor_get(v___x_1969_, 0);
v_isSharedCheck_2002_ = !lean_is_exclusive(v___x_1969_);
if (v_isSharedCheck_2002_ == 0)
{
v___x_1997_ = v___x_1969_;
v_isShared_1998_ = v_isSharedCheck_2002_;
goto v_resetjp_1996_;
}
else
{
lean_inc(v_a_1995_);
lean_dec(v___x_1969_);
v___x_1997_ = lean_box(0);
v_isShared_1998_ = v_isSharedCheck_2002_;
goto v_resetjp_1996_;
}
v_resetjp_1996_:
{
lean_object* v___x_2000_; 
if (v_isShared_1998_ == 0)
{
v___x_2000_ = v___x_1997_;
goto v_reusejp_1999_;
}
else
{
lean_object* v_reuseFailAlloc_2001_; 
v_reuseFailAlloc_2001_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2001_, 0, v_a_1995_);
v___x_2000_ = v_reuseFailAlloc_2001_;
goto v_reusejp_1999_;
}
v_reusejp_1999_:
{
return v___x_2000_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(lean_object* v_w_2007_, lean_object* v_guard_x3f_2008_, lean_object* v_e_2009_, lean_object* v_a_2010_, lean_object* v_a_2011_, lean_object* v_a_2012_, lean_object* v_a_2013_, lean_object* v_a_2014_, lean_object* v_a_2015_, lean_object* v_a_2016_, lean_object* v_a_2017_){
_start:
{
if (lean_obj_tag(v_guard_x3f_2008_) == 1)
{
lean_object* v_val_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; 
v_val_2019_ = lean_ctor_get(v_guard_x3f_2008_, 0);
v___x_2020_ = lean_box(0);
lean_inc_ref(v_e_2009_);
lean_inc_ref(v_w_2007_);
v___x_2021_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_2007_, v___x_2020_, v_e_2009_, v_a_2010_, v_a_2011_, v_a_2012_, v_a_2013_, v_a_2014_, v_a_2015_, v_a_2016_, v_a_2017_);
if (lean_obj_tag(v___x_2021_) == 0)
{
lean_object* v_a_2022_; lean_object* v___x_2024_; uint8_t v_isShared_2025_; uint8_t v_isSharedCheck_2048_; 
v_a_2022_ = lean_ctor_get(v___x_2021_, 0);
v_isSharedCheck_2048_ = !lean_is_exclusive(v___x_2021_);
if (v_isSharedCheck_2048_ == 0)
{
v___x_2024_ = v___x_2021_;
v_isShared_2025_ = v_isSharedCheck_2048_;
goto v_resetjp_2023_;
}
else
{
lean_inc(v_a_2022_);
lean_dec(v___x_2021_);
v___x_2024_ = lean_box(0);
v_isShared_2025_ = v_isSharedCheck_2048_;
goto v_resetjp_2023_;
}
v_resetjp_2023_:
{
uint8_t v___x_2026_; 
v___x_2026_ = lean_expr_eqv(v_a_2022_, v_e_2009_);
if (v___x_2026_ == 0)
{
lean_object* v___x_2027_; 
lean_del_object(v___x_2024_);
lean_inc(v_val_2019_);
lean_inc(v_a_2017_);
lean_inc_ref(v_a_2016_);
lean_inc(v_a_2015_);
lean_inc_ref(v_a_2014_);
lean_inc(v_a_2022_);
v___x_2027_ = lean_apply_6(v_val_2019_, v_a_2022_, v_a_2014_, v_a_2015_, v_a_2016_, v_a_2017_, lean_box(0));
if (lean_obj_tag(v___x_2027_) == 0)
{
lean_object* v_a_2028_; lean_object* v___x_2030_; uint8_t v_isShared_2031_; uint8_t v_isSharedCheck_2036_; 
v_a_2028_ = lean_ctor_get(v___x_2027_, 0);
v_isSharedCheck_2036_ = !lean_is_exclusive(v___x_2027_);
if (v_isSharedCheck_2036_ == 0)
{
v___x_2030_ = v___x_2027_;
v_isShared_2031_ = v_isSharedCheck_2036_;
goto v_resetjp_2029_;
}
else
{
lean_inc(v_a_2028_);
lean_dec(v___x_2027_);
v___x_2030_ = lean_box(0);
v_isShared_2031_ = v_isSharedCheck_2036_;
goto v_resetjp_2029_;
}
v_resetjp_2029_:
{
if (lean_obj_tag(v_a_2028_) == 0)
{
lean_object* v___x_2033_; 
lean_dec_ref_known(v_guard_x3f_2008_, 1);
lean_dec_ref(v_e_2009_);
lean_dec_ref(v_w_2007_);
if (v_isShared_2031_ == 0)
{
lean_ctor_set(v___x_2030_, 0, v_a_2022_);
v___x_2033_ = v___x_2030_;
goto v_reusejp_2032_;
}
else
{
lean_object* v_reuseFailAlloc_2034_; 
v_reuseFailAlloc_2034_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2034_, 0, v_a_2022_);
v___x_2033_ = v_reuseFailAlloc_2034_;
goto v_reusejp_2032_;
}
v_reusejp_2032_:
{
return v___x_2033_;
}
}
else
{
lean_object* v___x_2035_; 
lean_dec_ref_known(v_a_2028_, 1);
lean_del_object(v___x_2030_);
lean_dec(v_a_2022_);
v___x_2035_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps(v_w_2007_, v_guard_x3f_2008_, v_e_2009_, v_a_2010_, v_a_2011_, v_a_2012_, v_a_2013_, v_a_2014_, v_a_2015_, v_a_2016_, v_a_2017_);
return v___x_2035_;
}
}
}
else
{
lean_object* v_a_2037_; lean_object* v___x_2039_; uint8_t v_isShared_2040_; uint8_t v_isSharedCheck_2044_; 
lean_dec(v_a_2022_);
lean_dec_ref_known(v_guard_x3f_2008_, 1);
lean_dec_ref(v_e_2009_);
lean_dec_ref(v_w_2007_);
v_a_2037_ = lean_ctor_get(v___x_2027_, 0);
v_isSharedCheck_2044_ = !lean_is_exclusive(v___x_2027_);
if (v_isSharedCheck_2044_ == 0)
{
v___x_2039_ = v___x_2027_;
v_isShared_2040_ = v_isSharedCheck_2044_;
goto v_resetjp_2038_;
}
else
{
lean_inc(v_a_2037_);
lean_dec(v___x_2027_);
v___x_2039_ = lean_box(0);
v_isShared_2040_ = v_isSharedCheck_2044_;
goto v_resetjp_2038_;
}
v_resetjp_2038_:
{
lean_object* v___x_2042_; 
if (v_isShared_2040_ == 0)
{
v___x_2042_ = v___x_2039_;
goto v_reusejp_2041_;
}
else
{
lean_object* v_reuseFailAlloc_2043_; 
v_reuseFailAlloc_2043_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2043_, 0, v_a_2037_);
v___x_2042_ = v_reuseFailAlloc_2043_;
goto v_reusejp_2041_;
}
v_reusejp_2041_:
{
return v___x_2042_;
}
}
}
}
else
{
lean_object* v___x_2046_; 
lean_dec(v_a_2022_);
lean_dec_ref_known(v_guard_x3f_2008_, 1);
lean_dec_ref(v_w_2007_);
if (v_isShared_2025_ == 0)
{
lean_ctor_set(v___x_2024_, 0, v_e_2009_);
v___x_2046_ = v___x_2024_;
goto v_reusejp_2045_;
}
else
{
lean_object* v_reuseFailAlloc_2047_; 
v_reuseFailAlloc_2047_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2047_, 0, v_e_2009_);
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
lean_dec_ref_known(v_guard_x3f_2008_, 1);
lean_dec_ref(v_e_2009_);
lean_dec_ref(v_w_2007_);
return v___x_2021_;
}
}
else
{
lean_object* v___x_2049_; lean_object* v___x_2050_; 
lean_dec(v_guard_x3f_2008_);
v___x_2049_ = lean_st_ref_get(v_a_2010_);
v___x_2050_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0___redArg(v___x_2049_, v_e_2009_);
lean_dec(v___x_2049_);
if (lean_obj_tag(v___x_2050_) == 0)
{
lean_object* v___x_2051_; lean_object* v___x_2052_; 
v___x_2051_ = lean_box(0);
lean_inc_ref(v_e_2009_);
v___x_2052_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps(v_w_2007_, v___x_2051_, v_e_2009_, v_a_2010_, v_a_2011_, v_a_2012_, v_a_2013_, v_a_2014_, v_a_2015_, v_a_2016_, v_a_2017_);
if (lean_obj_tag(v___x_2052_) == 0)
{
lean_object* v_a_2053_; lean_object* v___x_2055_; uint8_t v_isShared_2056_; uint8_t v_isSharedCheck_2063_; 
v_a_2053_ = lean_ctor_get(v___x_2052_, 0);
v_isSharedCheck_2063_ = !lean_is_exclusive(v___x_2052_);
if (v_isSharedCheck_2063_ == 0)
{
v___x_2055_ = v___x_2052_;
v_isShared_2056_ = v_isSharedCheck_2063_;
goto v_resetjp_2054_;
}
else
{
lean_inc(v_a_2053_);
lean_dec(v___x_2052_);
v___x_2055_ = lean_box(0);
v_isShared_2056_ = v_isSharedCheck_2063_;
goto v_resetjp_2054_;
}
v_resetjp_2054_:
{
lean_object* v___x_2057_; lean_object* v___x_2058_; lean_object* v___x_2059_; lean_object* v___x_2061_; 
v___x_2057_ = lean_st_ref_take(v_a_2010_);
lean_inc(v_a_2053_);
v___x_2058_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1___redArg(v___x_2057_, v_e_2009_, v_a_2053_);
v___x_2059_ = lean_st_ref_put(v_a_2010_, v___x_2058_);
if (v_isShared_2056_ == 0)
{
v___x_2061_ = v___x_2055_;
goto v_reusejp_2060_;
}
else
{
lean_object* v_reuseFailAlloc_2062_; 
v_reuseFailAlloc_2062_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2062_, 0, v_a_2053_);
v___x_2061_ = v_reuseFailAlloc_2062_;
goto v_reusejp_2060_;
}
v_reusejp_2060_:
{
return v___x_2061_;
}
}
}
else
{
lean_dec_ref(v_e_2009_);
return v___x_2052_;
}
}
else
{
lean_object* v_val_2064_; lean_object* v___x_2066_; uint8_t v_isShared_2067_; uint8_t v_isSharedCheck_2071_; 
lean_dec_ref(v_e_2009_);
lean_dec_ref(v_w_2007_);
v_val_2064_ = lean_ctor_get(v___x_2050_, 0);
v_isSharedCheck_2071_ = !lean_is_exclusive(v___x_2050_);
if (v_isSharedCheck_2071_ == 0)
{
v___x_2066_ = v___x_2050_;
v_isShared_2067_ = v_isSharedCheck_2071_;
goto v_resetjp_2065_;
}
else
{
lean_inc(v_val_2064_);
lean_dec(v___x_2050_);
v___x_2066_ = lean_box(0);
v_isShared_2067_ = v_isSharedCheck_2071_;
goto v_resetjp_2065_;
}
v_resetjp_2065_:
{
lean_object* v___x_2069_; 
if (v_isShared_2067_ == 0)
{
lean_ctor_set_tag(v___x_2066_, 0);
v___x_2069_ = v___x_2066_;
goto v_reusejp_2068_;
}
else
{
lean_object* v_reuseFailAlloc_2070_; 
v_reuseFailAlloc_2070_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2070_, 0, v_val_2064_);
v___x_2069_ = v_reuseFailAlloc_2070_;
goto v_reusejp_2068_;
}
v_reusejp_2068_:
{
return v___x_2069_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall(lean_object* v_w_2072_, lean_object* v_guard_x3f_2073_, lean_object* v_fvars_2074_, lean_object* v_e_2075_, lean_object* v_a_2076_, lean_object* v_a_2077_, lean_object* v_a_2078_, lean_object* v_a_2079_, lean_object* v_a_2080_, lean_object* v_a_2081_, lean_object* v_a_2082_, lean_object* v_a_2083_){
_start:
{
if (lean_obj_tag(v_e_2075_) == 7)
{
lean_object* v_binderName_2085_; lean_object* v_binderType_2086_; lean_object* v_body_2087_; uint8_t v_binderInfo_2088_; lean_object* v_localInstances_2089_; lean_object* v_eInst_2090_; lean_object* v___f_2091_; lean_object* v_dGuard_x3f_2092_; lean_object* v___x_2093_; lean_object* v___f_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; 
v_binderName_2085_ = lean_ctor_get(v_e_2075_, 0);
lean_inc(v_binderName_2085_);
v_binderType_2086_ = lean_ctor_get(v_e_2075_, 1);
lean_inc_ref(v_binderType_2086_);
v_body_2087_ = lean_ctor_get(v_e_2075_, 2);
lean_inc_ref(v_body_2087_);
v_binderInfo_2088_ = lean_ctor_get_uint8(v_e_2075_, sizeof(void*)*3 + 8);
v_localInstances_2089_ = lean_ctor_get(v_a_2080_, 3);
v_eInst_2090_ = lean_expr_instantiate_rev(v_e_2075_, v_fvars_2074_);
lean_dec_ref_known(v_e_2075_, 3);
lean_inc_ref_n(v_fvars_2074_, 2);
v___f_2091_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___boxed), 8, 2);
lean_closure_set(v___f_2091_, 0, v_fvars_2074_);
lean_closure_set(v___f_2091_, 1, v_eInst_2090_);
lean_inc(v_guard_x3f_2073_);
v_dGuard_x3f_2092_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_2073_, v___f_2091_);
v___x_2093_ = lean_array_get_size(v_localInstances_2089_);
lean_inc_ref(v_w_2072_);
v___f_2094_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__1___boxed), 15, 5);
lean_closure_set(v___f_2094_, 0, v_fvars_2074_);
lean_closure_set(v___f_2094_, 1, v_w_2072_);
lean_closure_set(v___f_2094_, 2, v_guard_x3f_2073_);
lean_closure_set(v___f_2094_, 3, v_body_2087_);
lean_closure_set(v___f_2094_, 4, v___x_2093_);
v___x_2095_ = lean_expr_instantiate_rev(v_binderType_2086_, v_fvars_2074_);
lean_dec_ref(v_fvars_2074_);
lean_dec_ref(v_binderType_2086_);
v___x_2096_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_2072_, v_dGuard_x3f_2092_, v___x_2095_, v_a_2076_, v_a_2077_, v_a_2078_, v_a_2079_, v_a_2080_, v_a_2081_, v_a_2082_, v_a_2083_);
if (lean_obj_tag(v___x_2096_) == 0)
{
lean_object* v_a_2097_; uint8_t v___x_2098_; lean_object* v___x_2099_; 
v_a_2097_ = lean_ctor_get(v___x_2096_, 0);
lean_inc(v_a_2097_);
lean_dec_ref_known(v___x_2096_, 1);
v___x_2098_ = 0;
v___x_2099_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__18___redArg(v_binderName_2085_, v_binderInfo_2088_, v_a_2097_, v___f_2094_, v___x_2098_, v_a_2076_, v_a_2077_, v_a_2078_, v_a_2079_, v_a_2080_, v_a_2081_, v_a_2082_, v_a_2083_);
return v___x_2099_;
}
else
{
lean_dec_ref(v___f_2094_);
lean_dec(v_binderName_2085_);
return v___x_2096_;
}
}
else
{
lean_object* v_rebuild_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; 
lean_inc_ref(v_fvars_2074_);
lean_inc_ref_n(v_w_2072_, 2);
v_rebuild_2100_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__2___boxed), 8, 2);
lean_closure_set(v_rebuild_2100_, 0, v_w_2072_);
lean_closure_set(v_rebuild_2100_, 1, v_fvars_2074_);
lean_inc(v_guard_x3f_2073_);
v___x_2101_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_2073_, v_rebuild_2100_);
v___x_2102_ = lean_expr_instantiate_rev(v_e_2075_, v_fvars_2074_);
lean_dec_ref(v_e_2075_);
v___x_2103_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_2072_, v___x_2101_, v___x_2102_, v_a_2076_, v_a_2077_, v_a_2078_, v_a_2079_, v_a_2080_, v_a_2081_, v_a_2082_, v_a_2083_);
if (lean_obj_tag(v___x_2103_) == 0)
{
lean_object* v_a_2104_; lean_object* v___x_2105_; 
v_a_2104_ = lean_ctor_get(v___x_2103_, 0);
lean_inc(v_a_2104_);
lean_dec_ref_known(v___x_2103_, 1);
v___x_2105_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__2(v_w_2072_, v_fvars_2074_, v_a_2104_, v_a_2080_, v_a_2081_, v_a_2082_, v_a_2083_);
lean_dec_ref(v_fvars_2074_);
if (lean_obj_tag(v___x_2105_) == 0)
{
lean_object* v_a_2106_; lean_object* v___x_2107_; 
v_a_2106_ = lean_ctor_get(v___x_2105_, 0);
lean_inc(v_a_2106_);
lean_dec_ref_known(v___x_2105_, 1);
v___x_2107_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_2072_, v_guard_x3f_2073_, v_a_2106_, v_a_2076_, v_a_2077_, v_a_2078_, v_a_2079_, v_a_2080_, v_a_2081_, v_a_2082_, v_a_2083_);
return v___x_2107_;
}
else
{
lean_dec(v_guard_x3f_2073_);
lean_dec_ref(v_w_2072_);
return v___x_2105_;
}
}
else
{
lean_dec_ref(v_fvars_2074_);
lean_dec(v_guard_x3f_2073_);
lean_dec_ref(v_w_2072_);
return v___x_2103_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___boxed(lean_object* v_w_2108_, lean_object* v_guard_x3f_2109_, lean_object* v_fvars_2110_, lean_object* v_e_2111_, lean_object* v_a_2112_, lean_object* v_a_2113_, lean_object* v_a_2114_, lean_object* v_a_2115_, lean_object* v_a_2116_, lean_object* v_a_2117_, lean_object* v_a_2118_, lean_object* v_a_2119_, lean_object* v_a_2120_){
_start:
{
lean_object* v_res_2121_; 
v_res_2121_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall(v_w_2108_, v_guard_x3f_2109_, v_fvars_2110_, v_e_2111_, v_a_2112_, v_a_2113_, v_a_2114_, v_a_2115_, v_a_2116_, v_a_2117_, v_a_2118_, v_a_2119_);
lean_dec(v_a_2119_);
lean_dec_ref(v_a_2118_);
lean_dec(v_a_2117_);
lean_dec_ref(v_a_2116_);
lean_dec(v_a_2115_);
lean_dec_ref(v_a_2114_);
lean_dec(v_a_2113_);
lean_dec(v_a_2112_);
return v_res_2121_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__1(lean_object* v_fvars_2122_, lean_object* v_w_2123_, lean_object* v_guard_x3f_2124_, lean_object* v_body_2125_, lean_object* v___x_2126_, lean_object* v_x_2127_, lean_object* v___y_2128_, lean_object* v___y_2129_, lean_object* v___y_2130_, lean_object* v___y_2131_, lean_object* v___y_2132_, lean_object* v___y_2133_, lean_object* v___y_2134_, lean_object* v___y_2135_){
_start:
{
lean_object* v___x_2137_; lean_object* v___x_2138_; lean_object* v___x_2139_; 
v___x_2137_ = lean_array_push(v_fvars_2122_, v_x_2127_);
v___x_2138_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___boxed), 13, 4);
lean_closure_set(v___x_2138_, 0, v_w_2123_);
lean_closure_set(v___x_2138_, 1, v_guard_x3f_2124_);
lean_closure_set(v___x_2138_, 2, v___x_2137_);
lean_closure_set(v___x_2138_, 3, v_body_2125_);
v___x_2139_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg(v___x_2126_, v___x_2138_, v___y_2128_, v___y_2129_, v___y_2130_, v___y_2131_, v___y_2132_, v___y_2133_, v___y_2134_, v___y_2135_);
return v___x_2139_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp___boxed(lean_object* v_w_2140_, lean_object* v_guard_x3f_2141_, lean_object* v_e_2142_, lean_object* v_a_2143_, lean_object* v_a_2144_, lean_object* v_a_2145_, lean_object* v_a_2146_, lean_object* v_a_2147_, lean_object* v_a_2148_, lean_object* v_a_2149_, lean_object* v_a_2150_, lean_object* v_a_2151_){
_start:
{
lean_object* v_res_2152_; 
v_res_2152_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp(v_w_2140_, v_guard_x3f_2141_, v_e_2142_, v_a_2143_, v_a_2144_, v_a_2145_, v_a_2146_, v_a_2147_, v_a_2148_, v_a_2149_, v_a_2150_);
lean_dec(v_a_2150_);
lean_dec_ref(v_a_2149_);
lean_dec(v_a_2148_);
lean_dec_ref(v_a_2147_);
lean_dec(v_a_2146_);
lean_dec_ref(v_a_2145_);
lean_dec(v_a_2144_);
lean_dec(v_a_2143_);
return v_res_2152_;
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
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___redArg___boxed(lean_object* v_guard_x3f_2237_, lean_object* v_a_2238_, lean_object* v_w_2239_, lean_object* v___x_2240_, lean_object* v_upperBound_2241_, lean_object* v_a_2242_, lean_object* v_b_2243_, lean_object* v___y_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_){
_start:
{
lean_object* v_res_2253_; 
v_res_2253_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___redArg(v_guard_x3f_2237_, v_a_2238_, v_w_2239_, v___x_2240_, v_upperBound_2241_, v_a_2242_, v_b_2243_, v___y_2244_, v___y_2245_, v___y_2246_, v___y_2247_, v___y_2248_, v___y_2249_, v___y_2250_, v___y_2251_);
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
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__14___redArg___boxed(lean_object* v_guard_x3f_2254_, lean_object* v_w_2255_, lean_object* v_a_2256_, lean_object* v___y_2257_, lean_object* v___y_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_, lean_object* v___y_2261_, lean_object* v___y_2262_, lean_object* v___y_2263_, lean_object* v___y_2264_, lean_object* v___y_2265_){
_start:
{
lean_object* v_res_2266_; 
v_res_2266_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__14___redArg(v_guard_x3f_2254_, v_w_2255_, v_a_2256_, v___y_2257_, v___y_2258_, v___y_2259_, v___y_2260_, v___y_2261_, v___y_2262_, v___y_2263_, v___y_2264_);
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
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__11___boxed(lean_object* v_guard_x3f_2267_, lean_object* v_w_2268_, lean_object* v_x_2269_, lean_object* v_x_2270_, lean_object* v_x_2271_, lean_object* v___y_2272_, lean_object* v___y_2273_, lean_object* v___y_2274_, lean_object* v___y_2275_, lean_object* v___y_2276_, lean_object* v___y_2277_, lean_object* v___y_2278_, lean_object* v___y_2279_, lean_object* v___y_2280_){
_start:
{
lean_object* v_res_2281_; 
v_res_2281_ = l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__11(v_guard_x3f_2267_, v_w_2268_, v_x_2269_, v_x_2270_, v_x_2271_, v___y_2272_, v___y_2273_, v___y_2274_, v___y_2275_, v___y_2276_, v___y_2277_, v___y_2278_, v___y_2279_);
lean_dec(v___y_2279_);
lean_dec_ref(v___y_2278_);
lean_dec(v___y_2277_);
lean_dec_ref(v___y_2276_);
lean_dec(v___y_2275_);
lean_dec_ref(v___y_2274_);
lean_dec(v___y_2273_);
lean_dec(v___y_2272_);
return v_res_2281_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3(lean_object* v_00_u03b1_2282_, lean_object* v_ref_2283_, lean_object* v___y_2284_, lean_object* v___y_2285_, lean_object* v___y_2286_, lean_object* v___y_2287_, lean_object* v___y_2288_, lean_object* v___y_2289_, lean_object* v___y_2290_, lean_object* v___y_2291_){
_start:
{
lean_object* v___x_2293_; 
v___x_2293_ = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg(v_ref_2283_);
return v___x_2293_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___boxed(lean_object* v_00_u03b1_2294_, lean_object* v_ref_2295_, lean_object* v___y_2296_, lean_object* v___y_2297_, lean_object* v___y_2298_, lean_object* v___y_2299_, lean_object* v___y_2300_, lean_object* v___y_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_){
_start:
{
lean_object* v_res_2305_; 
v_res_2305_ = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3(v_00_u03b1_2294_, v_ref_2295_, v___y_2296_, v___y_2297_, v___y_2298_, v___y_2299_, v___y_2300_, v___y_2301_, v___y_2302_, v___y_2303_);
lean_dec(v___y_2303_);
lean_dec_ref(v___y_2302_);
lean_dec(v___y_2301_);
lean_dec_ref(v___y_2300_);
lean_dec(v___y_2299_);
lean_dec_ref(v___y_2298_);
lean_dec(v___y_2297_);
lean_dec(v___y_2296_);
return v_res_2305_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__16(lean_object* v_00_u03b1_2306_, lean_object* v_name_2307_, lean_object* v_type_2308_, lean_object* v_val_2309_, lean_object* v_k_2310_, uint8_t v_nondep_2311_, uint8_t v_kind_2312_, lean_object* v___y_2313_, lean_object* v___y_2314_, lean_object* v___y_2315_, lean_object* v___y_2316_, lean_object* v___y_2317_, lean_object* v___y_2318_, lean_object* v___y_2319_, lean_object* v___y_2320_){
_start:
{
lean_object* v___x_2322_; 
v___x_2322_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__16___redArg(v_name_2307_, v_type_2308_, v_val_2309_, v_k_2310_, v_nondep_2311_, v_kind_2312_, v___y_2313_, v___y_2314_, v___y_2315_, v___y_2316_, v___y_2317_, v___y_2318_, v___y_2319_, v___y_2320_);
return v___x_2322_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__16___boxed(lean_object* v_00_u03b1_2323_, lean_object* v_name_2324_, lean_object* v_type_2325_, lean_object* v_val_2326_, lean_object* v_k_2327_, lean_object* v_nondep_2328_, lean_object* v_kind_2329_, lean_object* v___y_2330_, lean_object* v___y_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_, lean_object* v___y_2334_, lean_object* v___y_2335_, lean_object* v___y_2336_, lean_object* v___y_2337_, lean_object* v___y_2338_){
_start:
{
uint8_t v_nondep_boxed_2339_; uint8_t v_kind_boxed_2340_; lean_object* v_res_2341_; 
v_nondep_boxed_2339_ = lean_unbox(v_nondep_2328_);
v_kind_boxed_2340_ = lean_unbox(v_kind_2329_);
v_res_2341_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__16(v_00_u03b1_2323_, v_name_2324_, v_type_2325_, v_val_2326_, v_k_2327_, v_nondep_boxed_2339_, v_kind_boxed_2340_, v___y_2330_, v___y_2331_, v___y_2332_, v___y_2333_, v___y_2334_, v___y_2335_, v___y_2336_, v___y_2337_);
lean_dec(v___y_2337_);
lean_dec_ref(v___y_2336_);
lean_dec(v___y_2335_);
lean_dec_ref(v___y_2334_);
lean_dec(v___y_2333_);
lean_dec_ref(v___y_2332_);
lean_dec(v___y_2331_);
lean_dec(v___y_2330_);
return v_res_2341_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__18(lean_object* v_00_u03b1_2342_, lean_object* v_name_2343_, uint8_t v_bi_2344_, lean_object* v_type_2345_, lean_object* v_k_2346_, uint8_t v_kind_2347_, lean_object* v___y_2348_, lean_object* v___y_2349_, lean_object* v___y_2350_, lean_object* v___y_2351_, lean_object* v___y_2352_, lean_object* v___y_2353_, lean_object* v___y_2354_, lean_object* v___y_2355_){
_start:
{
lean_object* v___x_2357_; 
v___x_2357_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__18___redArg(v_name_2343_, v_bi_2344_, v_type_2345_, v_k_2346_, v_kind_2347_, v___y_2348_, v___y_2349_, v___y_2350_, v___y_2351_, v___y_2352_, v___y_2353_, v___y_2354_, v___y_2355_);
return v___x_2357_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__18___boxed(lean_object* v_00_u03b1_2358_, lean_object* v_name_2359_, lean_object* v_bi_2360_, lean_object* v_type_2361_, lean_object* v_k_2362_, lean_object* v_kind_2363_, lean_object* v___y_2364_, lean_object* v___y_2365_, lean_object* v___y_2366_, lean_object* v___y_2367_, lean_object* v___y_2368_, lean_object* v___y_2369_, lean_object* v___y_2370_, lean_object* v___y_2371_, lean_object* v___y_2372_){
_start:
{
uint8_t v_bi_boxed_2373_; uint8_t v_kind_boxed_2374_; lean_object* v_res_2375_; 
v_bi_boxed_2373_ = lean_unbox(v_bi_2360_);
v_kind_boxed_2374_ = lean_unbox(v_kind_2363_);
v_res_2375_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__18(v_00_u03b1_2358_, v_name_2359_, v_bi_boxed_2373_, v_type_2361_, v_k_2362_, v_kind_boxed_2374_, v___y_2364_, v___y_2365_, v___y_2366_, v___y_2367_, v___y_2368_, v___y_2369_, v___y_2370_, v___y_2371_);
lean_dec(v___y_2371_);
lean_dec_ref(v___y_2370_);
lean_dec(v___y_2369_);
lean_dec_ref(v___y_2368_);
lean_dec(v___y_2367_);
lean_dec_ref(v___y_2366_);
lean_dec(v___y_2365_);
lean_dec(v___y_2364_);
return v_res_2375_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0(lean_object* v_00_u03b2_2376_, lean_object* v_m_2377_, lean_object* v_a_2378_){
_start:
{
lean_object* v___x_2379_; 
v___x_2379_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0___redArg(v_m_2377_, v_a_2378_);
return v___x_2379_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0___boxed(lean_object* v_00_u03b2_2380_, lean_object* v_m_2381_, lean_object* v_a_2382_){
_start:
{
lean_object* v_res_2383_; 
v_res_2383_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0(v_00_u03b2_2380_, v_m_2381_, v_a_2382_);
lean_dec_ref(v_a_2382_);
lean_dec_ref(v_m_2381_);
return v_res_2383_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1(lean_object* v_00_u03b2_2384_, lean_object* v_m_2385_, lean_object* v_a_2386_, lean_object* v_b_2387_){
_start:
{
lean_object* v___x_2388_; 
v___x_2388_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1___redArg(v_m_2385_, v_a_2386_, v_b_2387_);
return v___x_2388_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9(lean_object* v_xs_2389_, lean_object* v_ys_2390_, lean_object* v_hsz_2391_, lean_object* v_x_2392_, lean_object* v_x_2393_){
_start:
{
uint8_t v___x_2394_; 
v___x_2394_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___redArg(v_xs_2389_, v_ys_2390_, v_x_2392_);
return v___x_2394_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___boxed(lean_object* v_xs_2395_, lean_object* v_ys_2396_, lean_object* v_hsz_2397_, lean_object* v_x_2398_, lean_object* v_x_2399_){
_start:
{
uint8_t v_res_2400_; lean_object* v_r_2401_; 
v_res_2400_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9(v_xs_2395_, v_ys_2396_, v_hsz_2397_, v_x_2398_, v_x_2399_);
lean_dec_ref(v_ys_2396_);
lean_dec_ref(v_xs_2395_);
v_r_2401_ = lean_box(v_res_2400_);
return v_r_2401_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10(lean_object* v_guard_x3f_2402_, lean_object* v_a_2403_, lean_object* v_args_2404_, lean_object* v_w_2405_, lean_object* v_upperBound_2406_, lean_object* v_infosNew_2407_, lean_object* v_inst_2408_, lean_object* v_R_2409_, lean_object* v_a_2410_, lean_object* v_b_2411_, lean_object* v_c_2412_, lean_object* v___y_2413_, lean_object* v___y_2414_, lean_object* v___y_2415_, lean_object* v___y_2416_, lean_object* v___y_2417_, lean_object* v___y_2418_, lean_object* v___y_2419_, lean_object* v___y_2420_){
_start:
{
lean_object* v___x_2422_; 
v___x_2422_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___redArg(v_guard_x3f_2402_, v_a_2403_, v_args_2404_, v_w_2405_, v_upperBound_2406_, v_infosNew_2407_, v_a_2410_, v_b_2411_, v___y_2413_, v___y_2414_, v___y_2415_, v___y_2416_, v___y_2417_, v___y_2418_, v___y_2419_, v___y_2420_);
return v___x_2422_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___boxed(lean_object** _args){
lean_object* v_guard_x3f_2423_ = _args[0];
lean_object* v_a_2424_ = _args[1];
lean_object* v_args_2425_ = _args[2];
lean_object* v_w_2426_ = _args[3];
lean_object* v_upperBound_2427_ = _args[4];
lean_object* v_infosNew_2428_ = _args[5];
lean_object* v_inst_2429_ = _args[6];
lean_object* v_R_2430_ = _args[7];
lean_object* v_a_2431_ = _args[8];
lean_object* v_b_2432_ = _args[9];
lean_object* v_c_2433_ = _args[10];
lean_object* v___y_2434_ = _args[11];
lean_object* v___y_2435_ = _args[12];
lean_object* v___y_2436_ = _args[13];
lean_object* v___y_2437_ = _args[14];
lean_object* v___y_2438_ = _args[15];
lean_object* v___y_2439_ = _args[16];
lean_object* v___y_2440_ = _args[17];
lean_object* v___y_2441_ = _args[18];
lean_object* v___y_2442_ = _args[19];
_start:
{
lean_object* v_res_2443_; 
v_res_2443_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10(v_guard_x3f_2423_, v_a_2424_, v_args_2425_, v_w_2426_, v_upperBound_2427_, v_infosNew_2428_, v_inst_2429_, v_R_2430_, v_a_2431_, v_b_2432_, v_c_2433_, v___y_2434_, v___y_2435_, v___y_2436_, v___y_2437_, v___y_2438_, v___y_2439_, v___y_2440_, v___y_2441_);
lean_dec(v___y_2441_);
lean_dec_ref(v___y_2440_);
lean_dec(v___y_2439_);
lean_dec_ref(v___y_2438_);
lean_dec(v___y_2437_);
lean_dec_ref(v___y_2436_);
lean_dec(v___y_2435_);
lean_dec(v___y_2434_);
lean_dec_ref(v_infosNew_2428_);
lean_dec(v_upperBound_2427_);
lean_dec_ref(v_args_2425_);
return v_res_2443_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13(lean_object* v_guard_x3f_2444_, lean_object* v_a_2445_, lean_object* v_w_2446_, lean_object* v___x_2447_, lean_object* v_upperBound_2448_, lean_object* v_inst_2449_, lean_object* v_R_2450_, lean_object* v_a_2451_, lean_object* v_b_2452_, lean_object* v_c_2453_, lean_object* v___y_2454_, lean_object* v___y_2455_, lean_object* v___y_2456_, lean_object* v___y_2457_, lean_object* v___y_2458_, lean_object* v___y_2459_, lean_object* v___y_2460_, lean_object* v___y_2461_){
_start:
{
lean_object* v___x_2463_; 
v___x_2463_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___redArg(v_guard_x3f_2444_, v_a_2445_, v_w_2446_, v___x_2447_, v_upperBound_2448_, v_a_2451_, v_b_2452_, v___y_2454_, v___y_2455_, v___y_2456_, v___y_2457_, v___y_2458_, v___y_2459_, v___y_2460_, v___y_2461_);
return v___x_2463_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___boxed(lean_object** _args){
lean_object* v_guard_x3f_2464_ = _args[0];
lean_object* v_a_2465_ = _args[1];
lean_object* v_w_2466_ = _args[2];
lean_object* v___x_2467_ = _args[3];
lean_object* v_upperBound_2468_ = _args[4];
lean_object* v_inst_2469_ = _args[5];
lean_object* v_R_2470_ = _args[6];
lean_object* v_a_2471_ = _args[7];
lean_object* v_b_2472_ = _args[8];
lean_object* v_c_2473_ = _args[9];
lean_object* v___y_2474_ = _args[10];
lean_object* v___y_2475_ = _args[11];
lean_object* v___y_2476_ = _args[12];
lean_object* v___y_2477_ = _args[13];
lean_object* v___y_2478_ = _args[14];
lean_object* v___y_2479_ = _args[15];
lean_object* v___y_2480_ = _args[16];
lean_object* v___y_2481_ = _args[17];
lean_object* v___y_2482_ = _args[18];
_start:
{
lean_object* v_res_2483_; 
v_res_2483_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13(v_guard_x3f_2464_, v_a_2465_, v_w_2466_, v___x_2467_, v_upperBound_2468_, v_inst_2469_, v_R_2470_, v_a_2471_, v_b_2472_, v_c_2473_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_, v___y_2478_, v___y_2479_, v___y_2480_, v___y_2481_);
lean_dec(v___y_2481_);
lean_dec_ref(v___y_2480_);
lean_dec(v___y_2479_);
lean_dec_ref(v___y_2478_);
lean_dec(v___y_2477_);
lean_dec_ref(v___y_2476_);
lean_dec(v___y_2475_);
lean_dec(v___y_2474_);
lean_dec(v_upperBound_2468_);
lean_dec_ref(v___x_2467_);
return v_res_2483_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__14(lean_object* v_guard_x3f_2484_, lean_object* v_w_2485_, lean_object* v_inst_2486_, lean_object* v_a_2487_, lean_object* v___y_2488_, lean_object* v___y_2489_, lean_object* v___y_2490_, lean_object* v___y_2491_, lean_object* v___y_2492_, lean_object* v___y_2493_, lean_object* v___y_2494_, lean_object* v___y_2495_){
_start:
{
lean_object* v___x_2497_; 
v___x_2497_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__14___redArg(v_guard_x3f_2484_, v_w_2485_, v_a_2487_, v___y_2488_, v___y_2489_, v___y_2490_, v___y_2491_, v___y_2492_, v___y_2493_, v___y_2494_, v___y_2495_);
return v___x_2497_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__14___boxed(lean_object* v_guard_x3f_2498_, lean_object* v_w_2499_, lean_object* v_inst_2500_, lean_object* v_a_2501_, lean_object* v___y_2502_, lean_object* v___y_2503_, lean_object* v___y_2504_, lean_object* v___y_2505_, lean_object* v___y_2506_, lean_object* v___y_2507_, lean_object* v___y_2508_, lean_object* v___y_2509_, lean_object* v___y_2510_){
_start:
{
lean_object* v_res_2511_; 
v_res_2511_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__14(v_guard_x3f_2498_, v_w_2499_, v_inst_2500_, v_a_2501_, v___y_2502_, v___y_2503_, v___y_2504_, v___y_2505_, v___y_2506_, v___y_2507_, v___y_2508_, v___y_2509_);
lean_dec(v___y_2509_);
lean_dec_ref(v___y_2508_);
lean_dec(v___y_2507_);
lean_dec_ref(v___y_2506_);
lean_dec(v___y_2505_);
lean_dec_ref(v___y_2504_);
lean_dec(v___y_2503_);
lean_dec(v___y_2502_);
return v_res_2511_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1(lean_object* v_00_u03b2_2512_, lean_object* v_a_2513_, lean_object* v_x_2514_){
_start:
{
lean_object* v___x_2515_; 
v___x_2515_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1___redArg(v_a_2513_, v_x_2514_);
return v___x_2515_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1___boxed(lean_object* v_00_u03b2_2516_, lean_object* v_a_2517_, lean_object* v_x_2518_){
_start:
{
lean_object* v_res_2519_; 
v_res_2519_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1(v_00_u03b2_2516_, v_a_2517_, v_x_2518_);
lean_dec(v_x_2518_);
lean_dec_ref(v_a_2517_);
return v_res_2519_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3(lean_object* v_00_u03b2_2520_, lean_object* v_a_2521_, lean_object* v_x_2522_){
_start:
{
uint8_t v___x_2523_; 
v___x_2523_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3___redArg(v_a_2521_, v_x_2522_);
return v___x_2523_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3___boxed(lean_object* v_00_u03b2_2524_, lean_object* v_a_2525_, lean_object* v_x_2526_){
_start:
{
uint8_t v_res_2527_; lean_object* v_r_2528_; 
v_res_2527_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3(v_00_u03b2_2524_, v_a_2525_, v_x_2526_);
lean_dec(v_x_2526_);
lean_dec_ref(v_a_2525_);
v_r_2528_ = lean_box(v_res_2527_);
return v_r_2528_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4(lean_object* v_00_u03b2_2529_, lean_object* v_data_2530_){
_start:
{
lean_object* v___x_2531_; 
v___x_2531_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4___redArg(v_data_2530_);
return v___x_2531_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__5(lean_object* v_00_u03b2_2532_, lean_object* v_a_2533_, lean_object* v_b_2534_, lean_object* v_x_2535_){
_start:
{
lean_object* v___x_2536_; 
v___x_2536_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__5___redArg(v_a_2533_, v_b_2534_, v_x_2535_);
return v___x_2536_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16(lean_object* v_00_u03b2_2537_, lean_object* v_i_2538_, lean_object* v_source_2539_, lean_object* v_target_2540_){
_start:
{
lean_object* v___x_2541_; 
v___x_2541_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16___redArg(v_i_2538_, v_source_2539_, v_target_2540_);
return v___x_2541_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16_spec__23(lean_object* v_00_u03b2_2542_, lean_object* v_x_2543_, lean_object* v_x_2544_){
_start:
{
lean_object* v___x_2545_; 
v___x_2545_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16_spec__23___redArg(v_x_2543_, v_x_2544_);
return v___x_2545_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_guardedTransformWithCache(lean_object* v_input_2546_, lean_object* v_cache_2547_, lean_object* v_pre_2548_, lean_object* v_post_2549_, lean_object* v_guard_x3f_2550_, uint8_t v_usedLetOnly_2551_, uint8_t v_skipInstances_2552_, lean_object* v_a_2553_, lean_object* v_a_2554_, lean_object* v_a_2555_, lean_object* v_a_2556_, lean_object* v_a_2557_, lean_object* v_a_2558_, lean_object* v_a_2559_){
_start:
{
lean_object* v___x_2561_; lean_object* v___x_2562_; lean_object* v___x_2563_; 
v___x_2561_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_2561_, 0, v_pre_2548_);
lean_ctor_set(v___x_2561_, 1, v_post_2549_);
lean_ctor_set_uint8(v___x_2561_, sizeof(void*)*2, v_usedLetOnly_2551_);
lean_ctor_set_uint8(v___x_2561_, sizeof(void*)*2 + 1, v_skipInstances_2552_);
v___x_2562_ = lean_st_mk_ref(v_cache_2547_);
v___x_2563_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v___x_2561_, v_guard_x3f_2550_, v_input_2546_, v___x_2562_, v_a_2553_, v_a_2554_, v_a_2555_, v_a_2556_, v_a_2557_, v_a_2558_, v_a_2559_);
if (lean_obj_tag(v___x_2563_) == 0)
{
lean_object* v_a_2564_; lean_object* v___x_2566_; uint8_t v_isShared_2567_; uint8_t v_isSharedCheck_2573_; 
v_a_2564_ = lean_ctor_get(v___x_2563_, 0);
v_isSharedCheck_2573_ = !lean_is_exclusive(v___x_2563_);
if (v_isSharedCheck_2573_ == 0)
{
v___x_2566_ = v___x_2563_;
v_isShared_2567_ = v_isSharedCheck_2573_;
goto v_resetjp_2565_;
}
else
{
lean_inc(v_a_2564_);
lean_dec(v___x_2563_);
v___x_2566_ = lean_box(0);
v_isShared_2567_ = v_isSharedCheck_2573_;
goto v_resetjp_2565_;
}
v_resetjp_2565_:
{
lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2571_; 
v___x_2568_ = lean_st_ref_get(v___x_2562_);
lean_dec(v___x_2562_);
v___x_2569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2569_, 0, v_a_2564_);
lean_ctor_set(v___x_2569_, 1, v___x_2568_);
if (v_isShared_2567_ == 0)
{
lean_ctor_set(v___x_2566_, 0, v___x_2569_);
v___x_2571_ = v___x_2566_;
goto v_reusejp_2570_;
}
else
{
lean_object* v_reuseFailAlloc_2572_; 
v_reuseFailAlloc_2572_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2572_, 0, v___x_2569_);
v___x_2571_ = v_reuseFailAlloc_2572_;
goto v_reusejp_2570_;
}
v_reusejp_2570_:
{
return v___x_2571_;
}
}
}
else
{
lean_object* v_a_2574_; lean_object* v___x_2576_; uint8_t v_isShared_2577_; uint8_t v_isSharedCheck_2581_; 
lean_dec(v___x_2562_);
v_a_2574_ = lean_ctor_get(v___x_2563_, 0);
v_isSharedCheck_2581_ = !lean_is_exclusive(v___x_2563_);
if (v_isSharedCheck_2581_ == 0)
{
v___x_2576_ = v___x_2563_;
v_isShared_2577_ = v_isSharedCheck_2581_;
goto v_resetjp_2575_;
}
else
{
lean_inc(v_a_2574_);
lean_dec(v___x_2563_);
v___x_2576_ = lean_box(0);
v_isShared_2577_ = v_isSharedCheck_2581_;
goto v_resetjp_2575_;
}
v_resetjp_2575_:
{
lean_object* v___x_2579_; 
if (v_isShared_2577_ == 0)
{
v___x_2579_ = v___x_2576_;
goto v_reusejp_2578_;
}
else
{
lean_object* v_reuseFailAlloc_2580_; 
v_reuseFailAlloc_2580_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2580_, 0, v_a_2574_);
v___x_2579_ = v_reuseFailAlloc_2580_;
goto v_reusejp_2578_;
}
v_reusejp_2578_:
{
return v___x_2579_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_guardedTransformWithCache___boxed(lean_object* v_input_2582_, lean_object* v_cache_2583_, lean_object* v_pre_2584_, lean_object* v_post_2585_, lean_object* v_guard_x3f_2586_, lean_object* v_usedLetOnly_2587_, lean_object* v_skipInstances_2588_, lean_object* v_a_2589_, lean_object* v_a_2590_, lean_object* v_a_2591_, lean_object* v_a_2592_, lean_object* v_a_2593_, lean_object* v_a_2594_, lean_object* v_a_2595_, lean_object* v_a_2596_){
_start:
{
uint8_t v_usedLetOnly_boxed_2597_; uint8_t v_skipInstances_boxed_2598_; lean_object* v_res_2599_; 
v_usedLetOnly_boxed_2597_ = lean_unbox(v_usedLetOnly_2587_);
v_skipInstances_boxed_2598_ = lean_unbox(v_skipInstances_2588_);
v_res_2599_ = l_Lean_Meta_Simp_Guarded_guardedTransformWithCache(v_input_2582_, v_cache_2583_, v_pre_2584_, v_post_2585_, v_guard_x3f_2586_, v_usedLetOnly_boxed_2597_, v_skipInstances_boxed_2598_, v_a_2589_, v_a_2590_, v_a_2591_, v_a_2592_, v_a_2593_, v_a_2594_, v_a_2595_);
lean_dec(v_a_2595_);
lean_dec_ref(v_a_2594_);
lean_dec(v_a_2593_);
lean_dec_ref(v_a_2592_);
lean_dec(v_a_2591_);
lean_dec_ref(v_a_2590_);
lean_dec(v_a_2589_);
return v_res_2599_;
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
