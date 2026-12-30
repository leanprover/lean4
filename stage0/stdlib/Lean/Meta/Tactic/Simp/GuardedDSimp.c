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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_mkLetFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_letBody_x21(lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_Guarded_appGuard___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getFunInfoNArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_Guarded_checkInstanceArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_Meta_Simp_Guarded_admitsStep(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0___closed__0_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0___closed__0_value)}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Simp_Guarded_guardedStep___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Simp_Guarded_guardedStep___closed__0 = (const lean_object*)&l_Lean_Meta_Simp_Guarded_guardedStep___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Simp_Guarded_guardedStep___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Simp_Guarded_guardedStep___closed__1 = (const lean_object*)&l_Lean_Meta_Simp_Guarded_guardedStep___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_Guarded_guardedStep(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_guardedStep___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.Expr.updateLambdaE!"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "lambda expected"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.Expr.updateForallE!"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "forall expected"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "dsimp"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps___closed__0_value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16_spec__22(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_Guarded_guardedTransformWithCache(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg(lean_object* v_x_10_){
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
lean_object* v___x_17_; lean_object* v___x_18_; uint8_t v_tag_19_; 
v___x_17_ = lean_obj_once(&l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__1, &l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__1_once, _init_l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__1);
v___x_18_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_18_, 0, v___x_17_);
lean_ctor_set(v___x_18_, 1, v_r_16_);
v_tag_19_ = 0;
struct lean_results_1 _res = {v___x_18_, v_tag_19_};
return _res;
}
else
{
lean_object* v___x_20_; lean_object* v___x_21_; uint8_t v_tag_22_; 
v___x_20_ = lean_obj_once(&l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__3, &l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__3_once, _init_l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__3);
v___x_21_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_21_, 0, v___x_20_);
lean_ctor_set(v___x_21_, 1, v_r_16_);
v_tag_22_ = 0;
struct lean_results_1 _res = {v___x_21_, v_tag_22_};
return _res;
}
}
else
{
if (v_inv_14_ == 0)
{
uint8_t v_tag_23_; 
v_tag_23_ = 0;
struct lean_results_1 _res = {v_r_16_, v_tag_23_};
return _res;
}
else
{
lean_object* v___x_24_; lean_object* v___x_25_; uint8_t v_tag_26_; 
v___x_24_ = lean_obj_once(&l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__5, &l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__5_once, _init_l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___closed__5);
v___x_25_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_25_, 0, v___x_24_);
lean_ctor_set(v___x_25_, 1, v_r_16_);
v_tag_26_ = 0;
struct lean_results_1 _res = {v___x_25_, v_tag_26_};
return _res;
}
}
}
case 1:
{
lean_object* v_fvarId_27_; lean_object* v___x_28_; lean_object* v___x_29_; uint8_t v_tag_30_; 
v_fvarId_27_ = lean_ctor_get(v_x_10_, 0);
lean_inc(v_fvarId_27_);
lean_dec_ref_known(v_x_10_, 1);
v___x_28_ = l_Lean_mkFVar(v_fvarId_27_);
v___x_29_ = l_Lean_MessageData_ofExpr(v___x_28_);
v_tag_30_ = 0;
struct lean_results_1 _res = {v___x_29_, v_tag_30_};
return _res;
}
case 2:
{
lean_object* v_ref_31_; lean_object* v___x_32_; uint8_t v_tag_33_; 
v_ref_31_ = lean_ctor_get(v_x_10_, 1);
lean_inc(v_ref_31_);
lean_dec_ref_known(v_x_10_, 2);
v___x_32_ = l_Lean_MessageData_ofSyntax(v_ref_31_);
v_tag_33_ = 0;
struct lean_results_1 _res = {v___x_32_, v_tag_33_};
return _res;
}
case 3:
{
lean_object* v_name_34_; lean_object* v___x_35_; uint8_t v_tag_36_; 
v_name_34_ = lean_ctor_get(v_x_10_, 0);
lean_inc(v_name_34_);
lean_dec_ref_known(v_x_10_, 1);
v___x_35_ = l_Lean_MessageData_ofName(v_name_34_);
v_tag_36_ = 0;
struct lean_results_1 _res = {v___x_35_, v_tag_36_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg___boxed(lean_object* v_x_37_, lean_object* v___y_38_){
_start:
{
lean_object* v_res_39_; 
{
struct lean_results_1 _res = l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg(v_x_37_);
v_res_39_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_39_, 0, _res.v0);
}
return v_res_39_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0(lean_object* v_x_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_){
_start:
{
return l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg(v_x_40_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___boxed(lean_object* v_x_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_){
_start:
{
lean_object* v_res_60_; 
{
struct lean_results_1 _res = l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0(v_x_51_, v___y_52_, v___y_53_, v___y_54_, v___y_55_, v___y_56_, v___y_57_, v___y_58_);
v_res_60_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_60_, 0, _res.v0);
}
lean_dec(v___y_58_);
lean_dec_ref(v___y_57_);
lean_dec(v___y_56_);
lean_dec_ref(v___y_55_);
lean_dec(v___y_54_);
lean_dec_ref(v___y_53_);
lean_dec(v___y_52_);
return v_res_60_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0(lean_object* v_val_65_, lean_object* v_e_66_, lean_object* v___y_67_, lean_object* v_lastRewrite_x3f_68_, lean_object* v___x_69_, lean_object* v_snd_70_, lean_object* v_a_71_, lean_object* v_how_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_){
_start:
{
lean_object* v___y_81_; uint8_t v___y_82_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Guarded_admitsStep(v_val_65_, v_e_66_, v___y_67_, v_how_72_, v___y_73_, v___y_74_, v___y_75_, v___y_76_, v___y_77_, v___y_78_, v___y_79_);
v___y_81_ = _res.v0;
v___y_82_ = _res.v1;
}
if (v___y_82_ == 0)
{
uint8_t v___x_88_; 
v___x_88_ = lean_unbox(v___y_81_);
lean_dec(v___y_81_);
if (v___x_88_ == 0)
{
lean_dec_ref(v_a_71_);
if (lean_obj_tag(v_lastRewrite_x3f_68_) == 1)
{
lean_object* v_val_89_; lean_object* v___x_91_; uint8_t v_isShared_92_; uint8_t v_isSharedCheck_123_; 
v_val_89_ = lean_ctor_get(v_lastRewrite_x3f_68_, 0);
v_isSharedCheck_123_ = !lean_is_exclusive(v_lastRewrite_x3f_68_);
if (v_isSharedCheck_123_ == 0)
{
v___x_91_ = v_lastRewrite_x3f_68_;
v_isShared_92_ = v_isSharedCheck_123_;
goto v_resetjp_90_;
}
else
{
lean_inc(v_val_89_);
lean_dec(v_lastRewrite_x3f_68_);
v___x_91_ = lean_box(0);
v_isShared_92_ = v_isSharedCheck_123_;
goto v_resetjp_90_;
}
v_resetjp_90_:
{
lean_object* v_snd_93_; lean_object* v_fst_94_; lean_object* v___x_96_; uint8_t v_isShared_97_; uint8_t v_isSharedCheck_122_; 
v_snd_93_ = lean_ctor_get(v_val_89_, 1);
v_fst_94_ = lean_ctor_get(v_val_89_, 0);
v_isSharedCheck_122_ = !lean_is_exclusive(v_val_89_);
if (v_isSharedCheck_122_ == 0)
{
v___x_96_ = v_val_89_;
v_isShared_97_ = v_isSharedCheck_122_;
goto v_resetjp_95_;
}
else
{
lean_inc(v_snd_93_);
lean_inc(v_fst_94_);
lean_dec(v_val_89_);
v___x_96_ = lean_box(0);
v_isShared_97_ = v_isSharedCheck_122_;
goto v_resetjp_95_;
}
v_resetjp_95_:
{
lean_object* v_fst_98_; lean_object* v___x_100_; uint8_t v_isShared_101_; uint8_t v_isSharedCheck_120_; 
v_fst_98_ = lean_ctor_get(v_snd_93_, 0);
v_isSharedCheck_120_ = !lean_is_exclusive(v_snd_93_);
if (v_isSharedCheck_120_ == 0)
{
lean_object* v_unused_121_; 
v_unused_121_ = lean_ctor_get(v_snd_93_, 1);
lean_dec(v_unused_121_);
v___x_100_ = v_snd_93_;
v_isShared_101_ = v_isSharedCheck_120_;
goto v_resetjp_99_;
}
else
{
lean_inc(v_fst_98_);
lean_dec(v_snd_93_);
v___x_100_ = lean_box(0);
v_isShared_101_ = v_isSharedCheck_120_;
goto v_resetjp_99_;
}
v_resetjp_99_:
{
if (!lean_is_scalar(v_snd_70_))
{
lean_object* v_val_114_; lean_object* v_fst_115_; lean_object* v_snd_116_; uint8_t v___x_117_; 
v_val_114_ = lean_ctor_get(v_snd_70_, 0);
v_fst_115_ = lean_ctor_get(v_val_114_, 0);
v_snd_116_ = lean_ctor_get(v_val_114_, 1);
v___x_117_ = lean_nat_dec_lt(v_fst_94_, v_fst_115_);
if (v___x_117_ == 0)
{
uint8_t v___x_118_; 
v___x_118_ = lean_nat_dec_eq(v_fst_94_, v_fst_115_);
if (v___x_118_ == 0)
{
lean_dec_ref_known(v_snd_70_, 1);
goto v___jp_102_;
}
else
{
uint8_t v___x_119_; 
v___x_119_ = lean_nat_dec_le(v_fst_98_, v_snd_116_);
if (v___x_119_ == 0)
{
lean_dec_ref_known(v_snd_70_, 1);
goto v___jp_102_;
}
else
{
lean_del_object(v___x_100_);
lean_dec(v_fst_98_);
lean_del_object(v___x_96_);
lean_dec(v_fst_94_);
lean_del_object(v___x_91_);
lean_dec(v___x_69_);
goto v___jp_83_;
}
}
}
else
{
lean_del_object(v___x_100_);
lean_dec(v_fst_98_);
lean_del_object(v___x_96_);
lean_dec(v_fst_94_);
lean_del_object(v___x_91_);
lean_dec(v___x_69_);
goto v___jp_83_;
}
}
else
{
goto v___jp_102_;
}
v___jp_102_:
{
lean_object* v___x_104_; 
if (v_isShared_101_ == 0)
{
lean_ctor_set(v___x_100_, 1, v_fst_98_);
lean_ctor_set(v___x_100_, 0, v_fst_94_);
v___x_104_ = v___x_100_;
goto v_reusejp_103_;
}
else
{
lean_object* v_reuseFailAlloc_113_; 
v_reuseFailAlloc_113_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_113_, 0, v_fst_94_);
lean_ctor_set(v_reuseFailAlloc_113_, 1, v_fst_98_);
v___x_104_ = v_reuseFailAlloc_113_;
goto v_reusejp_103_;
}
v_reusejp_103_:
{
lean_object* v___x_106_; 
if (v_isShared_92_ == 0)
{
lean_ctor_set(v___x_91_, 0, v___x_104_);
v___x_106_ = v___x_91_;
goto v_reusejp_105_;
}
else
{
lean_object* v_reuseFailAlloc_112_; 
v_reuseFailAlloc_112_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_112_, 0, v___x_104_);
v___x_106_ = v_reuseFailAlloc_112_;
goto v_reusejp_105_;
}
v_reusejp_105_:
{
lean_object* v___x_108_; 
if (v_isShared_97_ == 0)
{
lean_ctor_set(v___x_96_, 1, v___x_106_);
lean_ctor_set(v___x_96_, 0, v___x_69_);
v___x_108_ = v___x_96_;
goto v_reusejp_107_;
}
else
{
lean_object* v_reuseFailAlloc_111_; 
v_reuseFailAlloc_111_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_111_, 0, v___x_69_);
lean_ctor_set(v_reuseFailAlloc_111_, 1, v___x_106_);
v___x_108_ = v_reuseFailAlloc_111_;
goto v_reusejp_107_;
}
v_reusejp_107_:
{
lean_object* v___x_109_; uint8_t v_tag_110_; 
v___x_109_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_109_, 0, v___x_108_);
v_tag_110_ = 0;
struct lean_results_1 _res = {v___x_109_, v_tag_110_};
return _res;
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
lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; uint8_t v_tag_127_; 
lean_dec(v___x_69_);
lean_dec(v_lastRewrite_x3f_68_);
v___x_124_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0___closed__1));
v___x_125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_125_, 0, v___x_124_);
lean_ctor_set(v___x_125_, 1, v_snd_70_);
v___x_126_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_126_, 0, v___x_125_);
v_tag_127_ = 0;
struct lean_results_1 _res = {v___x_126_, v_tag_127_};
return _res;
}
}
else
{
lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; uint8_t v_tag_131_; 
lean_dec(v___x_69_);
lean_dec(v_lastRewrite_x3f_68_);
v___x_128_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_128_, 0, v_a_71_);
v___x_129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_129_, 0, v___x_128_);
lean_ctor_set(v___x_129_, 1, v_snd_70_);
v___x_130_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_130_, 0, v___x_129_);
v_tag_131_ = 0;
struct lean_results_1 _res = {v___x_130_, v_tag_131_};
return _res;
}
v___jp_83_:
{
lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; uint8_t v_tag_87_; 
v___x_84_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0___closed__1));
v___x_85_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_85_, 0, v___x_84_);
lean_ctor_set(v___x_85_, 1, v_snd_70_);
v___x_86_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_86_, 0, v___x_85_);
v_tag_87_ = 0;
struct lean_results_1 _res = {v___x_86_, v_tag_87_};
return _res;
}
}
else
{
uint8_t v_tag_132_; 
lean_dec_ref(v_a_71_);
lean_dec(v_snd_70_);
lean_dec(v___x_69_);
lean_dec(v_lastRewrite_x3f_68_);
v_tag_132_ = 1;
struct lean_results_1 _res = {v___y_81_, v_tag_132_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0___boxed(lean_object* v_val_133_, lean_object* v_e_134_, lean_object* v___y_135_, lean_object* v_lastRewrite_x3f_136_, lean_object* v___x_137_, lean_object* v_snd_138_, lean_object* v_a_139_, lean_object* v_how_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_){
_start:
{
lean_object* v_res_149_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0(v_val_133_, v_e_134_, v___y_135_, v_lastRewrite_x3f_136_, v___x_137_, v_snd_138_, v_a_139_, v_how_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_, v___y_145_, v___y_146_, v___y_147_);
v_res_149_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_149_, 0, _res.v0);
}
lean_dec(v___y_147_);
lean_dec_ref(v___y_146_);
lean_dec(v___y_145_);
lean_dec_ref(v___y_144_);
lean_dec(v___y_143_);
lean_dec_ref(v___y_142_);
lean_dec(v___y_141_);
return v_res_149_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_151_; lean_object* v___x_152_; 
v___x_151_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__0));
v___x_152_ = l_Lean_stringToMessageData(v___x_151_);
return v___x_152_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_154_; lean_object* v___x_155_; 
v___x_154_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__2));
v___x_155_ = l_Lean_stringToMessageData(v___x_154_);
return v___x_155_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__5(void){
_start:
{
lean_object* v___x_157_; lean_object* v___x_158_; 
v___x_157_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__4));
v___x_158_ = l_Lean_stringToMessageData(v___x_157_);
return v___x_158_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg(lean_object* v_step_159_, lean_object* v_e_160_, lean_object* v_val_161_, lean_object* v_a_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_, lean_object* v___y_167_, lean_object* v___y_168_, lean_object* v___y_169_){
_start:
{
lean_object* v___y_172_; lean_object* v_snd_181_; lean_object* v___x_183_; uint8_t v_isShared_184_; uint8_t v_isSharedCheck_278_; 
v_snd_181_ = lean_ctor_get(v_a_162_, 1);
v_isSharedCheck_278_ = !lean_is_exclusive(v_a_162_);
if (v_isSharedCheck_278_ == 0)
{
lean_object* v_unused_279_; 
v_unused_279_ = lean_ctor_get(v_a_162_, 0);
lean_dec(v_unused_279_);
v___x_183_ = v_a_162_;
v_isShared_184_ = v_isSharedCheck_278_;
goto v_resetjp_182_;
}
else
{
lean_inc(v_snd_181_);
lean_dec(v_a_162_);
v___x_183_ = lean_box(0);
v_isShared_184_ = v_isSharedCheck_278_;
goto v_resetjp_182_;
}
v___jp_171_:
{
if (lean_ptr_tag(v___y_172_) == 0)
{
lean_object* v_a_173_; 
v_a_173_ = lean_ctor_get(v___y_172_, 0);
lean_inc(v_a_173_);
lean_dec_ref_known(v___y_172_, 1);
if (lean_obj_tag(v_a_173_) == 0)
{
lean_object* v_a_174_; uint8_t v_tag_175_; 
lean_dec_ref(v_val_161_);
lean_dec_ref(v_e_160_);
lean_dec_ref(v_step_159_);
v_a_174_ = lean_ctor_get(v_a_173_, 0);
lean_inc(v_a_174_);
lean_dec_ref_known(v_a_173_, 1);
v_tag_175_ = 0;
struct lean_results_1 _res = {v_a_174_, v_tag_175_};
return _res;
}
else
{
lean_object* v_a_176_; 
v_a_176_ = lean_ctor_get(v_a_173_, 0);
lean_inc(v_a_176_);
lean_dec_ref_known(v_a_173_, 1);
v_a_162_ = v_a_176_;
goto _start;
}
}
else
{
lean_object* v_a_179_; uint8_t v_tag_180_; 
lean_dec_ref(v_val_161_);
lean_dec_ref(v_e_160_);
lean_dec_ref(v_step_159_);
v_a_179_ = lean_ctor_get(v___y_172_, 0);
lean_inc(v_a_179_);
lean_dec_ref_known(v___y_172_, 1);
v_tag_180_ = 1;
struct lean_results_1 _res = {v_a_179_, v_tag_180_};
return _res;
}
}
v_resetjp_182_:
{
lean_object* v_resume_x3f_185_; lean_object* v___x_186_; lean_object* v_cache_187_; lean_object* v_hypCache_188_; lean_object* v_congrCache_189_; lean_object* v_dsimpCache_190_; lean_object* v_usedTheorems_191_; lean_object* v_numSteps_192_; lean_object* v_diag_193_; lean_object* v_numRefused_194_; lean_object* v_refusal_x3f_195_; lean_object* v_nextGuard_x3f_196_; lean_object* v___x_198_; uint8_t v_isShared_199_; uint8_t v_isSharedCheck_275_; 
v_resume_x3f_185_ = lean_box(0);
v___x_186_ = lean_st_ref_take(v___y_165_);
v_cache_187_ = lean_ctor_get(v___x_186_, 0);
v_hypCache_188_ = lean_ctor_get(v___x_186_, 1);
v_congrCache_189_ = lean_ctor_get(v___x_186_, 2);
v_dsimpCache_190_ = lean_ctor_get(v___x_186_, 3);
v_usedTheorems_191_ = lean_ctor_get(v___x_186_, 4);
v_numSteps_192_ = lean_ctor_get(v___x_186_, 5);
v_diag_193_ = lean_ctor_get(v___x_186_, 6);
v_numRefused_194_ = lean_ctor_get(v___x_186_, 7);
v_refusal_x3f_195_ = lean_ctor_get(v___x_186_, 8);
v_nextGuard_x3f_196_ = lean_ctor_get(v___x_186_, 11);
v_isSharedCheck_275_ = !lean_is_exclusive(v___x_186_);
if (v_isSharedCheck_275_ == 0)
{
lean_object* v_unused_276_; lean_object* v_unused_277_; 
v_unused_276_ = lean_ctor_get(v___x_186_, 10);
lean_dec(v_unused_276_);
v_unused_277_ = lean_ctor_get(v___x_186_, 9);
lean_dec(v_unused_277_);
v___x_198_ = v___x_186_;
v_isShared_199_ = v_isSharedCheck_275_;
goto v_resetjp_197_;
}
else
{
lean_inc(v_nextGuard_x3f_196_);
lean_inc(v_refusal_x3f_195_);
lean_inc(v_numRefused_194_);
lean_inc(v_diag_193_);
lean_inc(v_numSteps_192_);
lean_inc(v_usedTheorems_191_);
lean_inc(v_dsimpCache_190_);
lean_inc(v_congrCache_189_);
lean_inc(v_hypCache_188_);
lean_inc(v_cache_187_);
lean_dec(v___x_186_);
v___x_198_ = lean_box(0);
v_isShared_199_ = v_isSharedCheck_275_;
goto v_resetjp_197_;
}
v_resetjp_197_:
{
lean_object* v___x_201_; 
lean_inc(v_snd_181_);
if (v_isShared_199_ == 0)
{
lean_ctor_set(v___x_198_, 10, v_resume_x3f_185_);
lean_ctor_set(v___x_198_, 9, v_snd_181_);
v___x_201_ = v___x_198_;
goto v_reusejp_200_;
}
else
{
lean_object* v_reuseFailAlloc_274_; 
v_reuseFailAlloc_274_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_274_, 0, v_cache_187_);
lean_ctor_set(v_reuseFailAlloc_274_, 1, v_hypCache_188_);
lean_ctor_set(v_reuseFailAlloc_274_, 2, v_congrCache_189_);
lean_ctor_set(v_reuseFailAlloc_274_, 3, v_dsimpCache_190_);
lean_ctor_set(v_reuseFailAlloc_274_, 4, v_usedTheorems_191_);
lean_ctor_set(v_reuseFailAlloc_274_, 5, v_numSteps_192_);
lean_ctor_set(v_reuseFailAlloc_274_, 6, v_diag_193_);
lean_ctor_set(v_reuseFailAlloc_274_, 7, v_numRefused_194_);
lean_ctor_set(v_reuseFailAlloc_274_, 8, v_refusal_x3f_195_);
lean_ctor_set(v_reuseFailAlloc_274_, 9, v_snd_181_);
lean_ctor_set(v_reuseFailAlloc_274_, 10, v_resume_x3f_185_);
lean_ctor_set(v_reuseFailAlloc_274_, 11, v_nextGuard_x3f_196_);
v___x_201_ = v_reuseFailAlloc_274_;
goto v_reusejp_200_;
}
v_reusejp_200_:
{
lean_object* v___x_202_; lean_object* v___x_203_; 
v___x_202_ = lean_st_ref_put(v___y_165_, v___x_201_);
lean_inc_ref(v_step_159_);
lean_inc(v___y_169_);
lean_inc_ref(v___y_168_);
lean_inc(v___y_167_);
lean_inc_ref(v___y_166_);
lean_inc(v___y_165_);
lean_inc_ref(v___y_164_);
lean_inc(v___y_163_);
lean_inc_ref(v_e_160_);
v___x_203_ = lean_apply_9(v_step_159_, v_e_160_, v___y_163_, v___y_164_, v___y_165_, v___y_166_, v___y_167_, v___y_168_, v___y_169_, lean_box(0));
if (lean_ptr_tag(v___x_203_) == 0)
{
lean_object* v_a_204_; lean_object* v___x_206_; uint8_t v_isShared_207_; uint8_t v_isSharedCheck_271_; 
v_a_204_ = lean_ctor_get(v___x_203_, 0);
v_isSharedCheck_271_ = !lean_is_exclusive(v___x_203_);
if (v_isSharedCheck_271_ == 0)
{
v___x_206_ = v___x_203_;
v_isShared_207_ = v_isSharedCheck_271_;
goto v_resetjp_205_;
}
else
{
lean_inc(v_a_204_);
lean_dec(v___x_203_);
v___x_206_ = lean_box(0);
v_isShared_207_ = v_isSharedCheck_271_;
goto v_resetjp_205_;
}
v_resetjp_205_:
{
lean_object* v___x_208_; lean_object* v_cache_209_; lean_object* v_hypCache_210_; lean_object* v_congrCache_211_; lean_object* v_dsimpCache_212_; lean_object* v_usedTheorems_213_; lean_object* v_numSteps_214_; lean_object* v_diag_215_; lean_object* v_numRefused_216_; lean_object* v_refusal_x3f_217_; lean_object* v_lastRewrite_x3f_218_; lean_object* v_nextGuard_x3f_219_; lean_object* v___x_221_; uint8_t v_isShared_222_; uint8_t v_isSharedCheck_269_; 
v___x_208_ = lean_st_ref_take(v___y_165_);
v_cache_209_ = lean_ctor_get(v___x_208_, 0);
v_hypCache_210_ = lean_ctor_get(v___x_208_, 1);
v_congrCache_211_ = lean_ctor_get(v___x_208_, 2);
v_dsimpCache_212_ = lean_ctor_get(v___x_208_, 3);
v_usedTheorems_213_ = lean_ctor_get(v___x_208_, 4);
v_numSteps_214_ = lean_ctor_get(v___x_208_, 5);
v_diag_215_ = lean_ctor_get(v___x_208_, 6);
v_numRefused_216_ = lean_ctor_get(v___x_208_, 7);
v_refusal_x3f_217_ = lean_ctor_get(v___x_208_, 8);
v_lastRewrite_x3f_218_ = lean_ctor_get(v___x_208_, 10);
v_nextGuard_x3f_219_ = lean_ctor_get(v___x_208_, 11);
v_isSharedCheck_269_ = !lean_is_exclusive(v___x_208_);
if (v_isSharedCheck_269_ == 0)
{
lean_object* v_unused_270_; 
v_unused_270_ = lean_ctor_get(v___x_208_, 9);
lean_dec(v_unused_270_);
v___x_221_ = v___x_208_;
v_isShared_222_ = v_isSharedCheck_269_;
goto v_resetjp_220_;
}
else
{
lean_inc(v_nextGuard_x3f_219_);
lean_inc(v_lastRewrite_x3f_218_);
lean_inc(v_refusal_x3f_217_);
lean_inc(v_numRefused_216_);
lean_inc(v_diag_215_);
lean_inc(v_numSteps_214_);
lean_inc(v_usedTheorems_213_);
lean_inc(v_dsimpCache_212_);
lean_inc(v_congrCache_211_);
lean_inc(v_hypCache_210_);
lean_inc(v_cache_209_);
lean_dec(v___x_208_);
v___x_221_ = lean_box(0);
v_isShared_222_ = v_isSharedCheck_269_;
goto v_resetjp_220_;
}
v_resetjp_220_:
{
lean_object* v___x_224_; 
if (v_isShared_222_ == 0)
{
lean_ctor_set(v___x_221_, 9, v_resume_x3f_185_);
v___x_224_ = v___x_221_;
goto v_reusejp_223_;
}
else
{
lean_object* v_reuseFailAlloc_268_; 
v_reuseFailAlloc_268_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_268_, 0, v_cache_209_);
lean_ctor_set(v_reuseFailAlloc_268_, 1, v_hypCache_210_);
lean_ctor_set(v_reuseFailAlloc_268_, 2, v_congrCache_211_);
lean_ctor_set(v_reuseFailAlloc_268_, 3, v_dsimpCache_212_);
lean_ctor_set(v_reuseFailAlloc_268_, 4, v_usedTheorems_213_);
lean_ctor_set(v_reuseFailAlloc_268_, 5, v_numSteps_214_);
lean_ctor_set(v_reuseFailAlloc_268_, 6, v_diag_215_);
lean_ctor_set(v_reuseFailAlloc_268_, 7, v_numRefused_216_);
lean_ctor_set(v_reuseFailAlloc_268_, 8, v_refusal_x3f_217_);
lean_ctor_set(v_reuseFailAlloc_268_, 9, v_resume_x3f_185_);
lean_ctor_set(v_reuseFailAlloc_268_, 10, v_lastRewrite_x3f_218_);
lean_ctor_set(v_reuseFailAlloc_268_, 11, v_nextGuard_x3f_219_);
v___x_224_ = v_reuseFailAlloc_268_;
goto v_reusejp_223_;
}
v_reusejp_223_:
{
lean_object* v___x_225_; lean_object* v___y_227_; 
v___x_225_ = lean_st_ref_put(v___y_165_, v___x_224_);
if (lean_obj_tag(v_a_204_) == 2)
{
lean_object* v_e_x3f_265_; 
v_e_x3f_265_ = lean_ctor_get(v_a_204_, 0);
if (!lean_is_scalar(v_e_x3f_265_))
{
lean_object* v_val_266_; 
v_val_266_ = lean_ctor_get(v_e_x3f_265_, 0);
lean_inc(v_val_266_);
v___y_227_ = v_val_266_;
goto v___jp_226_;
}
else
{
lean_inc_ref(v_e_160_);
v___y_227_ = v_e_160_;
goto v___jp_226_;
}
}
else
{
lean_object* v_e_267_; 
v_e_267_ = lean_ctor_get(v_a_204_, 0);
lean_inc_ref(v_e_267_);
v___y_227_ = v_e_267_;
goto v___jp_226_;
}
v___jp_226_:
{
uint8_t v___x_228_; 
v___x_228_ = lean_expr_eqv(v___y_227_, v_e_160_);
if (v___x_228_ == 0)
{
lean_object* v___x_229_; lean_object* v_lastRewrite_x3f_230_; 
lean_del_object(v___x_206_);
lean_del_object(v___x_183_);
v___x_229_ = lean_st_ref_get(v___y_165_);
v_lastRewrite_x3f_230_ = lean_ctor_get(v___x_229_, 10);
lean_inc(v_lastRewrite_x3f_230_);
lean_dec(v___x_229_);
if (!lean_is_scalar(v_lastRewrite_x3f_230_))
{
lean_object* v_val_233_; lean_object* v_snd_234_; lean_object* v___x_236_; uint8_t v_isShared_237_; uint8_t v_isSharedCheck_256_; 
v_val_233_ = lean_ctor_get(v_lastRewrite_x3f_230_, 0);
lean_inc(v_val_233_);
v_snd_234_ = lean_ctor_get(v_val_233_, 1);
v_isSharedCheck_256_ = !lean_is_exclusive(v_val_233_);
if (v_isSharedCheck_256_ == 0)
{
lean_object* v_unused_257_; 
v_unused_257_ = lean_ctor_get(v_val_233_, 0);
lean_dec(v_unused_257_);
v___x_236_ = v_val_233_;
v_isShared_237_ = v_isSharedCheck_256_;
goto v_resetjp_235_;
}
else
{
lean_inc(v_snd_234_);
lean_dec(v_val_233_);
v___x_236_ = lean_box(0);
v_isShared_237_ = v_isSharedCheck_256_;
goto v_resetjp_235_;
}
v_resetjp_235_:
{
lean_object* v_snd_238_; lean_object* v___x_240_; uint8_t v_isShared_241_; uint8_t v_isSharedCheck_254_; 
v_snd_238_ = lean_ctor_get(v_snd_234_, 1);
v_isSharedCheck_254_ = !lean_is_exclusive(v_snd_234_);
if (v_isSharedCheck_254_ == 0)
{
lean_object* v_unused_255_; 
v_unused_255_ = lean_ctor_get(v_snd_234_, 0);
lean_dec(v_unused_255_);
v___x_240_ = v_snd_234_;
v_isShared_241_ = v_isSharedCheck_254_;
goto v_resetjp_239_;
}
else
{
lean_inc(v_snd_238_);
lean_dec(v_snd_234_);
v___x_240_ = lean_box(0);
v_isShared_241_ = v_isSharedCheck_254_;
goto v_resetjp_239_;
}
v_resetjp_239_:
{
lean_object* v___y_242_; uint8_t v___y_243_; 
{
struct lean_results_1 _res = l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__0___redArg(v_snd_238_);
v___y_242_ = _res.v0;
v___y_243_ = _res.v1;
}
if (v___y_243_ == 0)
{
lean_object* v___x_244_; lean_object* v___x_246_; 
v___x_244_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__3, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__3_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__3);
if (v_isShared_241_ == 0)
{
lean_ctor_set_tag(v___x_240_, 8);
lean_ctor_set(v___x_240_, 1, v___y_242_);
lean_ctor_set(v___x_240_, 0, v___x_244_);
v___x_246_ = v___x_240_;
goto v_reusejp_245_;
}
else
{
lean_object* v_reuseFailAlloc_252_; 
v_reuseFailAlloc_252_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_252_, 0, v___x_244_);
lean_ctor_set(v_reuseFailAlloc_252_, 1, v___y_242_);
v___x_246_ = v_reuseFailAlloc_252_;
goto v_reusejp_245_;
}
v_reusejp_245_:
{
lean_object* v___x_247_; lean_object* v___x_249_; 
v___x_247_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__5, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__5_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__5);
if (v_isShared_237_ == 0)
{
lean_ctor_set_tag(v___x_236_, 8);
lean_ctor_set(v___x_236_, 1, v___x_247_);
lean_ctor_set(v___x_236_, 0, v___x_246_);
v___x_249_ = v___x_236_;
goto v_reusejp_248_;
}
else
{
lean_object* v_reuseFailAlloc_251_; 
v_reuseFailAlloc_251_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_251_, 0, v___x_246_);
lean_ctor_set(v_reuseFailAlloc_251_, 1, v___x_247_);
v___x_249_ = v_reuseFailAlloc_251_;
goto v_reusejp_248_;
}
v_reusejp_248_:
{
lean_object* v___x_250_; 
lean_inc_ref(v_e_160_);
lean_inc_ref(v_val_161_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0(v_val_161_, v_e_160_, v___y_227_, v_lastRewrite_x3f_230_, v_resume_x3f_185_, v_snd_181_, v_a_204_, v___x_249_, v___y_163_, v___y_164_, v___y_165_, v___y_166_, v___y_167_, v___y_168_, v___y_169_);
v___x_250_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_250_, 0, _res.v0);
}
v___y_172_ = v___x_250_;
goto v___jp_171_;
}
}
}
else
{
uint8_t v_tag_253_; 
lean_del_object(v___x_240_);
lean_del_object(v___x_236_);
lean_dec_ref_known(v_lastRewrite_x3f_230_, 1);
lean_dec_ref(v___y_227_);
lean_dec(v_a_204_);
lean_dec(v_snd_181_);
lean_dec_ref(v_val_161_);
lean_dec_ref(v_e_160_);
lean_dec_ref(v_step_159_);
v_tag_253_ = 1;
struct lean_results_1 _res = {v___y_242_, v_tag_253_};
return _res;
}
}
}
}
else
{
lean_object* v___x_231_; lean_object* v___x_232_; 
v___x_231_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__1, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__1_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___closed__1);
lean_inc_ref(v_e_160_);
lean_inc_ref(v_val_161_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___lam__0(v_val_161_, v_e_160_, v___y_227_, v_lastRewrite_x3f_230_, v_resume_x3f_185_, v_snd_181_, v_a_204_, v___x_231_, v___y_163_, v___y_164_, v___y_165_, v___y_166_, v___y_167_, v___y_168_, v___y_169_);
v___x_232_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_232_, 0, _res.v0);
}
v___y_172_ = v___x_232_;
goto v___jp_171_;
}
}
else
{
lean_object* v___x_259_; 
lean_dec_ref(v___y_227_);
lean_dec_ref(v_val_161_);
lean_dec_ref(v_e_160_);
lean_dec_ref(v_step_159_);
if (v_isShared_207_ == 0)
{
lean_ctor_set_tag(v___x_206_, 1);
v___x_259_ = v___x_206_;
goto v_reusejp_258_;
}
else
{
lean_object* v_reuseFailAlloc_264_; 
v_reuseFailAlloc_264_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_264_, 0, v_a_204_);
v___x_259_ = v_reuseFailAlloc_264_;
goto v_reusejp_258_;
}
v_reusejp_258_:
{
lean_object* v___x_261_; 
if (v_isShared_184_ == 0)
{
lean_ctor_set(v___x_183_, 0, v___x_259_);
v___x_261_ = v___x_183_;
goto v_reusejp_260_;
}
else
{
lean_object* v_reuseFailAlloc_263_; 
v_reuseFailAlloc_263_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_263_, 0, v___x_259_);
lean_ctor_set(v_reuseFailAlloc_263_, 1, v_snd_181_);
v___x_261_ = v_reuseFailAlloc_263_;
goto v_reusejp_260_;
}
v_reusejp_260_:
{
uint8_t v_tag_262_; 
v_tag_262_ = 0;
struct lean_results_1 _res = {v___x_261_, v_tag_262_};
return _res;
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
lean_object* v_a_272_; uint8_t v_tag_273_; 
lean_del_object(v___x_183_);
lean_dec(v_snd_181_);
lean_dec_ref(v_val_161_);
lean_dec_ref(v_e_160_);
lean_dec_ref(v_step_159_);
v_a_272_ = lean_ctor_get(v___x_203_, 0);
lean_inc(v_a_272_);
lean_dec_ref_known(v___x_203_, 1);
v_tag_273_ = 1;
struct lean_results_1 _res = {v_a_272_, v_tag_273_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg___boxed(lean_object* v_step_280_, lean_object* v_e_281_, lean_object* v_val_282_, lean_object* v_a_283_, lean_object* v___y_284_, lean_object* v___y_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_){
_start:
{
lean_object* v_res_292_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg(v_step_280_, v_e_281_, v_val_282_, v_a_283_, v___y_284_, v___y_285_, v___y_286_, v___y_287_, v___y_288_, v___y_289_, v___y_290_);
v_res_292_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_292_, 0, _res.v0);
}
lean_dec(v___y_290_);
lean_dec_ref(v___y_289_);
lean_dec(v___y_288_);
lean_dec_ref(v___y_287_);
lean_dec(v___y_286_);
lean_dec_ref(v___y_285_);
lean_dec(v___y_284_);
return v_res_292_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_Guarded_guardedStep(lean_object* v_guard_x3f_297_, lean_object* v_step_298_, lean_object* v_e_299_, lean_object* v_a_300_, lean_object* v_a_301_, lean_object* v_a_302_, lean_object* v_a_303_, lean_object* v_a_304_, lean_object* v_a_305_, lean_object* v_a_306_){
_start:
{
if (lean_obj_tag(v_guard_x3f_297_) == 1)
{
lean_object* v_val_308_; lean_object* v___x_309_; lean_object* v___y_310_; uint8_t v___y_311_; 
v_val_308_ = lean_ctor_get(v_guard_x3f_297_, 0);
lean_inc(v_val_308_);
lean_dec_ref_known(v_guard_x3f_297_, 1);
v___x_309_ = ((lean_object*)(l_Lean_Meta_Simp_Guarded_guardedStep___closed__0));
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg(v_step_298_, v_e_299_, v_val_308_, v___x_309_, v_a_300_, v_a_301_, v_a_302_, v_a_303_, v_a_304_, v_a_305_, v_a_306_);
v___y_310_ = _res.v0;
v___y_311_ = _res.v1;
}
if (v___y_311_ == 0)
{
lean_object* v_fst_312_; 
v_fst_312_ = lean_ctor_get(v___y_310_, 0);
lean_inc(v_fst_312_);
lean_dec(v___y_310_);
if (!lean_is_scalar(v_fst_312_))
{
lean_object* v_val_315_; uint8_t v_tag_316_; 
v_val_315_ = lean_ctor_get(v_fst_312_, 0);
lean_inc(v_val_315_);
lean_dec_ref_known(v_fst_312_, 1);
v_tag_316_ = 0;
struct lean_results_1 _res = {v_val_315_, v_tag_316_};
return _res;
}
else
{
lean_object* v___x_313_; uint8_t v_tag_314_; 
v___x_313_ = ((lean_object*)(l_Lean_Meta_Simp_Guarded_guardedStep___closed__1));
v_tag_314_ = 0;
struct lean_results_1 _res = {v___x_313_, v_tag_314_};
return _res;
}
}
else
{
uint8_t v_tag_317_; 
v_tag_317_ = 1;
struct lean_results_1 _res = {v___y_310_, v_tag_317_};
return _res;
}
}
else
{
lean_object* v___x_318_; 
lean_dec(v_guard_x3f_297_);
lean_inc(v_a_306_);
lean_inc_ref(v_a_305_);
lean_inc(v_a_304_);
lean_inc_ref(v_a_303_);
lean_inc(v_a_302_);
lean_inc_ref(v_a_301_);
lean_inc(v_a_300_);
v___x_318_ = lean_apply_9(v_step_298_, v_e_299_, v_a_300_, v_a_301_, v_a_302_, v_a_303_, v_a_304_, v_a_305_, v_a_306_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_318_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_318_);
lean_dec_ref(v___x_318_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_guardedStep___boxed(lean_object* v_guard_x3f_319_, lean_object* v_step_320_, lean_object* v_e_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_, lean_object* v_a_325_, lean_object* v_a_326_, lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_){
_start:
{
lean_object* v_res_330_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Guarded_guardedStep(v_guard_x3f_319_, v_step_320_, v_e_321_, v_a_322_, v_a_323_, v_a_324_, v_a_325_, v_a_326_, v_a_327_, v_a_328_);
v_res_330_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_330_, 0, _res.v0);
}
lean_dec(v_a_328_);
lean_dec_ref(v_a_327_);
lean_dec(v_a_326_);
lean_dec_ref(v_a_325_);
lean_dec(v_a_324_);
lean_dec_ref(v_a_323_);
lean_dec(v_a_322_);
return v_res_330_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1(lean_object* v_step_331_, lean_object* v_e_332_, lean_object* v_val_333_, lean_object* v_inst_334_, lean_object* v_a_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___redArg(v_step_331_, v_e_332_, v_val_333_, v_a_335_, v___y_336_, v___y_337_, v___y_338_, v___y_339_, v___y_340_, v___y_341_, v___y_342_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1___boxed(lean_object* v_step_346_, lean_object* v_e_347_, lean_object* v_val_348_, lean_object* v_inst_349_, lean_object* v_a_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_, lean_object* v___y_356_, lean_object* v___y_357_, lean_object* v___y_358_){
_start:
{
lean_object* v_res_359_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Simp_Guarded_guardedStep_spec__1(v_step_346_, v_e_347_, v_val_348_, v_inst_349_, v_a_350_, v___y_351_, v___y_352_, v___y_353_, v___y_354_, v___y_355_, v___y_356_, v___y_357_);
v_res_359_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_359_, 0, _res.v0);
}
lean_dec(v___y_357_);
lean_dec_ref(v___y_356_);
lean_dec(v___y_355_);
lean_dec_ref(v___y_354_);
lean_dec(v___y_353_);
lean_dec_ref(v___y_352_);
lean_dec(v___y_351_);
return v_res_359_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___lam__0(lean_object* v_a_360_, lean_object* v_val_361_, lean_object* v_a_x3f_362_){
_start:
{
lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; uint8_t v_tag_367_; 
v___x_364_ = lean_st_ref_take(v_a_360_);
lean_dec(v___x_364_);
v___x_365_ = lean_box(0);
v___x_366_ = lean_st_ref_put(v_a_360_, v_val_361_);
v_tag_367_ = 0;
struct lean_results_1 _res = {v___x_365_, v_tag_367_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___lam__0___boxed(lean_object* v_a_368_, lean_object* v_val_369_, lean_object* v_a_x3f_370_, lean_object* v___y_371_){
_start:
{
lean_object* v_res_372_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___lam__0(v_a_368_, v_val_369_, v_a_x3f_370_);
v_res_372_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_372_, 0, _res.v0);
}
lean_dec(v_a_x3f_370_);
lean_dec(v_a_368_);
return v_res_372_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__0(void){
_start:
{
lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; 
v___x_373_ = lean_box(0);
v___x_374_ = lean_unsigned_to_nat(16u);
v___x_375_ = lean_mk_array(v___x_374_, v___x_373_);
return v___x_375_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__1(void){
_start:
{
lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; 
v___x_376_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__0, &l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__0);
v___x_377_ = lean_unsigned_to_nat(0u);
v___x_378_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_378_, 0, v___x_377_);
lean_ctor_set(v___x_378_, 1, v___x_376_);
return v___x_378_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg(lean_object* v_numLocalInstances_379_, lean_object* v_x_380_, lean_object* v_a_381_, lean_object* v_a_382_, lean_object* v_a_383_, lean_object* v_a_384_, lean_object* v_a_385_, lean_object* v_a_386_, lean_object* v_a_387_, lean_object* v_a_388_){
_start:
{
lean_object* v_localInstances_390_; lean_object* v___x_391_; uint8_t v___x_392_; 
v_localInstances_390_ = lean_ctor_get(v_a_385_, 3);
v___x_391_ = lean_array_get_size(v_localInstances_390_);
v___x_392_ = lean_nat_dec_eq(v___x_391_, v_numLocalInstances_379_);
if (v___x_392_ == 0)
{
lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v_r_397_; 
v___x_393_ = lean_st_ref_get(v_a_381_);
v___x_394_ = lean_st_ref_take(v_a_381_);
lean_dec(v___x_394_);
v___x_395_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__1, &l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___closed__1);
v___x_396_ = lean_st_ref_put(v_a_381_, v___x_395_);
lean_inc(v_a_388_);
lean_inc_ref(v_a_387_);
lean_inc(v_a_386_);
lean_inc_ref(v_a_385_);
lean_inc(v_a_384_);
lean_inc_ref(v_a_383_);
lean_inc(v_a_382_);
lean_inc(v_a_381_);
v_r_397_ = lean_apply_9(v_x_380_, v_a_381_, v_a_382_, v_a_383_, v_a_384_, v_a_385_, v_a_386_, v_a_387_, v_a_388_, lean_box(0));
if (lean_ptr_tag(v_r_397_) == 0)
{
lean_object* v_a_398_; lean_object* v___x_400_; uint8_t v_isShared_401_; uint8_t v_isSharedCheck_408_; 
v_a_398_ = lean_ctor_get(v_r_397_, 0);
v_isSharedCheck_408_ = !lean_is_exclusive(v_r_397_);
if (v_isSharedCheck_408_ == 0)
{
v___x_400_ = v_r_397_;
v_isShared_401_ = v_isSharedCheck_408_;
goto v_resetjp_399_;
}
else
{
lean_inc(v_a_398_);
lean_dec(v_r_397_);
v___x_400_ = lean_box(0);
v_isShared_401_ = v_isSharedCheck_408_;
goto v_resetjp_399_;
}
v_resetjp_399_:
{
lean_object* v___x_403_; 
lean_inc(v_a_398_);
if (v_isShared_401_ == 0)
{
lean_ctor_set_tag(v___x_400_, 1);
v___x_403_ = v___x_400_;
goto v_reusejp_402_;
}
else
{
lean_object* v_reuseFailAlloc_407_; 
v_reuseFailAlloc_407_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_407_, 0, v_a_398_);
v___x_403_ = v_reuseFailAlloc_407_;
goto v_reusejp_402_;
}
v_reusejp_402_:
{
lean_object* v___y_404_; uint8_t v___y_405_; uint8_t v_tag_406_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___lam__0(v_a_381_, v___x_393_, v___x_403_);
v___y_404_ = _res.v0;
v___y_405_ = _res.v1;
}
lean_dec_ref(v___x_403_);
lean_dec(v___y_404_);
v_tag_406_ = 0;
struct lean_results_1 _res = {v_a_398_, v_tag_406_};
return _res;
}
}
}
else
{
lean_object* v_a_409_; lean_object* v___x_410_; lean_object* v___y_411_; uint8_t v___y_412_; uint8_t v_tag_413_; 
v_a_409_ = lean_ctor_get(v_r_397_, 0);
lean_inc(v_a_409_);
lean_dec_ref_known(v_r_397_, 1);
v___x_410_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___lam__0(v_a_381_, v___x_393_, v___x_410_);
v___y_411_ = _res.v0;
v___y_412_ = _res.v1;
}
lean_dec(v___y_411_);
v_tag_413_ = 1;
struct lean_results_1 _res = {v_a_409_, v_tag_413_};
return _res;
}
}
else
{
lean_object* v___x_414_; 
lean_inc(v_a_388_);
lean_inc_ref(v_a_387_);
lean_inc(v_a_386_);
lean_inc_ref(v_a_385_);
lean_inc(v_a_384_);
lean_inc_ref(v_a_383_);
lean_inc(v_a_382_);
lean_inc(v_a_381_);
v___x_414_ = lean_apply_9(v_x_380_, v_a_381_, v_a_382_, v_a_383_, v_a_384_, v_a_385_, v_a_386_, v_a_387_, v_a_388_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_414_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_414_);
lean_dec_ref(v___x_414_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg___boxed(lean_object* v_numLocalInstances_415_, lean_object* v_x_416_, lean_object* v_a_417_, lean_object* v_a_418_, lean_object* v_a_419_, lean_object* v_a_420_, lean_object* v_a_421_, lean_object* v_a_422_, lean_object* v_a_423_, lean_object* v_a_424_, lean_object* v_a_425_){
_start:
{
lean_object* v_res_426_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg(v_numLocalInstances_415_, v_x_416_, v_a_417_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_, v_a_424_);
v_res_426_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_426_, 0, _res.v0);
}
lean_dec(v_a_424_);
lean_dec_ref(v_a_423_);
lean_dec(v_a_422_);
lean_dec_ref(v_a_421_);
lean_dec(v_a_420_);
lean_dec_ref(v_a_419_);
lean_dec(v_a_418_);
lean_dec(v_a_417_);
lean_dec(v_numLocalInstances_415_);
return v_res_426_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder(lean_object* v_00_u03b1_427_, lean_object* v_numLocalInstances_428_, lean_object* v_x_429_, lean_object* v_a_430_, lean_object* v_a_431_, lean_object* v_a_432_, lean_object* v_a_433_, lean_object* v_a_434_, lean_object* v_a_435_, lean_object* v_a_436_, lean_object* v_a_437_){
_start:
{
return l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg(v_numLocalInstances_428_, v_x_429_, v_a_430_, v_a_431_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___boxed(lean_object* v_00_u03b1_441_, lean_object* v_numLocalInstances_442_, lean_object* v_x_443_, lean_object* v_a_444_, lean_object* v_a_445_, lean_object* v_a_446_, lean_object* v_a_447_, lean_object* v_a_448_, lean_object* v_a_449_, lean_object* v_a_450_, lean_object* v_a_451_, lean_object* v_a_452_){
_start:
{
lean_object* v_res_453_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder(v_00_u03b1_441_, v_numLocalInstances_442_, v_x_443_, v_a_444_, v_a_445_, v_a_446_, v_a_447_, v_a_448_, v_a_449_, v_a_450_, v_a_451_);
v_res_453_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_453_, 0, _res.v0);
}
lean_dec(v_a_451_);
lean_dec_ref(v_a_450_);
lean_dec(v_a_449_);
lean_dec_ref(v_a_448_);
lean_dec(v_a_447_);
lean_dec_ref(v_a_446_);
lean_dec(v_a_445_);
lean_dec(v_a_444_);
lean_dec(v_numLocalInstances_442_);
return v_res_453_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16_spec__22___redArg(lean_object* v_x_454_, lean_object* v_x_455_){
_start:
{
if (!lean_is_scalar(v_x_455_))
{
lean_object* v_key_456_; lean_object* v_value_457_; lean_object* v_tail_458_; lean_object* v___x_460_; uint8_t v_isShared_461_; uint8_t v_isSharedCheck_481_; 
v_key_456_ = lean_ctor_get(v_x_455_, 0);
v_value_457_ = lean_ctor_get(v_x_455_, 1);
v_tail_458_ = lean_ctor_get(v_x_455_, 2);
v_isSharedCheck_481_ = !lean_is_exclusive(v_x_455_);
if (v_isSharedCheck_481_ == 0)
{
v___x_460_ = v_x_455_;
v_isShared_461_ = v_isSharedCheck_481_;
goto v_resetjp_459_;
}
else
{
lean_inc(v_tail_458_);
lean_inc(v_value_457_);
lean_inc(v_key_456_);
lean_dec(v_x_455_);
v___x_460_ = lean_box(0);
v_isShared_461_ = v_isSharedCheck_481_;
goto v_resetjp_459_;
}
v_resetjp_459_:
{
lean_object* v___x_462_; uint64_t v___x_463_; uint64_t v___x_464_; uint64_t v___x_465_; uint64_t v_fold_466_; uint64_t v___x_467_; uint64_t v___x_468_; uint64_t v___x_469_; size_t v___x_470_; size_t v___x_471_; size_t v___x_472_; size_t v___x_473_; size_t v___x_474_; lean_object* v___x_475_; lean_object* v___x_477_; 
v___x_462_ = lean_array_get_size(v_x_454_);
v___x_463_ = l_Lean_ExprStructEq_hash(v_key_456_);
v___x_464_ = 32ULL;
v___x_465_ = lean_uint64_shift_right(v___x_463_, v___x_464_);
v_fold_466_ = lean_uint64_xor(v___x_463_, v___x_465_);
v___x_467_ = 16ULL;
v___x_468_ = lean_uint64_shift_right(v_fold_466_, v___x_467_);
v___x_469_ = lean_uint64_xor(v_fold_466_, v___x_468_);
v___x_470_ = lean_uint64_to_usize(v___x_469_);
v___x_471_ = lean_usize_of_nat(v___x_462_);
v___x_472_ = ((size_t)1ULL);
v___x_473_ = lean_usize_sub(v___x_471_, v___x_472_);
v___x_474_ = lean_usize_land(v___x_470_, v___x_473_);
v___x_475_ = lean_array_uget_borrowed(v_x_454_, v___x_474_);
lean_inc(v___x_475_);
if (v_isShared_461_ == 0)
{
lean_ctor_set(v___x_460_, 2, v___x_475_);
v___x_477_ = v___x_460_;
goto v_reusejp_476_;
}
else
{
lean_object* v_reuseFailAlloc_480_; 
v_reuseFailAlloc_480_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_480_, 0, v_key_456_);
lean_ctor_set(v_reuseFailAlloc_480_, 1, v_value_457_);
lean_ctor_set(v_reuseFailAlloc_480_, 2, v___x_475_);
v___x_477_ = v_reuseFailAlloc_480_;
goto v_reusejp_476_;
}
v_reusejp_476_:
{
lean_object* v___x_478_; 
v___x_478_ = lean_array_uset(v_x_454_, v___x_474_, v___x_477_);
v_x_454_ = v___x_478_;
v_x_455_ = v_tail_458_;
goto _start;
}
}
}
else
{
return v_x_454_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16___redArg(lean_object* v_i_482_, lean_object* v_source_483_, lean_object* v_target_484_){
_start:
{
lean_object* v___x_485_; uint8_t v___x_486_; 
v___x_485_ = lean_array_get_size(v_source_483_);
v___x_486_ = lean_nat_dec_lt(v_i_482_, v___x_485_);
if (v___x_486_ == 0)
{
lean_dec_ref(v_source_483_);
lean_dec(v_i_482_);
return v_target_484_;
}
else
{
lean_object* v_xs_487_; lean_object* v_es_488_; lean_object* v___x_489_; lean_object* v_source_490_; lean_object* v_target_491_; lean_object* v___x_492_; lean_object* v___x_493_; 
v_xs_487_ = lean_ensure_exclusive_array(v_source_483_);
v_es_488_ = lean_array_fget_borrowed(v_xs_487_, v_i_482_);
v___x_489_ = lean_box(0);
v_source_490_ = lean_array_fset_exclusive_no_dec(v_xs_487_, v_i_482_, v___x_489_);
v_target_491_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16_spec__22___redArg(v_target_484_, v_es_488_);
v___x_492_ = lean_unsigned_to_nat(1u);
v___x_493_ = lean_nat_add(v_i_482_, v___x_492_);
lean_dec(v_i_482_);
v_i_482_ = v___x_493_;
v_source_483_ = v_source_490_;
v_target_484_ = v_target_491_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4___redArg(lean_object* v_data_495_){
_start:
{
lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v_nbuckets_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; 
v___x_496_ = lean_array_get_size(v_data_495_);
v___x_497_ = lean_unsigned_to_nat(2u);
v_nbuckets_498_ = lean_nat_mul(v___x_496_, v___x_497_);
v___x_499_ = lean_unsigned_to_nat(0u);
v___x_500_ = lean_box(0);
v___x_501_ = lean_mk_array(v_nbuckets_498_, v___x_500_);
v___x_502_ = lean_array_propagate_mark(v_data_495_, v___x_501_);
v___x_503_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16___redArg(v___x_499_, v_data_495_, v___x_502_);
return v___x_503_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__5___redArg(lean_object* v_a_504_, lean_object* v_b_505_, lean_object* v_x_506_){
_start:
{
if (!lean_is_scalar(v_x_506_))
{
lean_object* v_key_507_; lean_object* v_value_508_; lean_object* v_tail_509_; lean_object* v___x_511_; uint8_t v_isShared_512_; uint8_t v_isSharedCheck_521_; 
v_key_507_ = lean_ctor_get(v_x_506_, 0);
v_value_508_ = lean_ctor_get(v_x_506_, 1);
v_tail_509_ = lean_ctor_get(v_x_506_, 2);
v_isSharedCheck_521_ = !lean_is_exclusive(v_x_506_);
if (v_isSharedCheck_521_ == 0)
{
v___x_511_ = v_x_506_;
v_isShared_512_ = v_isSharedCheck_521_;
goto v_resetjp_510_;
}
else
{
lean_inc(v_tail_509_);
lean_inc(v_value_508_);
lean_inc(v_key_507_);
lean_dec(v_x_506_);
v___x_511_ = lean_box(0);
v_isShared_512_ = v_isSharedCheck_521_;
goto v_resetjp_510_;
}
v_resetjp_510_:
{
uint8_t v___x_513_; 
v___x_513_ = l_Lean_ExprStructEq_beq(v_key_507_, v_a_504_);
if (v___x_513_ == 0)
{
lean_object* v___x_514_; lean_object* v___x_516_; 
v___x_514_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__5___redArg(v_a_504_, v_b_505_, v_tail_509_);
if (v_isShared_512_ == 0)
{
lean_ctor_set(v___x_511_, 2, v___x_514_);
v___x_516_ = v___x_511_;
goto v_reusejp_515_;
}
else
{
lean_object* v_reuseFailAlloc_517_; 
v_reuseFailAlloc_517_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_517_, 0, v_key_507_);
lean_ctor_set(v_reuseFailAlloc_517_, 1, v_value_508_);
lean_ctor_set(v_reuseFailAlloc_517_, 2, v___x_514_);
v___x_516_ = v_reuseFailAlloc_517_;
goto v_reusejp_515_;
}
v_reusejp_515_:
{
return v___x_516_;
}
}
else
{
lean_object* v___x_519_; 
lean_dec(v_value_508_);
lean_dec(v_key_507_);
if (v_isShared_512_ == 0)
{
lean_ctor_set(v___x_511_, 1, v_b_505_);
lean_ctor_set(v___x_511_, 0, v_a_504_);
v___x_519_ = v___x_511_;
goto v_reusejp_518_;
}
else
{
lean_object* v_reuseFailAlloc_520_; 
v_reuseFailAlloc_520_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_520_, 0, v_a_504_);
lean_ctor_set(v_reuseFailAlloc_520_, 1, v_b_505_);
lean_ctor_set(v_reuseFailAlloc_520_, 2, v_tail_509_);
v___x_519_ = v_reuseFailAlloc_520_;
goto v_reusejp_518_;
}
v_reusejp_518_:
{
return v___x_519_;
}
}
}
}
else
{
lean_dec(v_b_505_);
lean_dec_ref(v_a_504_);
return v_x_506_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3___redArg(lean_object* v_a_522_, lean_object* v_x_523_){
_start:
{
if (!lean_is_scalar(v_x_523_))
{
lean_object* v_key_525_; lean_object* v_tail_526_; uint8_t v___x_527_; 
v_key_525_ = lean_ctor_get(v_x_523_, 0);
v_tail_526_ = lean_ctor_get(v_x_523_, 2);
v___x_527_ = l_Lean_ExprStructEq_beq(v_key_525_, v_a_522_);
if (v___x_527_ == 0)
{
v_x_523_ = v_tail_526_;
goto _start;
}
else
{
return v___x_527_;
}
}
else
{
uint8_t v___x_524_; 
v___x_524_ = 0;
return v___x_524_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3___redArg___boxed(lean_object* v_a_529_, lean_object* v_x_530_){
_start:
{
uint8_t v_res_531_; lean_object* v_r_532_; 
v_res_531_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3___redArg(v_a_529_, v_x_530_);
lean_dec(v_x_530_);
lean_dec_ref(v_a_529_);
v_r_532_ = lean_box(v_res_531_);
return v_r_532_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1___redArg(lean_object* v_m_533_, lean_object* v_a_534_, lean_object* v_b_535_){
_start:
{
lean_object* v_size_536_; lean_object* v_buckets_537_; lean_object* v___x_539_; uint8_t v_isShared_540_; uint8_t v_isSharedCheck_580_; 
v_size_536_ = lean_ctor_get(v_m_533_, 0);
v_buckets_537_ = lean_ctor_get(v_m_533_, 1);
v_isSharedCheck_580_ = !lean_is_exclusive(v_m_533_);
if (v_isSharedCheck_580_ == 0)
{
v___x_539_ = v_m_533_;
v_isShared_540_ = v_isSharedCheck_580_;
goto v_resetjp_538_;
}
else
{
lean_inc(v_buckets_537_);
lean_inc(v_size_536_);
lean_dec(v_m_533_);
v___x_539_ = lean_box(0);
v_isShared_540_ = v_isSharedCheck_580_;
goto v_resetjp_538_;
}
v_resetjp_538_:
{
lean_object* v___x_541_; uint64_t v___x_542_; uint64_t v___x_543_; uint64_t v___x_544_; uint64_t v_fold_545_; uint64_t v___x_546_; uint64_t v___x_547_; uint64_t v___x_548_; size_t v___x_549_; size_t v___x_550_; size_t v___x_551_; size_t v___x_552_; size_t v___x_553_; lean_object* v_bkt_554_; uint8_t v___x_555_; 
v___x_541_ = lean_array_get_size(v_buckets_537_);
v___x_542_ = l_Lean_ExprStructEq_hash(v_a_534_);
v___x_543_ = 32ULL;
v___x_544_ = lean_uint64_shift_right(v___x_542_, v___x_543_);
v_fold_545_ = lean_uint64_xor(v___x_542_, v___x_544_);
v___x_546_ = 16ULL;
v___x_547_ = lean_uint64_shift_right(v_fold_545_, v___x_546_);
v___x_548_ = lean_uint64_xor(v_fold_545_, v___x_547_);
v___x_549_ = lean_uint64_to_usize(v___x_548_);
v___x_550_ = lean_usize_of_nat(v___x_541_);
v___x_551_ = ((size_t)1ULL);
v___x_552_ = lean_usize_sub(v___x_550_, v___x_551_);
v___x_553_ = lean_usize_land(v___x_549_, v___x_552_);
v_bkt_554_ = lean_array_uget_borrowed(v_buckets_537_, v___x_553_);
v___x_555_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3___redArg(v_a_534_, v_bkt_554_);
if (v___x_555_ == 0)
{
lean_object* v___x_556_; lean_object* v_size_x27_557_; lean_object* v___x_558_; lean_object* v_buckets_x27_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; uint8_t v___x_565_; 
v___x_556_ = lean_unsigned_to_nat(1u);
v_size_x27_557_ = lean_nat_add(v_size_536_, v___x_556_);
lean_dec(v_size_536_);
lean_inc(v_bkt_554_);
v___x_558_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_558_, 0, v_a_534_);
lean_ctor_set(v___x_558_, 1, v_b_535_);
lean_ctor_set(v___x_558_, 2, v_bkt_554_);
v_buckets_x27_559_ = lean_array_uset(v_buckets_537_, v___x_553_, v___x_558_);
v___x_560_ = lean_unsigned_to_nat(4u);
v___x_561_ = lean_nat_mul(v_size_x27_557_, v___x_560_);
v___x_562_ = lean_unsigned_to_nat(3u);
v___x_563_ = lean_nat_div(v___x_561_, v___x_562_);
lean_dec(v___x_561_);
v___x_564_ = lean_array_get_size(v_buckets_x27_559_);
v___x_565_ = lean_nat_dec_le(v___x_563_, v___x_564_);
lean_dec(v___x_563_);
if (v___x_565_ == 0)
{
lean_object* v_val_566_; lean_object* v___x_568_; 
v_val_566_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4___redArg(v_buckets_x27_559_);
if (v_isShared_540_ == 0)
{
lean_ctor_set(v___x_539_, 1, v_val_566_);
lean_ctor_set(v___x_539_, 0, v_size_x27_557_);
v___x_568_ = v___x_539_;
goto v_reusejp_567_;
}
else
{
lean_object* v_reuseFailAlloc_569_; 
v_reuseFailAlloc_569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_569_, 0, v_size_x27_557_);
lean_ctor_set(v_reuseFailAlloc_569_, 1, v_val_566_);
v___x_568_ = v_reuseFailAlloc_569_;
goto v_reusejp_567_;
}
v_reusejp_567_:
{
return v___x_568_;
}
}
else
{
lean_object* v___x_571_; 
if (v_isShared_540_ == 0)
{
lean_ctor_set(v___x_539_, 1, v_buckets_x27_559_);
lean_ctor_set(v___x_539_, 0, v_size_x27_557_);
v___x_571_ = v___x_539_;
goto v_reusejp_570_;
}
else
{
lean_object* v_reuseFailAlloc_572_; 
v_reuseFailAlloc_572_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_572_, 0, v_size_x27_557_);
lean_ctor_set(v_reuseFailAlloc_572_, 1, v_buckets_x27_559_);
v___x_571_ = v_reuseFailAlloc_572_;
goto v_reusejp_570_;
}
v_reusejp_570_:
{
return v___x_571_;
}
}
}
else
{
lean_object* v___x_573_; lean_object* v_buckets_x27_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_578_; 
lean_inc(v_bkt_554_);
v___x_573_ = lean_box(0);
v_buckets_x27_574_ = lean_array_uset(v_buckets_537_, v___x_553_, v___x_573_);
v___x_575_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__5___redArg(v_a_534_, v_b_535_, v_bkt_554_);
v___x_576_ = lean_array_uset(v_buckets_x27_574_, v___x_553_, v___x_575_);
if (v_isShared_540_ == 0)
{
lean_ctor_set(v___x_539_, 1, v___x_576_);
v___x_578_ = v___x_539_;
goto v_reusejp_577_;
}
else
{
lean_object* v_reuseFailAlloc_579_; 
v_reuseFailAlloc_579_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_579_, 0, v_size_536_);
lean_ctor_set(v_reuseFailAlloc_579_, 1, v___x_576_);
v___x_578_ = v_reuseFailAlloc_579_;
goto v_reusejp_577_;
}
v_reusejp_577_:
{
return v___x_578_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1___redArg(lean_object* v_a_581_, lean_object* v_x_582_){
_start:
{
if (!lean_is_scalar(v_x_582_))
{
lean_object* v_key_584_; lean_object* v_value_585_; lean_object* v_tail_586_; uint8_t v___x_587_; 
v_key_584_ = lean_ctor_get(v_x_582_, 0);
v_value_585_ = lean_ctor_get(v_x_582_, 1);
v_tail_586_ = lean_ctor_get(v_x_582_, 2);
v___x_587_ = l_Lean_ExprStructEq_beq(v_key_584_, v_a_581_);
if (v___x_587_ == 0)
{
v_x_582_ = v_tail_586_;
goto _start;
}
else
{
lean_object* v___x_589_; 
lean_inc(v_value_585_);
v___x_589_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_589_, 0, v_value_585_);
return v___x_589_;
}
}
else
{
lean_object* v___x_583_; 
v___x_583_ = lean_box(0);
return v___x_583_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1___redArg___boxed(lean_object* v_a_590_, lean_object* v_x_591_){
_start:
{
lean_object* v_res_592_; 
v_res_592_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1___redArg(v_a_590_, v_x_591_);
lean_dec(v_x_591_);
lean_dec_ref(v_a_590_);
return v_res_592_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0___redArg(lean_object* v_m_593_, lean_object* v_a_594_){
_start:
{
lean_object* v_buckets_595_; lean_object* v___x_596_; uint64_t v___x_597_; uint64_t v___x_598_; uint64_t v___x_599_; uint64_t v_fold_600_; uint64_t v___x_601_; uint64_t v___x_602_; uint64_t v___x_603_; size_t v___x_604_; size_t v___x_605_; size_t v___x_606_; size_t v___x_607_; size_t v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; 
v_buckets_595_ = lean_ctor_get(v_m_593_, 1);
v___x_596_ = lean_array_get_size(v_buckets_595_);
v___x_597_ = l_Lean_ExprStructEq_hash(v_a_594_);
v___x_598_ = 32ULL;
v___x_599_ = lean_uint64_shift_right(v___x_597_, v___x_598_);
v_fold_600_ = lean_uint64_xor(v___x_597_, v___x_599_);
v___x_601_ = 16ULL;
v___x_602_ = lean_uint64_shift_right(v_fold_600_, v___x_601_);
v___x_603_ = lean_uint64_xor(v_fold_600_, v___x_602_);
v___x_604_ = lean_uint64_to_usize(v___x_603_);
v___x_605_ = lean_usize_of_nat(v___x_596_);
v___x_606_ = ((size_t)1ULL);
v___x_607_ = lean_usize_sub(v___x_605_, v___x_606_);
v___x_608_ = lean_usize_land(v___x_604_, v___x_607_);
v___x_609_ = lean_array_uget_borrowed(v_buckets_595_, v___x_608_);
v___x_610_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1___redArg(v_a_594_, v___x_609_);
return v___x_610_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0___redArg___boxed(lean_object* v_m_611_, lean_object* v_a_612_){
_start:
{
lean_object* v_res_613_; 
v_res_613_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0___redArg(v_m_611_, v_a_612_);
lean_dec_ref(v_a_612_);
lean_dec_ref(v_m_611_);
return v_res_613_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___redArg(lean_object* v_xs_614_, lean_object* v_ys_615_, lean_object* v_x_616_){
_start:
{
lean_object* v_zero_617_; uint8_t v_isZero_618_; 
v_zero_617_ = lean_unsigned_to_nat(0u);
v_isZero_618_ = lean_nat_dec_eq(v_x_616_, v_zero_617_);
if (v_isZero_618_ == 1)
{
lean_dec(v_x_616_);
return v_isZero_618_;
}
else
{
lean_object* v_one_619_; lean_object* v_n_620_; lean_object* v___x_621_; lean_object* v___x_622_; uint8_t v___x_623_; 
v_one_619_ = lean_unsigned_to_nat(1u);
v_n_620_ = lean_nat_sub(v_x_616_, v_one_619_);
lean_dec(v_x_616_);
v___x_621_ = lean_array_fget_borrowed(v_xs_614_, v_n_620_);
v___x_622_ = lean_array_fget_borrowed(v_ys_615_, v_n_620_);
v___x_623_ = lean_expr_eqv(v___x_621_, v___x_622_);
if (v___x_623_ == 0)
{
lean_dec(v_n_620_);
return v___x_623_;
}
else
{
v_x_616_ = v_n_620_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___redArg___boxed(lean_object* v_xs_625_, lean_object* v_ys_626_, lean_object* v_x_627_){
_start:
{
uint8_t v_res_628_; lean_object* v_r_629_; 
v_res_628_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___redArg(v_xs_625_, v_ys_626_, v_x_627_);
lean_dec_ref(v_ys_626_);
lean_dec_ref(v_xs_625_);
v_r_629_ = lean_box(v_res_628_);
return v_r_629_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__8(lean_object* v_as_630_, size_t v_i_631_, size_t v_stop_632_){
_start:
{
uint8_t v___x_633_; 
v___x_633_ = lean_usize_dec_eq(v_i_631_, v_stop_632_);
if (v___x_633_ == 0)
{
lean_object* v___x_634_; uint8_t v___x_635_; 
v___x_634_ = lean_array_uget_borrowed(v_as_630_, v_i_631_);
v___x_635_ = l_Lean_Meta_Simp_Guarded_couldBeInstanceParam(v___x_634_);
if (v___x_635_ == 0)
{
size_t v___x_636_; size_t v___x_637_; 
v___x_636_ = ((size_t)1ULL);
v___x_637_ = lean_usize_add(v_i_631_, v___x_636_);
v_i_631_ = v___x_637_;
goto _start;
}
else
{
return v___x_635_;
}
}
else
{
uint8_t v___x_639_; 
v___x_639_ = 0;
return v___x_639_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__8___boxed(lean_object* v_as_640_, lean_object* v_i_641_, lean_object* v_stop_642_){
_start:
{
size_t v_i_boxed_643_; size_t v_stop_boxed_644_; uint8_t v_res_645_; lean_object* v_r_646_; 
v_i_boxed_643_ = lean_unbox_usize(v_i_641_);
lean_dec(v_i_641_);
v_stop_boxed_644_ = lean_unbox_usize(v_stop_642_);
lean_dec(v_stop_642_);
v_res_645_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__8(v_as_640_, v_i_boxed_643_, v_stop_boxed_644_);
lean_dec_ref(v_as_640_);
v_r_646_ = lean_box(v_res_645_);
return v_r_646_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp___lam__0(lean_object* v___x_647_, lean_object* v_infos_648_){
_start:
{
lean_object* v___x_649_; uint8_t v___x_650_; 
v___x_649_ = lean_array_get_size(v_infos_648_);
v___x_650_ = lean_nat_dec_lt(v___x_649_, v___x_647_);
if (v___x_650_ == 0)
{
lean_object* v___x_651_; uint8_t v___x_652_; 
v___x_651_ = lean_unsigned_to_nat(0u);
v___x_652_ = lean_nat_dec_lt(v___x_651_, v___x_649_);
if (v___x_652_ == 0)
{
return v___x_652_;
}
else
{
if (v___x_652_ == 0)
{
return v___x_652_;
}
else
{
size_t v___x_653_; size_t v___x_654_; uint8_t v___x_655_; 
v___x_653_ = ((size_t)0ULL);
v___x_654_ = lean_usize_of_nat(v___x_649_);
v___x_655_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__8(v_infos_648_, v___x_653_, v___x_654_);
return v___x_655_;
}
}
}
else
{
return v___x_650_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp___lam__0___boxed(lean_object* v___x_656_, lean_object* v_infos_657_){
_start:
{
uint8_t v_res_658_; lean_object* v_r_659_; 
v_res_658_ = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp___lam__0(v___x_656_, v_infos_657_);
lean_dec_ref(v_infos_657_);
lean_dec(v___x_656_);
v_r_659_ = lean_box(v_res_658_);
return v_r_659_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren_spec__5(lean_object* v_msg_660_){
_start:
{
lean_object* v___x_661_; lean_object* v___x_662_; 
v___x_661_ = l_Lean_instInhabitedExpr;
v___x_662_ = lean_panic_fn_borrowed(v___x_661_, v_msg_660_);
return v___x_662_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__3(void){
_start:
{
lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; 
v___x_666_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__2));
v___x_667_ = lean_unsigned_to_nat(27u);
v___x_668_ = lean_unsigned_to_nat(2085u);
v___x_669_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__1));
v___x_670_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__0));
v___x_671_ = l_mkPanicMessageWithDecl(v___x_670_, v___x_669_, v___x_668_, v___x_667_, v___x_666_);
return v___x_671_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0(lean_object* v_w_672_, lean_object* v_fvars_673_, lean_object* v_eInst_674_, lean_object* v_t_675_, lean_object* v_v_676_, lean_object* v___y_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_){
_start:
{
lean_object* v___y_683_; 
if (lean_ptr_tag(v_eInst_674_) == 8)
{
lean_object* v_declName_689_; lean_object* v_type_690_; lean_object* v_value_691_; lean_object* v_body_692_; uint8_t v_nondep_693_; lean_object* v___x_694_; size_t v___x_695_; size_t v___x_696_; uint8_t v___x_697_; 
v_declName_689_ = lean_ctor_get(v_eInst_674_, 0);
v_type_690_ = lean_ctor_get(v_eInst_674_, 1);
v_value_691_ = lean_ctor_get(v_eInst_674_, 2);
v_body_692_ = lean_ctor_get(v_eInst_674_, 3);
v_nondep_693_ = lean_ctor_get_uint8(v_eInst_674_, sizeof(void*)*4 + 8);
v___x_694_ = l_Lean_Expr_letBody_x21(v_eInst_674_);
v___x_695_ = lean_ptr_addr(v_type_690_);
v___x_696_ = lean_ptr_addr(v_t_675_);
v___x_697_ = lean_usize_dec_eq(v___x_695_, v___x_696_);
if (v___x_697_ == 0)
{
lean_object* v___x_698_; 
lean_inc(v_declName_689_);
lean_dec_ref_known(v_eInst_674_, 4);
v___x_698_ = l_Lean_Expr_letE___override(v_declName_689_, v_t_675_, v_v_676_, v___x_694_, v_nondep_693_);
v___y_683_ = v___x_698_;
goto v___jp_682_;
}
else
{
size_t v___x_699_; size_t v___x_700_; uint8_t v___x_701_; 
v___x_699_ = lean_ptr_addr(v_value_691_);
v___x_700_ = lean_ptr_addr(v_v_676_);
v___x_701_ = lean_usize_dec_eq(v___x_699_, v___x_700_);
if (v___x_701_ == 0)
{
lean_object* v___x_702_; 
lean_inc(v_declName_689_);
lean_dec_ref_known(v_eInst_674_, 4);
v___x_702_ = l_Lean_Expr_letE___override(v_declName_689_, v_t_675_, v_v_676_, v___x_694_, v_nondep_693_);
v___y_683_ = v___x_702_;
goto v___jp_682_;
}
else
{
size_t v___x_703_; size_t v___x_704_; uint8_t v___x_705_; 
v___x_703_ = lean_ptr_addr(v_body_692_);
v___x_704_ = lean_ptr_addr(v___x_694_);
v___x_705_ = lean_usize_dec_eq(v___x_703_, v___x_704_);
if (v___x_705_ == 0)
{
lean_object* v___x_706_; 
lean_inc(v_declName_689_);
lean_dec_ref_known(v_eInst_674_, 4);
v___x_706_ = l_Lean_Expr_letE___override(v_declName_689_, v_t_675_, v_v_676_, v___x_694_, v_nondep_693_);
v___y_683_ = v___x_706_;
goto v___jp_682_;
}
else
{
lean_dec_ref(v___x_694_);
lean_dec_ref(v_v_676_);
lean_dec_ref(v_t_675_);
v___y_683_ = v_eInst_674_;
goto v___jp_682_;
}
}
}
}
else
{
lean_object* v___x_707_; lean_object* v___x_708_; 
lean_dec_ref(v_v_676_);
lean_dec_ref(v_t_675_);
lean_dec_ref(v_eInst_674_);
v___x_707_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__3, &l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__3);
v___x_708_ = l_panic___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren_spec__5(v___x_707_);
v___y_683_ = v___x_708_;
goto v___jp_682_;
}
v___jp_682_:
{
uint8_t v_usedLetOnly_684_; uint8_t v___x_685_; uint8_t v___x_686_; 
v_usedLetOnly_684_ = lean_ctor_get_uint8(v_w_672_, sizeof(void*)*2);
v___x_685_ = 0;
v___x_686_ = 1;
return l_Lean_Meta_mkLetFVars(v_fvars_673_, v___y_683_, v_usedLetOnly_684_, v___x_685_, v___x_686_, v___y_677_, v___y_678_, v___y_679_, v___y_680_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___boxed(lean_object* v_w_709_, lean_object* v_fvars_710_, lean_object* v_eInst_711_, lean_object* v_t_712_, lean_object* v_v_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_, lean_object* v___y_718_){
_start:
{
lean_object* v_res_719_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0(v_w_709_, v_fvars_710_, v_eInst_711_, v_t_712_, v_v_713_, v___y_714_, v___y_715_, v___y_716_, v___y_717_);
v_res_719_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_719_, 0, _res.v0);
}
lean_dec(v___y_717_);
lean_dec_ref(v___y_716_);
lean_dec(v___y_715_);
lean_dec_ref(v___y_714_);
lean_dec_ref(v_fvars_710_);
lean_dec_ref(v_w_709_);
return v_res_719_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__2(lean_object* v_rebuild_720_, lean_object* v_a_721_, lean_object* v_v_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_){
_start:
{
lean_object* v___x_728_; 
lean_inc(v___y_726_);
lean_inc_ref(v___y_725_);
lean_inc(v___y_724_);
lean_inc_ref(v___y_723_);
v___x_728_ = lean_apply_7(v_rebuild_720_, v_a_721_, v_v_722_, v___y_723_, v___y_724_, v___y_725_, v___y_726_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_728_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_728_);
lean_dec_ref(v___x_728_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__2___boxed(lean_object* v_rebuild_729_, lean_object* v_a_730_, lean_object* v_v_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_){
_start:
{
lean_object* v_res_737_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__2(v_rebuild_729_, v_a_730_, v_v_731_, v___y_732_, v___y_733_, v___y_734_, v___y_735_);
v_res_737_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_737_, 0, _res.v0);
}
lean_dec(v___y_735_);
lean_dec_ref(v___y_734_);
lean_dec(v___y_733_);
lean_dec_ref(v___y_732_);
return v_res_737_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__1(lean_object* v_rebuild_738_, lean_object* v_v_739_, lean_object* v_t_740_, lean_object* v___y_741_, lean_object* v___y_742_, lean_object* v___y_743_, lean_object* v___y_744_){
_start:
{
lean_object* v___x_746_; 
lean_inc(v___y_744_);
lean_inc_ref(v___y_743_);
lean_inc(v___y_742_);
lean_inc_ref(v___y_741_);
v___x_746_ = lean_apply_7(v_rebuild_738_, v_t_740_, v_v_739_, v___y_741_, v___y_742_, v___y_743_, v___y_744_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_746_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_746_);
lean_dec_ref(v___x_746_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__1___boxed(lean_object* v_rebuild_747_, lean_object* v_v_748_, lean_object* v_t_749_, lean_object* v___y_750_, lean_object* v___y_751_, lean_object* v___y_752_, lean_object* v___y_753_, lean_object* v___y_754_){
_start:
{
lean_object* v_res_755_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__1(v_rebuild_747_, v_v_748_, v_t_749_, v___y_750_, v___y_751_, v___y_752_, v___y_753_);
v_res_755_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_755_, 0, _res.v0);
}
lean_dec(v___y_753_);
lean_dec_ref(v___y_752_);
lean_dec(v___y_751_);
lean_dec_ref(v___y_750_);
return v_res_755_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__4(lean_object* v_w_756_, lean_object* v_fvars_757_, lean_object* v_b_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_, lean_object* v___y_762_){
_start:
{
uint8_t v_usedLetOnly_764_; uint8_t v___x_765_; uint8_t v___x_766_; 
v_usedLetOnly_764_ = lean_ctor_get_uint8(v_w_756_, sizeof(void*)*2);
v___x_765_ = 0;
v___x_766_ = 1;
return l_Lean_Meta_mkLetFVars(v_fvars_757_, v_b_758_, v_usedLetOnly_764_, v___x_765_, v___x_766_, v___y_759_, v___y_760_, v___y_761_, v___y_762_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__4___boxed(lean_object* v_w_769_, lean_object* v_fvars_770_, lean_object* v_b_771_, lean_object* v___y_772_, lean_object* v___y_773_, lean_object* v___y_774_, lean_object* v___y_775_, lean_object* v___y_776_){
_start:
{
lean_object* v_res_777_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__4(v_w_769_, v_fvars_770_, v_b_771_, v___y_772_, v___y_773_, v___y_774_, v___y_775_);
v_res_777_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_777_, 0, _res.v0);
}
lean_dec(v___y_775_);
lean_dec_ref(v___y_774_);
lean_dec(v___y_773_);
lean_dec_ref(v___y_772_);
lean_dec_ref(v_fvars_770_);
lean_dec_ref(v_w_769_);
return v_res_777_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg___lam__0(lean_object* v_k_778_, lean_object* v___y_779_, lean_object* v___y_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v_b_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_, lean_object* v___y_787_){
_start:
{
lean_object* v___x_789_; 
lean_inc(v___y_787_);
lean_inc_ref(v___y_786_);
lean_inc(v___y_785_);
lean_inc_ref(v___y_784_);
lean_inc(v___y_782_);
lean_inc_ref(v___y_781_);
lean_inc(v___y_780_);
lean_inc(v___y_779_);
v___x_789_ = lean_apply_10(v_k_778_, v_b_783_, v___y_779_, v___y_780_, v___y_781_, v___y_782_, v___y_784_, v___y_785_, v___y_786_, v___y_787_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_789_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_789_);
lean_dec_ref(v___x_789_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg___lam__0___boxed(lean_object* v_k_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_, lean_object* v_b_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_){
_start:
{
lean_object* v_res_801_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg___lam__0(v_k_790_, v___y_791_, v___y_792_, v___y_793_, v___y_794_, v_b_795_, v___y_796_, v___y_797_, v___y_798_, v___y_799_);
v_res_801_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_801_, 0, _res.v0);
}
lean_dec(v___y_799_);
lean_dec_ref(v___y_798_);
lean_dec(v___y_797_);
lean_dec_ref(v___y_796_);
lean_dec(v___y_794_);
lean_dec_ref(v___y_793_);
lean_dec(v___y_792_);
lean_dec(v___y_791_);
return v_res_801_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg(lean_object* v_name_802_, lean_object* v_type_803_, lean_object* v_val_804_, lean_object* v_k_805_, uint8_t v_nondep_806_, uint8_t v_kind_807_, lean_object* v___y_808_, lean_object* v___y_809_, lean_object* v___y_810_, lean_object* v___y_811_, lean_object* v___y_812_, lean_object* v___y_813_, lean_object* v___y_814_, lean_object* v___y_815_){
_start:
{
lean_object* v___f_817_; lean_object* v___y_818_; uint8_t v___y_819_; 
lean_inc(v___y_811_);
lean_inc_ref(v___y_810_);
lean_inc(v___y_809_);
lean_inc(v___y_808_);
v___f_817_ = lean_alloc_closure((void*)(l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg___lam__0___boxed), 11, 5);
lean_closure_set(v___f_817_, 0, v_k_805_);
lean_closure_set(v___f_817_, 1, v___y_808_);
lean_closure_set(v___f_817_, 2, v___y_809_);
lean_closure_set(v___f_817_, 3, v___y_810_);
lean_closure_set(v___f_817_, 4, v___y_811_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_802_, v_type_803_, v_val_804_, v___f_817_, v_nondep_806_, v_kind_807_, v___y_812_, v___y_813_, v___y_814_, v___y_815_);
v___y_818_ = _res.v0;
v___y_819_ = _res.v1;
}
if (v___y_819_ == 0)
{
struct lean_results_1 _res = {v___y_818_, v___y_819_};
return _res;
}
else
{
uint8_t v_tag_820_; 
v_tag_820_ = 1;
struct lean_results_1 _res = {v___y_818_, v_tag_820_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg___boxed(lean_object* v_name_821_, lean_object* v_type_822_, lean_object* v_val_823_, lean_object* v_k_824_, lean_object* v_nondep_825_, lean_object* v_kind_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_, lean_object* v___y_830_, lean_object* v___y_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_){
_start:
{
uint8_t v_nondep_boxed_836_; uint8_t v_kind_boxed_837_; lean_object* v_res_838_; 
v_nondep_boxed_836_ = lean_unbox(v_nondep_825_);
v_kind_boxed_837_ = lean_unbox(v_kind_826_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg(v_name_821_, v_type_822_, v_val_823_, v_k_824_, v_nondep_boxed_836_, v_kind_boxed_837_, v___y_827_, v___y_828_, v___y_829_, v___y_830_, v___y_831_, v___y_832_, v___y_833_, v___y_834_);
v_res_838_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_838_, 0, _res.v0);
}
lean_dec(v___y_834_);
lean_dec_ref(v___y_833_);
lean_dec(v___y_832_);
lean_dec_ref(v___y_831_);
lean_dec(v___y_830_);
lean_dec_ref(v___y_829_);
lean_dec(v___y_828_);
lean_dec(v___y_827_);
return v_res_838_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__0(lean_object* v_expr_839_, lean_object* v_data_840_, lean_object* v_e_841_, lean_object* v_b_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_, lean_object* v___y_846_){
_start:
{
size_t v___x_848_; size_t v___x_849_; uint8_t v___x_850_; 
v___x_848_ = lean_ptr_addr(v_expr_839_);
v___x_849_ = lean_ptr_addr(v_b_842_);
v___x_850_ = lean_usize_dec_eq(v___x_848_, v___x_849_);
if (v___x_850_ == 0)
{
lean_object* v___x_851_; uint8_t v_tag_852_; 
lean_dec_ref(v_e_841_);
v___x_851_ = l_Lean_Expr_mdata___override(v_data_840_, v_b_842_);
v_tag_852_ = 0;
struct lean_results_1 _res = {v___x_851_, v_tag_852_};
return _res;
}
else
{
uint8_t v_tag_853_; 
lean_dec_ref(v_b_842_);
lean_dec(v_data_840_);
v_tag_853_ = 0;
struct lean_results_1 _res = {v_e_841_, v_tag_853_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__0___boxed(lean_object* v_expr_854_, lean_object* v_data_855_, lean_object* v_e_856_, lean_object* v_b_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_){
_start:
{
lean_object* v_res_863_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__0(v_expr_854_, v_data_855_, v_e_856_, v_b_857_, v___y_858_, v___y_859_, v___y_860_, v___y_861_);
v_res_863_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_863_, 0, _res.v0);
}
lean_dec(v___y_861_);
lean_dec_ref(v___y_860_);
lean_dec(v___y_859_);
lean_dec_ref(v___y_858_);
lean_dec_ref(v_expr_854_);
return v_res_863_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__2(void){
_start:
{
lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; 
v___x_866_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__1));
v___x_867_ = lean_unsigned_to_nat(20u);
v___x_868_ = lean_unsigned_to_nat(2063u);
v___x_869_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__0));
v___x_870_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__0));
v___x_871_ = l_mkPanicMessageWithDecl(v___x_870_, v___x_869_, v___x_868_, v___x_867_, v___x_866_);
return v___x_871_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0(lean_object* v_fvars_872_, lean_object* v_eInst_873_, lean_object* v_d_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_, lean_object* v___y_878_){
_start:
{
lean_object* v___y_881_; 
if (lean_ptr_tag(v_eInst_873_) == 6)
{
lean_object* v_binderName_887_; lean_object* v_binderType_888_; lean_object* v_body_889_; uint8_t v_binderInfo_890_; lean_object* v___x_891_; size_t v___x_892_; size_t v___x_893_; uint8_t v___x_894_; 
v_binderName_887_ = lean_ctor_get(v_eInst_873_, 0);
v_binderType_888_ = lean_ctor_get(v_eInst_873_, 1);
v_body_889_ = lean_ctor_get(v_eInst_873_, 2);
v_binderInfo_890_ = lean_ctor_get_uint8(v_eInst_873_, sizeof(void*)*3 + 8);
v___x_891_ = l_Lean_Expr_bindingBody_x21(v_eInst_873_);
v___x_892_ = lean_ptr_addr(v_binderType_888_);
v___x_893_ = lean_ptr_addr(v_d_874_);
v___x_894_ = lean_usize_dec_eq(v___x_892_, v___x_893_);
if (v___x_894_ == 0)
{
lean_object* v___x_895_; 
lean_inc(v_binderName_887_);
lean_dec_ref_known(v_eInst_873_, 3);
v___x_895_ = l_Lean_Expr_lam___override(v_binderName_887_, v_d_874_, v___x_891_, v_binderInfo_890_);
v___y_881_ = v___x_895_;
goto v___jp_880_;
}
else
{
size_t v___x_896_; size_t v___x_897_; uint8_t v___x_898_; 
v___x_896_ = lean_ptr_addr(v_body_889_);
v___x_897_ = lean_ptr_addr(v___x_891_);
v___x_898_ = lean_usize_dec_eq(v___x_896_, v___x_897_);
if (v___x_898_ == 0)
{
lean_object* v___x_899_; 
lean_inc(v_binderName_887_);
lean_dec_ref_known(v_eInst_873_, 3);
v___x_899_ = l_Lean_Expr_lam___override(v_binderName_887_, v_d_874_, v___x_891_, v_binderInfo_890_);
v___y_881_ = v___x_899_;
goto v___jp_880_;
}
else
{
uint8_t v___x_900_; 
v___x_900_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_890_, v_binderInfo_890_);
if (v___x_900_ == 0)
{
lean_object* v___x_901_; 
lean_inc(v_binderName_887_);
lean_dec_ref_known(v_eInst_873_, 3);
v___x_901_ = l_Lean_Expr_lam___override(v_binderName_887_, v_d_874_, v___x_891_, v_binderInfo_890_);
v___y_881_ = v___x_901_;
goto v___jp_880_;
}
else
{
lean_dec_ref(v___x_891_);
lean_dec_ref(v_d_874_);
v___y_881_ = v_eInst_873_;
goto v___jp_880_;
}
}
}
}
else
{
lean_object* v___x_902_; lean_object* v___x_903_; 
lean_dec_ref(v_d_874_);
lean_dec_ref(v_eInst_873_);
v___x_902_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__2, &l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__2_once, _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___closed__2);
v___x_903_ = l_panic___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren_spec__5(v___x_902_);
v___y_881_ = v___x_903_;
goto v___jp_880_;
}
v___jp_880_:
{
uint8_t v___x_882_; uint8_t v___x_883_; uint8_t v___x_884_; 
v___x_882_ = 0;
v___x_883_ = 1;
v___x_884_ = 1;
return l_Lean_Meta_mkLambdaFVars(v_fvars_872_, v___y_881_, v___x_882_, v___x_883_, v___x_882_, v___x_883_, v___x_884_, v___y_875_, v___y_876_, v___y_877_, v___y_878_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___boxed(lean_object* v_fvars_904_, lean_object* v_eInst_905_, lean_object* v_d_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_){
_start:
{
lean_object* v_res_912_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0(v_fvars_904_, v_eInst_905_, v_d_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_);
v_res_912_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_912_, 0, _res.v0);
}
lean_dec(v___y_910_);
lean_dec_ref(v___y_909_);
lean_dec(v___y_908_);
lean_dec_ref(v___y_907_);
lean_dec_ref(v_fvars_904_);
return v_res_912_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17___redArg(lean_object* v_name_913_, uint8_t v_bi_914_, lean_object* v_type_915_, lean_object* v_k_916_, uint8_t v_kind_917_, lean_object* v___y_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_, lean_object* v___y_922_, lean_object* v___y_923_, lean_object* v___y_924_, lean_object* v___y_925_){
_start:
{
lean_object* v___f_927_; lean_object* v___y_928_; uint8_t v___y_929_; 
lean_inc(v___y_921_);
lean_inc_ref(v___y_920_);
lean_inc(v___y_919_);
lean_inc(v___y_918_);
v___f_927_ = lean_alloc_closure((void*)(l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg___lam__0___boxed), 11, 5);
lean_closure_set(v___f_927_, 0, v_k_916_);
lean_closure_set(v___f_927_, 1, v___y_918_);
lean_closure_set(v___f_927_, 2, v___y_919_);
lean_closure_set(v___f_927_, 3, v___y_920_);
lean_closure_set(v___f_927_, 4, v___y_921_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_913_, v_bi_914_, v_type_915_, v___f_927_, v_kind_917_, v___y_922_, v___y_923_, v___y_924_, v___y_925_);
v___y_928_ = _res.v0;
v___y_929_ = _res.v1;
}
if (v___y_929_ == 0)
{
struct lean_results_1 _res = {v___y_928_, v___y_929_};
return _res;
}
else
{
uint8_t v_tag_930_; 
v_tag_930_ = 1;
struct lean_results_1 _res = {v___y_928_, v_tag_930_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17___redArg___boxed(lean_object* v_name_931_, lean_object* v_bi_932_, lean_object* v_type_933_, lean_object* v_k_934_, lean_object* v_kind_935_, lean_object* v___y_936_, lean_object* v___y_937_, lean_object* v___y_938_, lean_object* v___y_939_, lean_object* v___y_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_){
_start:
{
uint8_t v_bi_boxed_945_; uint8_t v_kind_boxed_946_; lean_object* v_res_947_; 
v_bi_boxed_945_ = lean_unbox(v_bi_932_);
v_kind_boxed_946_ = lean_unbox(v_kind_935_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17___redArg(v_name_931_, v_bi_boxed_945_, v_type_933_, v_k_934_, v_kind_boxed_946_, v___y_936_, v___y_937_, v___y_938_, v___y_939_, v___y_940_, v___y_941_, v___y_942_, v___y_943_);
v_res_947_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_947_, 0, _res.v0);
}
lean_dec(v___y_943_);
lean_dec_ref(v___y_942_);
lean_dec(v___y_941_);
lean_dec_ref(v___y_940_);
lean_dec(v___y_939_);
lean_dec_ref(v___y_938_);
lean_dec(v___y_937_);
lean_dec(v___y_936_);
return v_res_947_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__2(lean_object* v_w_948_, lean_object* v_fvars_949_, lean_object* v_b_950_, lean_object* v___y_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_){
_start:
{
uint8_t v_usedLetOnly_956_; uint8_t v___x_957_; uint8_t v___x_958_; uint8_t v___x_959_; 
v_usedLetOnly_956_ = lean_ctor_get_uint8(v_w_948_, sizeof(void*)*2);
v___x_957_ = 0;
v___x_958_ = 1;
v___x_959_ = 1;
return l_Lean_Meta_mkLambdaFVars(v_fvars_949_, v_b_950_, v___x_957_, v_usedLetOnly_956_, v___x_957_, v___x_958_, v___x_959_, v___y_951_, v___y_952_, v___y_953_, v___y_954_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__2___boxed(lean_object* v_w_962_, lean_object* v_fvars_963_, lean_object* v_b_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_){
_start:
{
lean_object* v_res_970_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__2(v_w_962_, v_fvars_963_, v_b_964_, v___y_965_, v___y_966_, v___y_967_, v___y_968_);
v_res_970_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_970_, 0, _res.v0);
}
lean_dec(v___y_968_);
lean_dec_ref(v___y_967_);
lean_dec(v___y_966_);
lean_dec_ref(v___y_965_);
lean_dec_ref(v_fvars_963_);
lean_dec_ref(v_w_962_);
return v_res_970_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__1(lean_object* v_struct_971_, lean_object* v_typeName_972_, lean_object* v_idx_973_, lean_object* v_e_974_, lean_object* v_b_975_, lean_object* v___y_976_, lean_object* v___y_977_, lean_object* v___y_978_, lean_object* v___y_979_){
_start:
{
size_t v___x_981_; size_t v___x_982_; uint8_t v___x_983_; 
v___x_981_ = lean_ptr_addr(v_struct_971_);
v___x_982_ = lean_ptr_addr(v_b_975_);
v___x_983_ = lean_usize_dec_eq(v___x_981_, v___x_982_);
if (v___x_983_ == 0)
{
lean_object* v___x_984_; uint8_t v_tag_985_; 
lean_dec_ref(v_e_974_);
v___x_984_ = l_Lean_Expr_proj___override(v_typeName_972_, v_idx_973_, v_b_975_);
v_tag_985_ = 0;
struct lean_results_1 _res = {v___x_984_, v_tag_985_};
return _res;
}
else
{
uint8_t v_tag_986_; 
lean_dec_ref(v_b_975_);
lean_dec(v_idx_973_);
lean_dec(v_typeName_972_);
v_tag_986_ = 0;
struct lean_results_1 _res = {v_e_974_, v_tag_986_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__1___boxed(lean_object* v_struct_987_, lean_object* v_typeName_988_, lean_object* v_idx_989_, lean_object* v_e_990_, lean_object* v_b_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_){
_start:
{
lean_object* v_res_997_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__1(v_struct_987_, v_typeName_988_, v_idx_989_, v_e_990_, v_b_991_, v___y_992_, v___y_993_, v___y_994_, v___y_995_);
v_res_997_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_997_, 0, _res.v0);
}
lean_dec(v___y_995_);
lean_dec_ref(v___y_994_);
lean_dec(v___y_993_);
lean_dec_ref(v___y_992_);
lean_dec_ref(v_struct_987_);
return v_res_997_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__2(lean_object* v_w_998_, lean_object* v_fvars_999_, lean_object* v_b_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_){
_start:
{
uint8_t v_usedLetOnly_1006_; uint8_t v___x_1007_; uint8_t v___x_1008_; uint8_t v___x_1009_; 
v_usedLetOnly_1006_ = lean_ctor_get_uint8(v_w_998_, sizeof(void*)*2);
v___x_1007_ = 0;
v___x_1008_ = 1;
v___x_1009_ = 1;
return l_Lean_Meta_mkForallFVars(v_fvars_999_, v_b_1000_, v___x_1007_, v_usedLetOnly_1006_, v___x_1008_, v___x_1009_, v___y_1001_, v___y_1002_, v___y_1003_, v___y_1004_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__2___boxed(lean_object* v_w_1012_, lean_object* v_fvars_1013_, lean_object* v_b_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_){
_start:
{
lean_object* v_res_1020_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__2(v_w_1012_, v_fvars_1013_, v_b_1014_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_);
v_res_1020_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1020_, 0, _res.v0);
}
lean_dec(v___y_1018_);
lean_dec_ref(v___y_1017_);
lean_dec(v___y_1016_);
lean_dec_ref(v___y_1015_);
lean_dec_ref(v_fvars_1013_);
lean_dec_ref(v_w_1012_);
return v_res_1020_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__2(void){
_start:
{
lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; 
v___x_1023_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__1));
v___x_1024_ = lean_unsigned_to_nat(24u);
v___x_1025_ = lean_unsigned_to_nat(2043u);
v___x_1026_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__0));
v___x_1027_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___closed__0));
v___x_1028_ = l_mkPanicMessageWithDecl(v___x_1027_, v___x_1026_, v___x_1025_, v___x_1024_, v___x_1023_);
return v___x_1028_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0(lean_object* v_fvars_1029_, lean_object* v_eInst_1030_, lean_object* v_d_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_){
_start:
{
lean_object* v___y_1038_; 
if (lean_ptr_tag(v_eInst_1030_) == 7)
{
lean_object* v_binderName_1044_; lean_object* v_binderType_1045_; lean_object* v_body_1046_; uint8_t v_binderInfo_1047_; lean_object* v___x_1048_; size_t v___x_1049_; size_t v___x_1050_; uint8_t v___x_1051_; 
v_binderName_1044_ = lean_ctor_get(v_eInst_1030_, 0);
v_binderType_1045_ = lean_ctor_get(v_eInst_1030_, 1);
v_body_1046_ = lean_ctor_get(v_eInst_1030_, 2);
v_binderInfo_1047_ = lean_ctor_get_uint8(v_eInst_1030_, sizeof(void*)*3 + 8);
v___x_1048_ = l_Lean_Expr_bindingBody_x21(v_eInst_1030_);
v___x_1049_ = lean_ptr_addr(v_binderType_1045_);
v___x_1050_ = lean_ptr_addr(v_d_1031_);
v___x_1051_ = lean_usize_dec_eq(v___x_1049_, v___x_1050_);
if (v___x_1051_ == 0)
{
lean_object* v___x_1052_; 
lean_inc(v_binderName_1044_);
lean_dec_ref_known(v_eInst_1030_, 3);
v___x_1052_ = l_Lean_Expr_forallE___override(v_binderName_1044_, v_d_1031_, v___x_1048_, v_binderInfo_1047_);
v___y_1038_ = v___x_1052_;
goto v___jp_1037_;
}
else
{
size_t v___x_1053_; size_t v___x_1054_; uint8_t v___x_1055_; 
v___x_1053_ = lean_ptr_addr(v_body_1046_);
v___x_1054_ = lean_ptr_addr(v___x_1048_);
v___x_1055_ = lean_usize_dec_eq(v___x_1053_, v___x_1054_);
if (v___x_1055_ == 0)
{
lean_object* v___x_1056_; 
lean_inc(v_binderName_1044_);
lean_dec_ref_known(v_eInst_1030_, 3);
v___x_1056_ = l_Lean_Expr_forallE___override(v_binderName_1044_, v_d_1031_, v___x_1048_, v_binderInfo_1047_);
v___y_1038_ = v___x_1056_;
goto v___jp_1037_;
}
else
{
uint8_t v___x_1057_; 
v___x_1057_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1047_, v_binderInfo_1047_);
if (v___x_1057_ == 0)
{
lean_object* v___x_1058_; 
lean_inc(v_binderName_1044_);
lean_dec_ref_known(v_eInst_1030_, 3);
v___x_1058_ = l_Lean_Expr_forallE___override(v_binderName_1044_, v_d_1031_, v___x_1048_, v_binderInfo_1047_);
v___y_1038_ = v___x_1058_;
goto v___jp_1037_;
}
else
{
lean_dec_ref(v___x_1048_);
lean_dec_ref(v_d_1031_);
v___y_1038_ = v_eInst_1030_;
goto v___jp_1037_;
}
}
}
}
else
{
lean_object* v___x_1059_; lean_object* v___x_1060_; 
lean_dec_ref(v_d_1031_);
lean_dec_ref(v_eInst_1030_);
v___x_1059_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__2, &l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__2_once, _init_l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___closed__2);
v___x_1060_ = l_panic___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren_spec__5(v___x_1059_);
v___y_1038_ = v___x_1060_;
goto v___jp_1037_;
}
v___jp_1037_:
{
uint8_t v___x_1039_; uint8_t v___x_1040_; uint8_t v___x_1041_; 
v___x_1039_ = 0;
v___x_1040_ = 1;
v___x_1041_ = 1;
return l_Lean_Meta_mkForallFVars(v_fvars_1029_, v___y_1038_, v___x_1039_, v___x_1040_, v___x_1040_, v___x_1041_, v___y_1032_, v___y_1033_, v___y_1034_, v___y_1035_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___boxed(lean_object* v_fvars_1061_, lean_object* v_eInst_1062_, lean_object* v_d_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_){
_start:
{
lean_object* v_res_1069_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0(v_fvars_1061_, v_eInst_1062_, v_d_1063_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_);
v_res_1069_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1069_, 0, _res.v0);
}
lean_dec(v___y_1067_);
lean_dec_ref(v___y_1066_);
lean_dec(v___y_1065_);
lean_dec_ref(v___y_1064_);
lean_dec_ref(v_fvars_1061_);
return v_res_1069_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__3(void){
_start:
{
lean_object* v___x_1075_; lean_object* v___x_1076_; 
v___x_1075_ = l_Lean_maxRecDepthErrorMessage;
v___x_1076_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1076_, 0, v___x_1075_);
return v___x_1076_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__4(void){
_start:
{
lean_object* v___x_1077_; lean_object* v___x_1078_; 
v___x_1077_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__3);
v___x_1078_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1078_, 0, v___x_1077_);
return v___x_1078_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__5(void){
_start:
{
lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; 
v___x_1079_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__4);
v___x_1080_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__2));
v___x_1081_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1081_, 0, v___x_1080_);
lean_ctor_set(v___x_1081_, 1, v___x_1079_);
return v___x_1081_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg(lean_object* v_ref_1082_){
_start:
{
lean_object* v___x_1084_; lean_object* v___x_1085_; uint8_t v_tag_1086_; 
v___x_1084_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___closed__5);
v___x_1085_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1085_, 0, v_ref_1082_);
lean_ctor_set(v___x_1085_, 1, v___x_1084_);
v_tag_1086_ = 1;
struct lean_results_1 _res = {v___x_1085_, v_tag_1086_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg___boxed(lean_object* v_ref_1087_, lean_object* v___y_1088_){
_start:
{
lean_object* v_res_1089_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg(v_ref_1087_);
v_res_1089_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1089_, 0, _res.v0);
}
return v_res_1089_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__1___boxed(lean_object* v_fvars_1090_, lean_object* v_w_1091_, lean_object* v_guard_x3f_1092_, lean_object* v_body_1093_, lean_object* v___x_1094_, lean_object* v_x_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_){
_start:
{
lean_object* v_res_1105_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__1(v_fvars_1090_, v_w_1091_, v_guard_x3f_1092_, v_body_1093_, v___x_1094_, v_x_1095_, v___y_1096_, v___y_1097_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_);
v_res_1105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1105_, 0, _res.v0);
}
lean_dec(v___y_1103_);
lean_dec_ref(v___y_1102_);
lean_dec(v___y_1101_);
lean_dec_ref(v___y_1100_);
lean_dec(v___y_1099_);
lean_dec_ref(v___y_1098_);
lean_dec(v___y_1097_);
lean_dec(v___y_1096_);
lean_dec(v___x_1094_);
return v_res_1105_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___boxed(lean_object* v_w_1109_, lean_object* v_guard_x3f_1110_, lean_object* v_fvars_1111_, lean_object* v_e_1112_, lean_object* v_a_1113_, lean_object* v_a_1114_, lean_object* v_a_1115_, lean_object* v_a_1116_, lean_object* v_a_1117_, lean_object* v_a_1118_, lean_object* v_a_1119_, lean_object* v_a_1120_, lean_object* v_a_1121_){
_start:
{
lean_object* v_res_1122_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda(v_w_1109_, v_guard_x3f_1110_, v_fvars_1111_, v_e_1112_, v_a_1113_, v_a_1114_, v_a_1115_, v_a_1116_, v_a_1117_, v_a_1118_, v_a_1119_, v_a_1120_);
v_res_1122_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1122_, 0, _res.v0);
}
lean_dec(v_a_1120_);
lean_dec_ref(v_a_1119_);
lean_dec(v_a_1118_);
lean_dec_ref(v_a_1117_);
lean_dec(v_a_1116_);
lean_dec_ref(v_a_1115_);
lean_dec(v_a_1114_);
lean_dec(v_a_1113_);
return v_res_1122_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__1(lean_object* v_fvars_1123_, lean_object* v_w_1124_, lean_object* v_guard_x3f_1125_, lean_object* v_body_1126_, lean_object* v___x_1127_, lean_object* v_x_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_){
_start:
{
lean_object* v___x_1138_; lean_object* v___x_1139_; 
v___x_1138_ = lean_array_push(v_fvars_1123_, v_x_1128_);
v___x_1139_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___boxed), 13, 4);
lean_closure_set(v___x_1139_, 0, v_w_1124_);
lean_closure_set(v___x_1139_, 1, v_guard_x3f_1125_);
lean_closure_set(v___x_1139_, 2, v___x_1138_);
lean_closure_set(v___x_1139_, 3, v_body_1126_);
return l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg(v___x_1127_, v___x_1139_, v___y_1129_, v___y_1130_, v___y_1131_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__1___boxed(lean_object* v_fvars_1142_, lean_object* v_w_1143_, lean_object* v_guard_x3f_1144_, lean_object* v_body_1145_, lean_object* v___x_1146_, lean_object* v_x_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_){
_start:
{
lean_object* v_res_1157_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__1(v_fvars_1142_, v_w_1143_, v_guard_x3f_1144_, v_body_1145_, v___x_1146_, v_x_1147_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_, v___y_1152_, v___y_1153_, v___y_1154_, v___y_1155_);
v_res_1157_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1157_, 0, _res.v0);
}
lean_dec(v___y_1155_);
lean_dec_ref(v___y_1154_);
lean_dec(v___y_1153_);
lean_dec_ref(v___y_1152_);
lean_dec(v___y_1151_);
lean_dec_ref(v___y_1150_);
lean_dec(v___y_1149_);
lean_dec(v___y_1148_);
lean_dec(v___x_1146_);
return v_res_1157_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(lean_object* v_w_1158_, lean_object* v_guard_x3f_1159_, lean_object* v_e_1160_, lean_object* v_a_1161_, lean_object* v_a_1162_, lean_object* v_a_1163_, lean_object* v_a_1164_, lean_object* v_a_1165_, lean_object* v_a_1166_, lean_object* v_a_1167_, lean_object* v_a_1168_){
_start:
{
lean_object* v_post_1170_; lean_object* v___x_1171_; 
v_post_1170_ = lean_ctor_get(v_w_1158_, 1);
lean_inc_ref(v_post_1170_);
lean_inc(v_a_1168_);
lean_inc_ref(v_a_1167_);
lean_inc(v_a_1166_);
lean_inc_ref(v_a_1165_);
lean_inc(v_a_1164_);
lean_inc_ref(v_a_1163_);
lean_inc(v_a_1162_);
lean_inc_ref(v_e_1160_);
lean_inc(v_guard_x3f_1159_);
v___x_1171_ = lean_apply_10(v_post_1170_, v_guard_x3f_1159_, v_e_1160_, v_a_1162_, v_a_1163_, v_a_1164_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_, lean_box(0));
if (lean_ptr_tag(v___x_1171_) == 0)
{
lean_object* v_a_1172_; 
v_a_1172_ = lean_ctor_get(v___x_1171_, 0);
lean_inc(v_a_1172_);
lean_dec_ref_known(v___x_1171_, 1);
switch(lean_obj_tag(v_a_1172_))
{
case 0:
{
lean_object* v_e_1173_; uint8_t v_tag_1174_; 
lean_dec_ref(v_e_1160_);
lean_dec(v_guard_x3f_1159_);
lean_dec_ref(v_w_1158_);
v_e_1173_ = lean_ctor_get(v_a_1172_, 0);
lean_inc_ref(v_e_1173_);
lean_dec_ref_known(v_a_1172_, 1);
v_tag_1174_ = 0;
struct lean_results_1 _res = {v_e_1173_, v_tag_1174_};
return _res;
}
case 1:
{
lean_object* v_e_1175_; 
lean_dec_ref(v_e_1160_);
v_e_1175_ = lean_ctor_get(v_a_1172_, 0);
lean_inc_ref(v_e_1175_);
lean_dec_ref_known(v_a_1172_, 1);
return l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1158_, v_guard_x3f_1159_, v_e_1175_, v_a_1161_, v_a_1162_, v_a_1163_, v_a_1164_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_);
}
case 2:
{
lean_object* v_e_x3f_1178_; 
lean_dec(v_guard_x3f_1159_);
lean_dec_ref(v_w_1158_);
v_e_x3f_1178_ = lean_ctor_get(v_a_1172_, 0);
lean_inc(v_e_x3f_1178_);
lean_dec_ref_known(v_a_1172_, 1);
if (!lean_is_scalar(v_e_x3f_1178_))
{
lean_object* v_val_1180_; uint8_t v_tag_1181_; 
lean_dec_ref(v_e_1160_);
v_val_1180_ = lean_ctor_get(v_e_x3f_1178_, 0);
lean_inc(v_val_1180_);
lean_dec_ref_known(v_e_x3f_1178_, 1);
v_tag_1181_ = 0;
struct lean_results_1 _res = {v_val_1180_, v_tag_1181_};
return _res;
}
else
{
uint8_t v_tag_1179_; 
v_tag_1179_ = 0;
struct lean_results_1 _res = {v_e_1160_, v_tag_1179_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_a_1182_; uint8_t v_tag_1183_; 
lean_dec_ref(v_e_1160_);
lean_dec(v_guard_x3f_1159_);
lean_dec_ref(v_w_1158_);
v_a_1182_ = lean_ctor_get(v___x_1171_, 0);
lean_inc(v_a_1182_);
lean_dec_ref_known(v___x_1171_, 1);
v_tag_1183_ = 1;
struct lean_results_1 _res = {v_a_1182_, v_tag_1183_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda(lean_object* v_w_1184_, lean_object* v_guard_x3f_1185_, lean_object* v_fvars_1186_, lean_object* v_e_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_, lean_object* v_a_1194_, lean_object* v_a_1195_){
_start:
{
if (lean_ptr_tag(v_e_1187_) == 6)
{
lean_object* v_binderName_1197_; lean_object* v_binderType_1198_; lean_object* v_body_1199_; uint8_t v_binderInfo_1200_; lean_object* v_localInstances_1201_; lean_object* v_eInst_1202_; lean_object* v___f_1203_; lean_object* v_dGuard_x3f_1204_; lean_object* v___x_1205_; lean_object* v___f_1206_; lean_object* v___x_1207_; lean_object* v___y_1208_; uint8_t v___y_1209_; 
v_binderName_1197_ = lean_ctor_get(v_e_1187_, 0);
lean_inc(v_binderName_1197_);
v_binderType_1198_ = lean_ctor_get(v_e_1187_, 1);
lean_inc_ref(v_binderType_1198_);
v_body_1199_ = lean_ctor_get(v_e_1187_, 2);
lean_inc_ref(v_body_1199_);
v_binderInfo_1200_ = lean_ctor_get_uint8(v_e_1187_, sizeof(void*)*3 + 8);
v_localInstances_1201_ = lean_ctor_get(v_a_1192_, 3);
v_eInst_1202_ = lean_expr_instantiate_rev(v_e_1187_, v_fvars_1186_);
lean_dec_ref_known(v_e_1187_, 3);
lean_inc_ref_n(v_fvars_1186_, 2);
v___f_1203_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1203_, 0, v_fvars_1186_);
lean_closure_set(v___f_1203_, 1, v_eInst_1202_);
lean_inc(v_guard_x3f_1185_);
v_dGuard_x3f_1204_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_1185_, v___f_1203_);
v___x_1205_ = lean_array_get_size(v_localInstances_1201_);
lean_inc_ref(v_w_1184_);
v___f_1206_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__1___boxed), 15, 5);
lean_closure_set(v___f_1206_, 0, v_fvars_1186_);
lean_closure_set(v___f_1206_, 1, v_w_1184_);
lean_closure_set(v___f_1206_, 2, v_guard_x3f_1185_);
lean_closure_set(v___f_1206_, 3, v_body_1199_);
lean_closure_set(v___f_1206_, 4, v___x_1205_);
v___x_1207_ = lean_expr_instantiate_rev(v_binderType_1198_, v_fvars_1186_);
lean_dec_ref(v_fvars_1186_);
lean_dec_ref(v_binderType_1198_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1184_, v_dGuard_x3f_1204_, v___x_1207_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_);
v___y_1208_ = _res.v0;
v___y_1209_ = _res.v1;
}
if (v___y_1209_ == 0)
{
uint8_t v___x_1210_; 
v___x_1210_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17___redArg(v_binderName_1197_, v_binderInfo_1200_, v___y_1208_, v___f_1206_, v___x_1210_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_);
}
else
{
lean_dec_ref(v___f_1206_);
lean_dec(v_binderName_1197_);
struct lean_results_1 _res = {v___y_1208_, v___y_1209_};
return _res;
}
}
else
{
lean_object* v_rebuild_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v___y_1216_; uint8_t v___y_1217_; 
lean_inc_ref(v_fvars_1186_);
lean_inc_ref_n(v_w_1184_, 2);
v_rebuild_1213_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__2___boxed), 8, 2);
lean_closure_set(v_rebuild_1213_, 0, v_w_1184_);
lean_closure_set(v_rebuild_1213_, 1, v_fvars_1186_);
lean_inc(v_guard_x3f_1185_);
v___x_1214_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_1185_, v_rebuild_1213_);
v___x_1215_ = lean_expr_instantiate_rev(v_e_1187_, v_fvars_1186_);
lean_dec_ref(v_e_1187_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1184_, v___x_1214_, v___x_1215_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_);
v___y_1216_ = _res.v0;
v___y_1217_ = _res.v1;
}
if (v___y_1217_ == 0)
{
lean_object* v___y_1218_; uint8_t v___y_1219_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda___lam__2(v_w_1184_, v_fvars_1186_, v___y_1216_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_);
v___y_1218_ = _res.v0;
v___y_1219_ = _res.v1;
}
lean_dec_ref(v_fvars_1186_);
if (v___y_1219_ == 0)
{
return l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1184_, v_guard_x3f_1185_, v___y_1218_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_);
}
else
{
lean_dec(v_guard_x3f_1185_);
lean_dec_ref(v_w_1184_);
struct lean_results_1 _res = {v___y_1218_, v___y_1219_};
return _res;
}
}
else
{
lean_dec_ref(v_fvars_1186_);
lean_dec(v_guard_x3f_1185_);
lean_dec_ref(v_w_1184_);
struct lean_results_1 _res = {v___y_1216_, v___y_1217_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___boxed(lean_object* v_w_1222_, lean_object* v_guard_x3f_1223_, lean_object* v_fvars_1224_, lean_object* v_e_1225_, lean_object* v_a_1226_, lean_object* v_a_1227_, lean_object* v_a_1228_, lean_object* v_a_1229_, lean_object* v_a_1230_, lean_object* v_a_1231_, lean_object* v_a_1232_, lean_object* v_a_1233_, lean_object* v_a_1234_){
_start:
{
lean_object* v_res_1235_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet(v_w_1222_, v_guard_x3f_1223_, v_fvars_1224_, v_e_1225_, v_a_1226_, v_a_1227_, v_a_1228_, v_a_1229_, v_a_1230_, v_a_1231_, v_a_1232_, v_a_1233_);
v_res_1235_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1235_, 0, _res.v0);
}
lean_dec(v_a_1233_);
lean_dec_ref(v_a_1232_);
lean_dec(v_a_1231_);
lean_dec_ref(v_a_1230_);
lean_dec(v_a_1229_);
lean_dec_ref(v_a_1228_);
lean_dec(v_a_1227_);
lean_dec(v_a_1226_);
return v_res_1235_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__3(lean_object* v_fvars_1236_, lean_object* v_w_1237_, lean_object* v_guard_x3f_1238_, lean_object* v_body_1239_, lean_object* v___x_1240_, lean_object* v_x_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_){
_start:
{
lean_object* v___x_1251_; lean_object* v___x_1252_; 
v___x_1251_ = lean_array_push(v_fvars_1236_, v_x_1241_);
v___x_1252_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___boxed), 13, 4);
lean_closure_set(v___x_1252_, 0, v_w_1237_);
lean_closure_set(v___x_1252_, 1, v_guard_x3f_1238_);
lean_closure_set(v___x_1252_, 2, v___x_1251_);
lean_closure_set(v___x_1252_, 3, v_body_1239_);
return l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg(v___x_1240_, v___x_1252_, v___y_1242_, v___y_1243_, v___y_1244_, v___y_1245_, v___y_1246_, v___y_1247_, v___y_1248_, v___y_1249_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__3___boxed(lean_object* v_fvars_1255_, lean_object* v_w_1256_, lean_object* v_guard_x3f_1257_, lean_object* v_body_1258_, lean_object* v___x_1259_, lean_object* v_x_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_){
_start:
{
lean_object* v_res_1270_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__3(v_fvars_1255_, v_w_1256_, v_guard_x3f_1257_, v_body_1258_, v___x_1259_, v_x_1260_, v___y_1261_, v___y_1262_, v___y_1263_, v___y_1264_, v___y_1265_, v___y_1266_, v___y_1267_, v___y_1268_);
v_res_1270_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1270_, 0, _res.v0);
}
lean_dec(v___y_1268_);
lean_dec_ref(v___y_1267_);
lean_dec(v___y_1266_);
lean_dec_ref(v___y_1265_);
lean_dec(v___y_1264_);
lean_dec_ref(v___y_1263_);
lean_dec(v___y_1262_);
lean_dec(v___y_1261_);
lean_dec(v___x_1259_);
return v_res_1270_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet(lean_object* v_w_1271_, lean_object* v_guard_x3f_1272_, lean_object* v_fvars_1273_, lean_object* v_e_1274_, lean_object* v_a_1275_, lean_object* v_a_1276_, lean_object* v_a_1277_, lean_object* v_a_1278_, lean_object* v_a_1279_, lean_object* v_a_1280_, lean_object* v_a_1281_, lean_object* v_a_1282_){
_start:
{
if (lean_ptr_tag(v_e_1274_) == 8)
{
lean_object* v_declName_1284_; lean_object* v_type_1285_; lean_object* v_value_1286_; lean_object* v_body_1287_; uint8_t v_nondep_1288_; lean_object* v_eInst_1289_; lean_object* v_rebuild_1290_; lean_object* v_t_1291_; lean_object* v_v_1292_; lean_object* v___f_1293_; lean_object* v___x_1294_; lean_object* v___y_1295_; uint8_t v___y_1296_; 
v_declName_1284_ = lean_ctor_get(v_e_1274_, 0);
lean_inc(v_declName_1284_);
v_type_1285_ = lean_ctor_get(v_e_1274_, 1);
lean_inc_ref(v_type_1285_);
v_value_1286_ = lean_ctor_get(v_e_1274_, 2);
lean_inc_ref(v_value_1286_);
v_body_1287_ = lean_ctor_get(v_e_1274_, 3);
lean_inc_ref(v_body_1287_);
v_nondep_1288_ = lean_ctor_get_uint8(v_e_1274_, sizeof(void*)*4 + 8);
v_eInst_1289_ = lean_expr_instantiate_rev(v_e_1274_, v_fvars_1273_);
lean_dec_ref_known(v_e_1274_, 4);
lean_inc_ref(v_fvars_1273_);
lean_inc_ref_n(v_w_1271_, 2);
v_rebuild_1290_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__0___boxed), 10, 3);
lean_closure_set(v_rebuild_1290_, 0, v_w_1271_);
lean_closure_set(v_rebuild_1290_, 1, v_fvars_1273_);
lean_closure_set(v_rebuild_1290_, 2, v_eInst_1289_);
v_t_1291_ = lean_expr_instantiate_rev(v_type_1285_, v_fvars_1273_);
lean_dec_ref(v_type_1285_);
v_v_1292_ = lean_expr_instantiate_rev(v_value_1286_, v_fvars_1273_);
lean_dec_ref(v_value_1286_);
lean_inc_ref(v_v_1292_);
lean_inc_ref(v_rebuild_1290_);
v___f_1293_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__1___boxed), 8, 2);
lean_closure_set(v___f_1293_, 0, v_rebuild_1290_);
lean_closure_set(v___f_1293_, 1, v_v_1292_);
lean_inc(v_guard_x3f_1272_);
v___x_1294_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_1272_, v___f_1293_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1271_, v___x_1294_, v_t_1291_, v_a_1275_, v_a_1276_, v_a_1277_, v_a_1278_, v_a_1279_, v_a_1280_, v_a_1281_, v_a_1282_);
v___y_1295_ = _res.v0;
v___y_1296_ = _res.v1;
}
if (v___y_1296_ == 0)
{
lean_object* v___f_1297_; lean_object* v___x_1298_; lean_object* v___y_1299_; uint8_t v___y_1300_; 
lean_inc(v___y_1295_);
v___f_1297_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__2___boxed), 8, 2);
lean_closure_set(v___f_1297_, 0, v_rebuild_1290_);
lean_closure_set(v___f_1297_, 1, v___y_1295_);
lean_inc(v_guard_x3f_1272_);
v___x_1298_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_1272_, v___f_1297_);
lean_inc_ref(v_w_1271_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1271_, v___x_1298_, v_v_1292_, v_a_1275_, v_a_1276_, v_a_1277_, v_a_1278_, v_a_1279_, v_a_1280_, v_a_1281_, v_a_1282_);
v___y_1299_ = _res.v0;
v___y_1300_ = _res.v1;
}
if (v___y_1300_ == 0)
{
lean_object* v_localInstances_1301_; lean_object* v___x_1302_; lean_object* v___f_1303_; uint8_t v___x_1304_; 
v_localInstances_1301_ = lean_ctor_get(v_a_1279_, 3);
v___x_1302_ = lean_array_get_size(v_localInstances_1301_);
v___f_1303_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__3___boxed), 15, 5);
lean_closure_set(v___f_1303_, 0, v_fvars_1273_);
lean_closure_set(v___f_1303_, 1, v_w_1271_);
lean_closure_set(v___f_1303_, 2, v_guard_x3f_1272_);
lean_closure_set(v___f_1303_, 3, v_body_1287_);
lean_closure_set(v___f_1303_, 4, v___x_1302_);
v___x_1304_ = 0;
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg(v_declName_1284_, v___y_1295_, v___y_1299_, v___f_1303_, v_nondep_1288_, v___x_1304_, v_a_1275_, v_a_1276_, v_a_1277_, v_a_1278_, v_a_1279_, v_a_1280_, v_a_1281_, v_a_1282_);
}
else
{
lean_dec(v___y_1295_);
lean_dec_ref(v_body_1287_);
lean_dec(v_declName_1284_);
lean_dec_ref(v_fvars_1273_);
lean_dec(v_guard_x3f_1272_);
lean_dec_ref(v_w_1271_);
struct lean_results_1 _res = {v___y_1299_, v___y_1300_};
return _res;
}
}
else
{
lean_dec_ref(v_v_1292_);
lean_dec_ref(v_rebuild_1290_);
lean_dec_ref(v_body_1287_);
lean_dec(v_declName_1284_);
lean_dec_ref(v_fvars_1273_);
lean_dec(v_guard_x3f_1272_);
lean_dec_ref(v_w_1271_);
struct lean_results_1 _res = {v___y_1295_, v___y_1296_};
return _res;
}
}
else
{
lean_object* v_rebuild_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___y_1310_; uint8_t v___y_1311_; 
lean_inc_ref(v_fvars_1273_);
lean_inc_ref_n(v_w_1271_, 2);
v_rebuild_1307_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__4___boxed), 8, 2);
lean_closure_set(v_rebuild_1307_, 0, v_w_1271_);
lean_closure_set(v_rebuild_1307_, 1, v_fvars_1273_);
lean_inc(v_guard_x3f_1272_);
v___x_1308_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_1272_, v_rebuild_1307_);
v___x_1309_ = lean_expr_instantiate_rev(v_e_1274_, v_fvars_1273_);
lean_dec_ref(v_e_1274_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1271_, v___x_1308_, v___x_1309_, v_a_1275_, v_a_1276_, v_a_1277_, v_a_1278_, v_a_1279_, v_a_1280_, v_a_1281_, v_a_1282_);
v___y_1310_ = _res.v0;
v___y_1311_ = _res.v1;
}
if (v___y_1311_ == 0)
{
lean_object* v___y_1312_; uint8_t v___y_1313_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet___lam__4(v_w_1271_, v_fvars_1273_, v___y_1310_, v_a_1279_, v_a_1280_, v_a_1281_, v_a_1282_);
v___y_1312_ = _res.v0;
v___y_1313_ = _res.v1;
}
lean_dec_ref(v_fvars_1273_);
if (v___y_1313_ == 0)
{
return l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1271_, v_guard_x3f_1272_, v___y_1312_, v_a_1275_, v_a_1276_, v_a_1277_, v_a_1278_, v_a_1279_, v_a_1280_, v_a_1281_, v_a_1282_);
}
else
{
lean_dec(v_guard_x3f_1272_);
lean_dec_ref(v_w_1271_);
struct lean_results_1 _res = {v___y_1312_, v___y_1313_};
return _res;
}
}
else
{
lean_dec_ref(v_fvars_1273_);
lean_dec(v_guard_x3f_1272_);
lean_dec_ref(v_w_1271_);
struct lean_results_1 _res = {v___y_1310_, v___y_1311_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12___redArg(lean_object* v_guard_x3f_1316_, lean_object* v_a_1317_, lean_object* v_w_1318_, lean_object* v___x_1319_, lean_object* v_upperBound_1320_, lean_object* v_a_1321_, lean_object* v_b_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_){
_start:
{
lean_object* v_a_1333_; uint8_t v_again_1338_; 
v_again_1338_ = lean_nat_dec_lt(v_a_1321_, v_upperBound_1320_);
if (v_again_1338_ == 0)
{
uint8_t v_tag_1339_; 
lean_dec(v_a_1321_);
lean_dec_ref(v_w_1318_);
lean_dec_ref(v_a_1317_);
lean_dec(v_guard_x3f_1316_);
v_tag_1339_ = 0;
struct lean_results_1 _res = {v_b_1322_, v_tag_1339_};
return _res;
}
else
{
uint8_t v_skipInstances_1340_; lean_object* v___x_1341_; uint8_t v___y_1343_; uint8_t v___y_1354_; uint8_t v___y_1358_; 
v_skipInstances_1340_ = lean_ctor_get_uint8(v_w_1318_, sizeof(void*)*2 + 1);
v___x_1341_ = l_Lean_instInhabitedExpr;
if (v_skipInstances_1340_ == 0)
{
v___y_1358_ = v_skipInstances_1340_;
goto v___jp_1357_;
}
else
{
lean_object* v___x_1363_; uint8_t v___x_1364_; 
v___x_1363_ = lean_array_get_size(v___x_1319_);
v___x_1364_ = lean_nat_dec_lt(v_a_1321_, v___x_1363_);
if (v___x_1364_ == 0)
{
v___y_1358_ = v___x_1364_;
goto v___jp_1357_;
}
else
{
lean_object* v___x_1365_; uint8_t v_isInstance_1366_; 
v___x_1365_ = lean_array_fget_borrowed(v___x_1319_, v_a_1321_);
v_isInstance_1366_ = lean_ctor_get_uint8(v___x_1365_, sizeof(void*)*1 + 4);
if (v_isInstance_1366_ == 0)
{
v___y_1358_ = v_isInstance_1366_;
goto v___jp_1357_;
}
else
{
v_a_1333_ = v_b_1322_;
goto v___jp_1332_;
}
}
}
v___jp_1342_:
{
lean_object* v___x_1344_; lean_object* v___y_1345_; uint8_t v___y_1346_; 
lean_inc(v_a_1321_);
v___x_1344_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1344_, 0, v_a_1321_);
lean_inc_ref(v_b_1322_);
lean_inc_ref(v_a_1317_);
lean_inc(v_guard_x3f_1316_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Guarded_appGuard___redArg(v_guard_x3f_1316_, v_a_1317_, v_b_1322_, v___x_1344_, v___y_1343_, v___y_1327_);
v___y_1345_ = _res.v0;
v___y_1346_ = _res.v1;
}
if (v___y_1346_ == 0)
{
lean_object* v___x_1347_; lean_object* v___y_1348_; uint8_t v___y_1349_; 
v___x_1347_ = lean_array_get_borrowed(v___x_1341_, v_b_1322_, v_a_1321_);
lean_inc(v___x_1347_);
lean_inc_ref(v_w_1318_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1318_, v___y_1345_, v___x_1347_, v___y_1323_, v___y_1324_, v___y_1325_, v___y_1326_, v___y_1327_, v___y_1328_, v___y_1329_, v___y_1330_);
v___y_1348_ = _res.v0;
v___y_1349_ = _res.v1;
}
if (v___y_1349_ == 0)
{
lean_object* v___x_1350_; 
v___x_1350_ = lean_array_set(v_b_1322_, v_a_1321_, v___y_1348_);
v_a_1333_ = v___x_1350_;
goto v___jp_1332_;
}
else
{
uint8_t v_tag_1351_; 
lean_dec_ref(v_b_1322_);
lean_dec(v_a_1321_);
lean_dec_ref(v_w_1318_);
lean_dec_ref(v_a_1317_);
lean_dec(v_guard_x3f_1316_);
v_tag_1351_ = 1;
struct lean_results_1 _res = {v___y_1348_, v_tag_1351_};
return _res;
}
}
else
{
uint8_t v_tag_1352_; 
lean_dec_ref(v_b_1322_);
lean_dec(v_a_1321_);
lean_dec_ref(v_w_1318_);
lean_dec_ref(v_a_1317_);
lean_dec(v_guard_x3f_1316_);
v_tag_1352_ = 1;
struct lean_results_1 _res = {v___y_1345_, v_tag_1352_};
return _res;
}
}
v___jp_1353_:
{
if (v___y_1354_ == 0)
{
lean_object* v___x_1355_; uint8_t v___x_1356_; 
v___x_1355_ = lean_array_get_size(v_b_1322_);
v___x_1356_ = l_Lean_Meta_Simp_Guarded_couldHaveInstanceDeps(v___x_1319_, v___x_1355_, v_a_1321_);
v___y_1343_ = v___x_1356_;
goto v___jp_1342_;
}
else
{
v___y_1343_ = v_again_1338_;
goto v___jp_1342_;
}
}
v___jp_1357_:
{
lean_object* v___x_1359_; uint8_t v___x_1360_; 
v___x_1359_ = lean_array_get_size(v___x_1319_);
v___x_1360_ = lean_nat_dec_lt(v_a_1321_, v___x_1359_);
if (v___x_1360_ == 0)
{
v___y_1354_ = v___y_1358_;
goto v___jp_1353_;
}
else
{
lean_object* v___x_1361_; uint8_t v___x_1362_; 
v___x_1361_ = lean_array_fget_borrowed(v___x_1319_, v_a_1321_);
v___x_1362_ = l_Lean_Meta_Simp_Guarded_couldBeInstanceParam(v___x_1361_);
v___y_1354_ = v___x_1362_;
goto v___jp_1353_;
}
}
}
v___jp_1332_:
{
lean_object* v___x_1334_; lean_object* v___x_1335_; 
v___x_1334_ = lean_unsigned_to_nat(1u);
v___x_1335_ = lean_nat_add(v_a_1321_, v___x_1334_);
lean_dec(v_a_1321_);
v_a_1321_ = v___x_1335_;
v_b_1322_ = v_a_1333_;
goto _start;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___redArg(lean_object* v_guard_x3f_1367_, lean_object* v_w_1368_, lean_object* v_a_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_, lean_object* v___y_1377_){
_start:
{
lean_object* v_snd_1379_; lean_object* v_snd_1380_; uint8_t v___x_1381_; 
v_snd_1379_ = lean_ctor_get(v_a_1369_, 1);
lean_inc(v_snd_1379_);
v_snd_1380_ = lean_ctor_get(v_snd_1379_, 1);
lean_inc(v_snd_1380_);
v___x_1381_ = lean_unbox(v_snd_1380_);
if (v___x_1381_ == 0)
{
lean_object* v_fst_1382_; lean_object* v___x_1384_; uint8_t v_isShared_1385_; uint8_t v_isSharedCheck_1399_; 
lean_dec_ref(v_w_1368_);
lean_dec(v_guard_x3f_1367_);
v_fst_1382_ = lean_ctor_get(v_a_1369_, 0);
v_isSharedCheck_1399_ = !lean_is_exclusive(v_a_1369_);
if (v_isSharedCheck_1399_ == 0)
{
lean_object* v_unused_1400_; 
v_unused_1400_ = lean_ctor_get(v_a_1369_, 1);
lean_dec(v_unused_1400_);
v___x_1384_ = v_a_1369_;
v_isShared_1385_ = v_isSharedCheck_1399_;
goto v_resetjp_1383_;
}
else
{
lean_inc(v_fst_1382_);
lean_dec(v_a_1369_);
v___x_1384_ = lean_box(0);
v_isShared_1385_ = v_isSharedCheck_1399_;
goto v_resetjp_1383_;
}
v_resetjp_1383_:
{
lean_object* v_fst_1386_; lean_object* v___x_1388_; uint8_t v_isShared_1389_; uint8_t v_isSharedCheck_1397_; 
v_fst_1386_ = lean_ctor_get(v_snd_1379_, 0);
v_isSharedCheck_1397_ = !lean_is_exclusive(v_snd_1379_);
if (v_isSharedCheck_1397_ == 0)
{
lean_object* v_unused_1398_; 
v_unused_1398_ = lean_ctor_get(v_snd_1379_, 1);
lean_dec(v_unused_1398_);
v___x_1388_ = v_snd_1379_;
v_isShared_1389_ = v_isSharedCheck_1397_;
goto v_resetjp_1387_;
}
else
{
lean_inc(v_fst_1386_);
lean_dec(v_snd_1379_);
v___x_1388_ = lean_box(0);
v_isShared_1389_ = v_isSharedCheck_1397_;
goto v_resetjp_1387_;
}
v_resetjp_1387_:
{
lean_object* v___x_1391_; 
if (v_isShared_1389_ == 0)
{
v___x_1391_ = v___x_1388_;
goto v_reusejp_1390_;
}
else
{
lean_object* v_reuseFailAlloc_1396_; 
v_reuseFailAlloc_1396_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1396_, 0, v_fst_1386_);
lean_ctor_set(v_reuseFailAlloc_1396_, 1, v_snd_1380_);
v___x_1391_ = v_reuseFailAlloc_1396_;
goto v_reusejp_1390_;
}
v_reusejp_1390_:
{
lean_object* v___x_1393_; 
if (v_isShared_1385_ == 0)
{
lean_ctor_set(v___x_1384_, 1, v___x_1391_);
v___x_1393_ = v___x_1384_;
goto v_reusejp_1392_;
}
else
{
lean_object* v_reuseFailAlloc_1395_; 
v_reuseFailAlloc_1395_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1395_, 0, v_fst_1382_);
lean_ctor_set(v_reuseFailAlloc_1395_, 1, v___x_1391_);
v___x_1393_ = v_reuseFailAlloc_1395_;
goto v_reusejp_1392_;
}
v_reusejp_1392_:
{
uint8_t v_tag_1394_; 
v_tag_1394_ = 0;
struct lean_results_1 _res = {v___x_1393_, v_tag_1394_};
return _res;
}
}
}
}
}
else
{
lean_object* v_fst_1401_; lean_object* v___x_1403_; uint8_t v_isShared_1404_; uint8_t v_isSharedCheck_1488_; 
v_fst_1401_ = lean_ctor_get(v_a_1369_, 0);
v_isSharedCheck_1488_ = !lean_is_exclusive(v_a_1369_);
if (v_isSharedCheck_1488_ == 0)
{
lean_object* v_unused_1489_; 
v_unused_1489_ = lean_ctor_get(v_a_1369_, 1);
lean_dec(v_unused_1489_);
v___x_1403_ = v_a_1369_;
v_isShared_1404_ = v_isSharedCheck_1488_;
goto v_resetjp_1402_;
}
else
{
lean_inc(v_fst_1401_);
lean_dec(v_a_1369_);
v___x_1403_ = lean_box(0);
v_isShared_1404_ = v_isSharedCheck_1488_;
goto v_resetjp_1402_;
}
v_resetjp_1402_:
{
lean_object* v_fst_1405_; lean_object* v___x_1407_; uint8_t v_isShared_1408_; uint8_t v_isSharedCheck_1486_; 
v_fst_1405_ = lean_ctor_get(v_snd_1379_, 0);
v_isSharedCheck_1486_ = !lean_is_exclusive(v_snd_1379_);
if (v_isSharedCheck_1486_ == 0)
{
lean_object* v_unused_1487_; 
v_unused_1487_ = lean_ctor_get(v_snd_1379_, 1);
lean_dec(v_unused_1487_);
v___x_1407_ = v_snd_1379_;
v_isShared_1408_ = v_isSharedCheck_1486_;
goto v_resetjp_1406_;
}
else
{
lean_inc(v_fst_1405_);
lean_dec(v_snd_1379_);
v___x_1407_ = lean_box(0);
v_isShared_1408_ = v_isSharedCheck_1486_;
goto v_resetjp_1406_;
}
v_resetjp_1406_:
{
uint8_t v_again_1409_; lean_object* v___x_1410_; lean_object* v_numRefused_1411_; lean_object* v___x_1412_; lean_object* v_refusal_x3f_1413_; lean_object* v___x_1414_; lean_object* v___y_1415_; uint8_t v___y_1416_; 
v_again_1409_ = 1;
v___x_1410_ = lean_st_ref_get(v___y_1373_);
v_numRefused_1411_ = lean_ctor_get(v___x_1410_, 7);
lean_inc(v_numRefused_1411_);
lean_dec(v___x_1410_);
v___x_1412_ = lean_st_ref_get(v___y_1373_);
v_refusal_x3f_1413_ = lean_ctor_get(v___x_1412_, 8);
lean_inc(v_refusal_x3f_1413_);
lean_dec(v___x_1412_);
v___x_1414_ = lean_box(0);
lean_inc(v_fst_1405_);
lean_inc(v_fst_1401_);
lean_inc(v_guard_x3f_1367_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Guarded_appGuard___redArg(v_guard_x3f_1367_, v_fst_1401_, v_fst_1405_, v___x_1414_, v_again_1409_, v___y_1374_);
v___y_1415_ = _res.v0;
v___y_1416_ = _res.v1;
}
if (v___y_1416_ == 0)
{
lean_object* v___y_1417_; uint8_t v___y_1418_; 
lean_inc(v_fst_1401_);
lean_inc_ref(v_w_1368_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1368_, v___y_1415_, v_fst_1401_, v___y_1370_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_, v___y_1375_, v___y_1376_, v___y_1377_);
v___y_1417_ = _res.v0;
v___y_1418_ = _res.v1;
}
if (v___y_1418_ == 0)
{
lean_object* v___x_1419_; lean_object* v___y_1420_; uint8_t v___y_1421_; 
v___x_1419_ = lean_array_get_size(v_fst_1405_);
lean_inc(v___y_1417_);
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfoNArgs(v___y_1417_, v___x_1419_, v___y_1374_, v___y_1375_, v___y_1376_, v___y_1377_);
v___y_1420_ = _res.v0;
v___y_1421_ = _res.v1;
}
if (v___y_1421_ == 0)
{
lean_object* v_paramInfo_1422_; lean_object* v___x_1424_; uint8_t v_isShared_1425_; uint8_t v_isSharedCheck_1481_; 
v_paramInfo_1422_ = lean_ctor_get(v___y_1420_, 0);
v_isSharedCheck_1481_ = !lean_is_exclusive(v___y_1420_);
if (v_isSharedCheck_1481_ == 0)
{
lean_object* v_unused_1482_; 
v_unused_1482_ = lean_ctor_get(v___y_1420_, 1);
lean_dec(v_unused_1482_);
v___x_1424_ = v___y_1420_;
v_isShared_1425_ = v_isSharedCheck_1481_;
goto v_resetjp_1423_;
}
else
{
lean_inc(v_paramInfo_1422_);
lean_dec(v___y_1420_);
v___x_1424_ = lean_box(0);
v_isShared_1425_ = v_isSharedCheck_1481_;
goto v_resetjp_1423_;
}
v_resetjp_1423_:
{
lean_object* v___x_1426_; lean_object* v___y_1427_; uint8_t v___y_1428_; 
v___x_1426_ = lean_unsigned_to_nat(0u);
lean_inc(v_fst_1405_);
lean_inc_ref(v_w_1368_);
lean_inc(v___y_1417_);
lean_inc(v_guard_x3f_1367_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12___redArg(v_guard_x3f_1367_, v___y_1417_, v_w_1368_, v_paramInfo_1422_, v___x_1419_, v___x_1426_, v_fst_1405_, v___y_1370_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_, v___y_1375_, v___y_1376_, v___y_1377_);
v___y_1427_ = _res.v0;
v___y_1428_ = _res.v1;
}
lean_dec_ref(v_paramInfo_1422_);
if (v___y_1428_ == 0)
{
lean_object* v___x_1429_; uint8_t v___y_1431_; uint8_t v___y_1463_; lean_object* v_numRefused_1471_; uint8_t v___x_1472_; 
v___x_1429_ = lean_st_ref_get(v___y_1373_);
v_numRefused_1471_ = lean_ctor_get(v___x_1429_, 7);
lean_inc(v_numRefused_1471_);
lean_dec(v___x_1429_);
v___x_1472_ = lean_nat_dec_lt(v_numRefused_1411_, v_numRefused_1471_);
lean_dec(v_numRefused_1471_);
lean_dec(v_numRefused_1411_);
if (v___x_1472_ == 0)
{
lean_dec(v_refusal_x3f_1413_);
lean_del_object(v___x_1407_);
lean_dec(v_fst_1405_);
lean_del_object(v___x_1403_);
lean_dec(v_fst_1401_);
lean_dec(v_snd_1380_);
v___y_1463_ = v___x_1472_;
goto v___jp_1462_;
}
else
{
uint8_t v___x_1473_; 
v___x_1473_ = lean_expr_eqv(v___y_1417_, v_fst_1401_);
lean_dec(v_fst_1401_);
if (v___x_1473_ == 0)
{
lean_del_object(v___x_1424_);
lean_dec(v_fst_1405_);
lean_dec(v_snd_1380_);
v___y_1431_ = v_again_1409_;
goto v___jp_1430_;
}
else
{
lean_object* v___x_1474_; uint8_t v___x_1475_; 
v___x_1474_ = lean_array_get_size(v___y_1427_);
v___x_1475_ = lean_nat_dec_eq(v___x_1474_, v___x_1419_);
if (v___x_1475_ == 0)
{
uint8_t v___x_1476_; 
lean_del_object(v___x_1424_);
lean_dec(v_fst_1405_);
v___x_1476_ = lean_unbox(v_snd_1380_);
lean_dec(v_snd_1380_);
v___y_1431_ = v___x_1476_;
goto v___jp_1430_;
}
else
{
uint8_t v___x_1477_; 
v___x_1477_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___redArg(v___y_1427_, v_fst_1405_, v___x_1474_);
lean_dec(v_fst_1405_);
if (v___x_1477_ == 0)
{
uint8_t v___x_1478_; 
lean_del_object(v___x_1424_);
v___x_1478_ = lean_unbox(v_snd_1380_);
lean_dec(v_snd_1380_);
v___y_1431_ = v___x_1478_;
goto v___jp_1430_;
}
else
{
uint8_t v___x_1479_; 
lean_dec(v_refusal_x3f_1413_);
lean_del_object(v___x_1407_);
lean_del_object(v___x_1403_);
lean_dec(v_snd_1380_);
v___x_1479_ = 0;
v___y_1463_ = v___x_1479_;
goto v___jp_1462_;
}
}
}
}
v___jp_1430_:
{
lean_object* v___x_1432_; lean_object* v_cache_1433_; lean_object* v_hypCache_1434_; lean_object* v_congrCache_1435_; lean_object* v_dsimpCache_1436_; lean_object* v_usedTheorems_1437_; lean_object* v_numSteps_1438_; lean_object* v_diag_1439_; lean_object* v_numRefused_1440_; lean_object* v_resumeRewrite_x3f_1441_; lean_object* v_lastRewrite_x3f_1442_; lean_object* v_nextGuard_x3f_1443_; lean_object* v___x_1445_; uint8_t v_isShared_1446_; uint8_t v_isSharedCheck_1460_; 
v___x_1432_ = lean_st_ref_take(v___y_1373_);
v_cache_1433_ = lean_ctor_get(v___x_1432_, 0);
v_hypCache_1434_ = lean_ctor_get(v___x_1432_, 1);
v_congrCache_1435_ = lean_ctor_get(v___x_1432_, 2);
v_dsimpCache_1436_ = lean_ctor_get(v___x_1432_, 3);
v_usedTheorems_1437_ = lean_ctor_get(v___x_1432_, 4);
v_numSteps_1438_ = lean_ctor_get(v___x_1432_, 5);
v_diag_1439_ = lean_ctor_get(v___x_1432_, 6);
v_numRefused_1440_ = lean_ctor_get(v___x_1432_, 7);
v_resumeRewrite_x3f_1441_ = lean_ctor_get(v___x_1432_, 9);
v_lastRewrite_x3f_1442_ = lean_ctor_get(v___x_1432_, 10);
v_nextGuard_x3f_1443_ = lean_ctor_get(v___x_1432_, 11);
v_isSharedCheck_1460_ = !lean_is_exclusive(v___x_1432_);
if (v_isSharedCheck_1460_ == 0)
{
lean_object* v_unused_1461_; 
v_unused_1461_ = lean_ctor_get(v___x_1432_, 8);
lean_dec(v_unused_1461_);
v___x_1445_ = v___x_1432_;
v_isShared_1446_ = v_isSharedCheck_1460_;
goto v_resetjp_1444_;
}
else
{
lean_inc(v_nextGuard_x3f_1443_);
lean_inc(v_lastRewrite_x3f_1442_);
lean_inc(v_resumeRewrite_x3f_1441_);
lean_inc(v_numRefused_1440_);
lean_inc(v_diag_1439_);
lean_inc(v_numSteps_1438_);
lean_inc(v_usedTheorems_1437_);
lean_inc(v_dsimpCache_1436_);
lean_inc(v_congrCache_1435_);
lean_inc(v_hypCache_1434_);
lean_inc(v_cache_1433_);
lean_dec(v___x_1432_);
v___x_1445_ = lean_box(0);
v_isShared_1446_ = v_isSharedCheck_1460_;
goto v_resetjp_1444_;
}
v_resetjp_1444_:
{
lean_object* v___x_1448_; 
if (v_isShared_1446_ == 0)
{
lean_ctor_set(v___x_1445_, 8, v_refusal_x3f_1413_);
v___x_1448_ = v___x_1445_;
goto v_reusejp_1447_;
}
else
{
lean_object* v_reuseFailAlloc_1459_; 
v_reuseFailAlloc_1459_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_1459_, 0, v_cache_1433_);
lean_ctor_set(v_reuseFailAlloc_1459_, 1, v_hypCache_1434_);
lean_ctor_set(v_reuseFailAlloc_1459_, 2, v_congrCache_1435_);
lean_ctor_set(v_reuseFailAlloc_1459_, 3, v_dsimpCache_1436_);
lean_ctor_set(v_reuseFailAlloc_1459_, 4, v_usedTheorems_1437_);
lean_ctor_set(v_reuseFailAlloc_1459_, 5, v_numSteps_1438_);
lean_ctor_set(v_reuseFailAlloc_1459_, 6, v_diag_1439_);
lean_ctor_set(v_reuseFailAlloc_1459_, 7, v_numRefused_1440_);
lean_ctor_set(v_reuseFailAlloc_1459_, 8, v_refusal_x3f_1413_);
lean_ctor_set(v_reuseFailAlloc_1459_, 9, v_resumeRewrite_x3f_1441_);
lean_ctor_set(v_reuseFailAlloc_1459_, 10, v_lastRewrite_x3f_1442_);
lean_ctor_set(v_reuseFailAlloc_1459_, 11, v_nextGuard_x3f_1443_);
v___x_1448_ = v_reuseFailAlloc_1459_;
goto v_reusejp_1447_;
}
v_reusejp_1447_:
{
lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1452_; 
v___x_1449_ = lean_st_ref_put(v___y_1373_, v___x_1448_);
v___x_1450_ = lean_box(v___y_1431_);
if (v_isShared_1408_ == 0)
{
lean_ctor_set(v___x_1407_, 1, v___x_1450_);
lean_ctor_set(v___x_1407_, 0, v___y_1427_);
v___x_1452_ = v___x_1407_;
goto v_reusejp_1451_;
}
else
{
lean_object* v_reuseFailAlloc_1458_; 
v_reuseFailAlloc_1458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1458_, 0, v___y_1427_);
lean_ctor_set(v_reuseFailAlloc_1458_, 1, v___x_1450_);
v___x_1452_ = v_reuseFailAlloc_1458_;
goto v_reusejp_1451_;
}
v_reusejp_1451_:
{
lean_object* v___x_1454_; 
if (v_isShared_1404_ == 0)
{
lean_ctor_set(v___x_1403_, 1, v___x_1452_);
lean_ctor_set(v___x_1403_, 0, v___y_1417_);
v___x_1454_ = v___x_1403_;
goto v_reusejp_1453_;
}
else
{
lean_object* v_reuseFailAlloc_1457_; 
v_reuseFailAlloc_1457_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1457_, 0, v___y_1417_);
lean_ctor_set(v_reuseFailAlloc_1457_, 1, v___x_1452_);
v___x_1454_ = v_reuseFailAlloc_1457_;
goto v_reusejp_1453_;
}
v_reusejp_1453_:
{
v_a_1369_ = v___x_1454_;
goto _start;
}
}
}
}
}
v___jp_1462_:
{
lean_object* v___x_1464_; lean_object* v___x_1466_; 
v___x_1464_ = lean_box(v___y_1463_);
if (v_isShared_1425_ == 0)
{
lean_ctor_set(v___x_1424_, 1, v___x_1464_);
lean_ctor_set(v___x_1424_, 0, v___y_1427_);
v___x_1466_ = v___x_1424_;
goto v_reusejp_1465_;
}
else
{
lean_object* v_reuseFailAlloc_1470_; 
v_reuseFailAlloc_1470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1470_, 0, v___y_1427_);
lean_ctor_set(v_reuseFailAlloc_1470_, 1, v___x_1464_);
v___x_1466_ = v_reuseFailAlloc_1470_;
goto v_reusejp_1465_;
}
v_reusejp_1465_:
{
lean_object* v___x_1467_; 
v___x_1467_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1467_, 0, v___y_1417_);
lean_ctor_set(v___x_1467_, 1, v___x_1466_);
v_a_1369_ = v___x_1467_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1480_; 
lean_del_object(v___x_1424_);
lean_dec(v___y_1417_);
lean_dec(v_refusal_x3f_1413_);
lean_dec(v_numRefused_1411_);
lean_del_object(v___x_1407_);
lean_dec(v_fst_1405_);
lean_del_object(v___x_1403_);
lean_dec(v_fst_1401_);
lean_dec(v_snd_1380_);
lean_dec_ref(v_w_1368_);
lean_dec(v_guard_x3f_1367_);
v_tag_1480_ = 1;
struct lean_results_1 _res = {v___y_1427_, v_tag_1480_};
return _res;
}
}
}
else
{
uint8_t v_tag_1483_; 
lean_dec(v___y_1417_);
lean_dec(v_refusal_x3f_1413_);
lean_dec(v_numRefused_1411_);
lean_del_object(v___x_1407_);
lean_dec(v_fst_1405_);
lean_del_object(v___x_1403_);
lean_dec(v_fst_1401_);
lean_dec(v_snd_1380_);
lean_dec_ref(v_w_1368_);
lean_dec(v_guard_x3f_1367_);
v_tag_1483_ = 1;
struct lean_results_1 _res = {v___y_1420_, v_tag_1483_};
return _res;
}
}
else
{
uint8_t v_tag_1484_; 
lean_dec(v_refusal_x3f_1413_);
lean_dec(v_numRefused_1411_);
lean_del_object(v___x_1407_);
lean_dec(v_fst_1405_);
lean_del_object(v___x_1403_);
lean_dec(v_fst_1401_);
lean_dec(v_snd_1380_);
lean_dec_ref(v_w_1368_);
lean_dec(v_guard_x3f_1367_);
v_tag_1484_ = 1;
struct lean_results_1 _res = {v___y_1417_, v_tag_1484_};
return _res;
}
}
else
{
uint8_t v_tag_1485_; 
lean_dec(v_refusal_x3f_1413_);
lean_dec(v_numRefused_1411_);
lean_del_object(v___x_1407_);
lean_dec(v_fst_1405_);
lean_del_object(v___x_1403_);
lean_dec(v_fst_1401_);
lean_dec(v_snd_1380_);
lean_dec_ref(v_w_1368_);
lean_dec(v_guard_x3f_1367_);
v_tag_1485_ = 1;
struct lean_results_1 _res = {v___y_1415_, v_tag_1485_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded(lean_object* v_w_1490_, lean_object* v_guard_x3f_1491_, lean_object* v_f_1492_, lean_object* v_args_1493_, lean_object* v_a_1494_, lean_object* v_a_1495_, lean_object* v_a_1496_, lean_object* v_a_1497_, lean_object* v_a_1498_, lean_object* v_a_1499_, lean_object* v_a_1500_, lean_object* v_a_1501_){
_start:
{
uint8_t v_again_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___y_1507_; uint8_t v___y_1508_; 
v_again_1503_ = 1;
v___x_1504_ = lean_box(v_again_1503_);
v___x_1505_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1505_, 0, v_args_1493_);
lean_ctor_set(v___x_1505_, 1, v___x_1504_);
v___x_1506_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1506_, 0, v_f_1492_);
lean_ctor_set(v___x_1506_, 1, v___x_1505_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___redArg(v_guard_x3f_1491_, v_w_1490_, v___x_1506_, v_a_1494_, v_a_1495_, v_a_1496_, v_a_1497_, v_a_1498_, v_a_1499_, v_a_1500_, v_a_1501_);
v___y_1507_ = _res.v0;
v___y_1508_ = _res.v1;
}
if (v___y_1508_ == 0)
{
lean_object* v_snd_1509_; lean_object* v_fst_1510_; lean_object* v_fst_1511_; lean_object* v___x_1513_; uint8_t v_isShared_1514_; uint8_t v_isSharedCheck_1519_; 
v_snd_1509_ = lean_ctor_get(v___y_1507_, 1);
lean_inc(v_snd_1509_);
v_fst_1510_ = lean_ctor_get(v___y_1507_, 0);
lean_inc(v_fst_1510_);
lean_dec(v___y_1507_);
v_fst_1511_ = lean_ctor_get(v_snd_1509_, 0);
v_isSharedCheck_1519_ = !lean_is_exclusive(v_snd_1509_);
if (v_isSharedCheck_1519_ == 0)
{
lean_object* v_unused_1520_; 
v_unused_1520_ = lean_ctor_get(v_snd_1509_, 1);
lean_dec(v_unused_1520_);
v___x_1513_ = v_snd_1509_;
v_isShared_1514_ = v_isSharedCheck_1519_;
goto v_resetjp_1512_;
}
else
{
lean_inc(v_fst_1511_);
lean_dec(v_snd_1509_);
v___x_1513_ = lean_box(0);
v_isShared_1514_ = v_isSharedCheck_1519_;
goto v_resetjp_1512_;
}
v_resetjp_1512_:
{
lean_object* v___x_1516_; 
if (v_isShared_1514_ == 0)
{
lean_ctor_set(v___x_1513_, 1, v_fst_1511_);
lean_ctor_set(v___x_1513_, 0, v_fst_1510_);
v___x_1516_ = v___x_1513_;
goto v_reusejp_1515_;
}
else
{
lean_object* v_reuseFailAlloc_1518_; 
v_reuseFailAlloc_1518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1518_, 0, v_fst_1510_);
lean_ctor_set(v_reuseFailAlloc_1518_, 1, v_fst_1511_);
v___x_1516_ = v_reuseFailAlloc_1518_;
goto v_reusejp_1515_;
}
v_reusejp_1515_:
{
uint8_t v_tag_1517_; 
v_tag_1517_ = 0;
struct lean_results_1 _res = {v___x_1516_, v_tag_1517_};
return _res;
}
}
}
else
{
uint8_t v_tag_1521_; 
v_tag_1521_ = 1;
struct lean_results_1 _res = {v___y_1507_, v_tag_1521_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___redArg(lean_object* v_guard_x3f_1522_, lean_object* v_a_1523_, lean_object* v_args_1524_, lean_object* v_w_1525_, lean_object* v_upperBound_1526_, lean_object* v_infosNew_1527_, lean_object* v_a_1528_, lean_object* v_b_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_){
_start:
{
lean_object* v_a_1540_; uint8_t v___x_1545_; 
v___x_1545_ = lean_nat_dec_lt(v_a_1528_, v_upperBound_1526_);
if (v___x_1545_ == 0)
{
uint8_t v_tag_1546_; 
lean_dec(v_a_1528_);
lean_dec_ref(v_w_1525_);
lean_dec_ref(v_a_1523_);
lean_dec(v_guard_x3f_1522_);
v_tag_1546_ = 0;
struct lean_results_1 _res = {v_b_1529_, v_tag_1546_};
return _res;
}
else
{
uint8_t v_skipInstances_1547_; uint8_t v___x_1548_; lean_object* v___x_1549_; 
v_skipInstances_1547_ = lean_ctor_get_uint8(v_w_1525_, sizeof(void*)*2 + 1);
v___x_1548_ = 0;
v___x_1549_ = l_Lean_instInhabitedExpr;
if (v_skipInstances_1547_ == 0)
{
goto v___jp_1550_;
}
else
{
lean_object* v___x_1560_; uint8_t v___x_1561_; 
v___x_1560_ = lean_array_get_size(v_infosNew_1527_);
v___x_1561_ = lean_nat_dec_lt(v_a_1528_, v___x_1560_);
if (v___x_1561_ == 0)
{
goto v___jp_1550_;
}
else
{
lean_object* v___x_1562_; uint8_t v_isInstance_1563_; 
v___x_1562_ = lean_array_fget_borrowed(v_infosNew_1527_, v_a_1528_);
v_isInstance_1563_ = lean_ctor_get_uint8(v___x_1562_, sizeof(void*)*1 + 4);
if (v_isInstance_1563_ == 0)
{
goto v___jp_1550_;
}
else
{
v_a_1540_ = v_b_1529_;
goto v___jp_1539_;
}
}
}
v___jp_1550_:
{
lean_object* v___x_1551_; lean_object* v___y_1552_; uint8_t v___y_1553_; 
lean_inc(v_a_1528_);
v___x_1551_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1551_, 0, v_a_1528_);
lean_inc_ref(v_b_1529_);
lean_inc_ref(v_a_1523_);
lean_inc(v_guard_x3f_1522_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Guarded_appGuard___redArg(v_guard_x3f_1522_, v_a_1523_, v_b_1529_, v___x_1551_, v___x_1548_, v___y_1534_);
v___y_1552_ = _res.v0;
v___y_1553_ = _res.v1;
}
if (v___y_1553_ == 0)
{
lean_object* v___x_1554_; lean_object* v___y_1555_; uint8_t v___y_1556_; 
v___x_1554_ = lean_array_get_borrowed(v___x_1549_, v_args_1524_, v_a_1528_);
lean_inc(v___x_1554_);
lean_inc_ref(v_w_1525_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1525_, v___y_1552_, v___x_1554_, v___y_1530_, v___y_1531_, v___y_1532_, v___y_1533_, v___y_1534_, v___y_1535_, v___y_1536_, v___y_1537_);
v___y_1555_ = _res.v0;
v___y_1556_ = _res.v1;
}
if (v___y_1556_ == 0)
{
lean_object* v___x_1557_; 
v___x_1557_ = lean_array_set(v_b_1529_, v_a_1528_, v___y_1555_);
v_a_1540_ = v___x_1557_;
goto v___jp_1539_;
}
else
{
uint8_t v_tag_1558_; 
lean_dec_ref(v_b_1529_);
lean_dec(v_a_1528_);
lean_dec_ref(v_w_1525_);
lean_dec_ref(v_a_1523_);
lean_dec(v_guard_x3f_1522_);
v_tag_1558_ = 1;
struct lean_results_1 _res = {v___y_1555_, v_tag_1558_};
return _res;
}
}
else
{
uint8_t v_tag_1559_; 
lean_dec_ref(v_b_1529_);
lean_dec(v_a_1528_);
lean_dec_ref(v_w_1525_);
lean_dec_ref(v_a_1523_);
lean_dec(v_guard_x3f_1522_);
v_tag_1559_ = 1;
struct lean_results_1 _res = {v___y_1552_, v_tag_1559_};
return _res;
}
}
}
v___jp_1539_:
{
lean_object* v___x_1541_; lean_object* v___x_1542_; 
v___x_1541_ = lean_unsigned_to_nat(1u);
v___x_1542_ = lean_nat_add(v_a_1528_, v___x_1541_);
lean_dec(v_a_1528_);
v_a_1528_ = v___x_1542_;
v_b_1529_ = v_a_1540_;
goto _start;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp(lean_object* v_w_1564_, lean_object* v_guard_x3f_1565_, lean_object* v_e_1566_, lean_object* v_a_1567_, lean_object* v_a_1568_, lean_object* v_a_1569_, lean_object* v_a_1570_, lean_object* v_a_1571_, lean_object* v_a_1572_, lean_object* v_a_1573_, lean_object* v_a_1574_){
_start:
{
lean_object* v___y_1577_; lean_object* v___y_1578_; lean_object* v___y_1579_; lean_object* v___y_1580_; lean_object* v___y_1581_; lean_object* v___y_1582_; lean_object* v___y_1583_; lean_object* v___y_1584_; lean_object* v___y_1585_; lean_object* v___y_1586_; lean_object* v___y_1591_; lean_object* v___y_1592_; lean_object* v___y_1593_; lean_object* v___y_1594_; lean_object* v___y_1595_; lean_object* v___y_1596_; lean_object* v___y_1597_; lean_object* v___y_1598_; lean_object* v___y_1599_; lean_object* v___y_1600_; lean_object* v___y_1601_; lean_object* v___y_1602_; lean_object* v___y_1603_; lean_object* v___y_1604_; lean_object* v___y_1635_; lean_object* v___y_1636_; lean_object* v___y_1637_; lean_object* v___y_1638_; lean_object* v___y_1639_; lean_object* v___y_1640_; lean_object* v___y_1641_; lean_object* v___y_1642_; lean_object* v___y_1643_; lean_object* v___y_1644_; lean_object* v___y_1645_; lean_object* v___y_1646_; lean_object* v___y_1647_; lean_object* v___y_1648_; lean_object* v___y_1657_; lean_object* v___y_1658_; lean_object* v___y_1659_; lean_object* v___y_1660_; lean_object* v___y_1661_; lean_object* v___y_1662_; lean_object* v___y_1663_; lean_object* v_infosNew_1664_; lean_object* v___y_1665_; lean_object* v___y_1666_; lean_object* v___y_1667_; lean_object* v___y_1668_; lean_object* v___y_1669_; lean_object* v___y_1670_; lean_object* v___y_1671_; lean_object* v___y_1672_; lean_object* v_f_1685_; lean_object* v_args_1686_; lean_object* v___y_1687_; lean_object* v___y_1688_; lean_object* v___y_1689_; lean_object* v___y_1690_; lean_object* v___y_1691_; lean_object* v___y_1692_; lean_object* v___y_1693_; lean_object* v___y_1694_; lean_object* v___x_1715_; uint8_t v___x_1716_; 
v___x_1715_ = l_Lean_Expr_getAppFn(v_e_1566_);
v___x_1716_ = l_Lean_Expr_isApp(v_e_1566_);
if (v___x_1716_ == 0)
{
lean_object* v___x_1717_; 
v___x_1717_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___closed__0));
v_f_1685_ = v___x_1715_;
v_args_1686_ = v___x_1717_;
v___y_1687_ = v_a_1567_;
v___y_1688_ = v_a_1568_;
v___y_1689_ = v_a_1569_;
v___y_1690_ = v_a_1570_;
v___y_1691_ = v_a_1571_;
v___y_1692_ = v_a_1572_;
v___y_1693_ = v_a_1573_;
v___y_1694_ = v_a_1574_;
goto v___jp_1684_;
}
else
{
lean_object* v___x_1718_; lean_object* v___x_1719_; 
v___x_1718_ = l_Lean_Expr_getAppNumArgs(v_e_1566_);
v___x_1719_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1718_, v_e_1566_);
lean_dec(v___x_1718_);
v_f_1685_ = v___x_1715_;
v_args_1686_ = v___x_1719_;
v___y_1687_ = v_a_1567_;
v___y_1688_ = v_a_1568_;
v___y_1689_ = v_a_1569_;
v___y_1690_ = v_a_1570_;
v___y_1691_ = v_a_1571_;
v___y_1692_ = v_a_1572_;
v___y_1693_ = v_a_1573_;
v___y_1694_ = v_a_1574_;
goto v___jp_1684_;
}
v___jp_1576_:
{
lean_object* v___x_1587_; 
v___x_1587_ = l_Lean_mkAppN(v___y_1579_, v___y_1584_);
lean_dec_ref(v___y_1584_);
return l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1564_, v_guard_x3f_1565_, v___x_1587_, v___y_1581_, v___y_1580_, v___y_1583_, v___y_1578_, v___y_1577_, v___y_1582_, v___y_1586_, v___y_1585_);
}
v___jp_1590_:
{
if (!lean_is_scalar(v___y_1604_))
{
lean_object* v___x_1605_; lean_object* v_cache_1606_; lean_object* v_hypCache_1607_; lean_object* v_congrCache_1608_; lean_object* v_dsimpCache_1609_; lean_object* v_usedTheorems_1610_; lean_object* v_numSteps_1611_; lean_object* v_diag_1612_; lean_object* v_numRefused_1613_; lean_object* v_resumeRewrite_x3f_1614_; lean_object* v_lastRewrite_x3f_1615_; lean_object* v_nextGuard_x3f_1616_; lean_object* v___x_1618_; uint8_t v_isShared_1619_; uint8_t v_isSharedCheck_1632_; 
lean_dec_ref_known(v___y_1604_, 1);
lean_dec_ref(v___y_1601_);
lean_dec_ref(v___y_1597_);
v___x_1605_ = lean_st_ref_take(v___y_1596_);
v_cache_1606_ = lean_ctor_get(v___x_1605_, 0);
v_hypCache_1607_ = lean_ctor_get(v___x_1605_, 1);
v_congrCache_1608_ = lean_ctor_get(v___x_1605_, 2);
v_dsimpCache_1609_ = lean_ctor_get(v___x_1605_, 3);
v_usedTheorems_1610_ = lean_ctor_get(v___x_1605_, 4);
v_numSteps_1611_ = lean_ctor_get(v___x_1605_, 5);
v_diag_1612_ = lean_ctor_get(v___x_1605_, 6);
v_numRefused_1613_ = lean_ctor_get(v___x_1605_, 7);
v_resumeRewrite_x3f_1614_ = lean_ctor_get(v___x_1605_, 9);
v_lastRewrite_x3f_1615_ = lean_ctor_get(v___x_1605_, 10);
v_nextGuard_x3f_1616_ = lean_ctor_get(v___x_1605_, 11);
v_isSharedCheck_1632_ = !lean_is_exclusive(v___x_1605_);
if (v_isSharedCheck_1632_ == 0)
{
lean_object* v_unused_1633_; 
v_unused_1633_ = lean_ctor_get(v___x_1605_, 8);
lean_dec(v_unused_1633_);
v___x_1618_ = v___x_1605_;
v_isShared_1619_ = v_isSharedCheck_1632_;
goto v_resetjp_1617_;
}
else
{
lean_inc(v_nextGuard_x3f_1616_);
lean_inc(v_lastRewrite_x3f_1615_);
lean_inc(v_resumeRewrite_x3f_1614_);
lean_inc(v_numRefused_1613_);
lean_inc(v_diag_1612_);
lean_inc(v_numSteps_1611_);
lean_inc(v_usedTheorems_1610_);
lean_inc(v_dsimpCache_1609_);
lean_inc(v_congrCache_1608_);
lean_inc(v_hypCache_1607_);
lean_inc(v_cache_1606_);
lean_dec(v___x_1605_);
v___x_1618_ = lean_box(0);
v_isShared_1619_ = v_isSharedCheck_1632_;
goto v_resetjp_1617_;
}
v_resetjp_1617_:
{
lean_object* v___x_1621_; 
if (v_isShared_1619_ == 0)
{
lean_ctor_set(v___x_1618_, 8, v___y_1603_);
v___x_1621_ = v___x_1618_;
goto v_reusejp_1620_;
}
else
{
lean_object* v_reuseFailAlloc_1631_; 
v_reuseFailAlloc_1631_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_1631_, 0, v_cache_1606_);
lean_ctor_set(v_reuseFailAlloc_1631_, 1, v_hypCache_1607_);
lean_ctor_set(v_reuseFailAlloc_1631_, 2, v_congrCache_1608_);
lean_ctor_set(v_reuseFailAlloc_1631_, 3, v_dsimpCache_1609_);
lean_ctor_set(v_reuseFailAlloc_1631_, 4, v_usedTheorems_1610_);
lean_ctor_set(v_reuseFailAlloc_1631_, 5, v_numSteps_1611_);
lean_ctor_set(v_reuseFailAlloc_1631_, 6, v_diag_1612_);
lean_ctor_set(v_reuseFailAlloc_1631_, 7, v_numRefused_1613_);
lean_ctor_set(v_reuseFailAlloc_1631_, 8, v___y_1603_);
lean_ctor_set(v_reuseFailAlloc_1631_, 9, v_resumeRewrite_x3f_1614_);
lean_ctor_set(v_reuseFailAlloc_1631_, 10, v_lastRewrite_x3f_1615_);
lean_ctor_set(v_reuseFailAlloc_1631_, 11, v_nextGuard_x3f_1616_);
v___x_1621_ = v_reuseFailAlloc_1631_;
goto v_reusejp_1620_;
}
v_reusejp_1620_:
{
lean_object* v___x_1622_; lean_object* v___y_1623_; uint8_t v___y_1624_; 
v___x_1622_ = lean_st_ref_put(v___y_1596_, v___x_1621_);
lean_inc(v_guard_x3f_1565_);
lean_inc_ref(v_w_1564_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded(v_w_1564_, v_guard_x3f_1565_, v___y_1593_, v___y_1591_, v___y_1599_, v___y_1598_, v___y_1600_, v___y_1596_, v___y_1595_, v___y_1592_, v___y_1594_, v___y_1602_);
v___y_1623_ = _res.v0;
v___y_1624_ = _res.v1;
}
if (v___y_1624_ == 0)
{
lean_object* v_fst_1625_; lean_object* v_snd_1626_; lean_object* v___x_1627_; 
v_fst_1625_ = lean_ctor_get(v___y_1623_, 0);
lean_inc(v_fst_1625_);
v_snd_1626_ = lean_ctor_get(v___y_1623_, 1);
lean_inc(v_snd_1626_);
lean_dec(v___y_1623_);
v___x_1627_ = l_Lean_mkAppN(v_fst_1625_, v_snd_1626_);
lean_dec(v_snd_1626_);
return l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1564_, v_guard_x3f_1565_, v___x_1627_, v___y_1599_, v___y_1598_, v___y_1600_, v___y_1596_, v___y_1595_, v___y_1592_, v___y_1594_, v___y_1602_);
}
else
{
uint8_t v_tag_1630_; 
lean_dec(v_guard_x3f_1565_);
lean_dec_ref(v_w_1564_);
v_tag_1630_ = 1;
struct lean_results_1 _res = {v___y_1623_, v_tag_1630_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_1603_);
lean_dec_ref(v___y_1593_);
lean_dec_ref(v___y_1591_);
v___y_1577_ = v___y_1595_;
v___y_1578_ = v___y_1596_;
v___y_1579_ = v___y_1597_;
v___y_1580_ = v___y_1598_;
v___y_1581_ = v___y_1599_;
v___y_1582_ = v___y_1592_;
v___y_1583_ = v___y_1600_;
v___y_1584_ = v___y_1601_;
v___y_1585_ = v___y_1602_;
v___y_1586_ = v___y_1594_;
goto v___jp_1576_;
}
}
v___jp_1634_:
{
lean_object* v___y_1649_; uint8_t v___y_1650_; 
lean_inc_ref(v___y_1646_);
lean_inc_ref(v___y_1642_);
lean_inc_ref(v___y_1635_);
lean_inc_ref(v___y_1637_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Guarded_checkInstanceArgs(v___y_1637_, v___y_1635_, v___y_1642_, v___y_1646_, v___y_1640_, v___y_1636_, v___y_1638_, v___y_1648_);
v___y_1649_ = _res.v0;
v___y_1650_ = _res.v1;
}
if (v___y_1650_ == 0)
{
uint8_t v___x_1651_; 
v___x_1651_ = lean_expr_eqv(v___y_1642_, v___y_1637_);
if (v___x_1651_ == 0)
{
lean_dec(v___y_1639_);
v___y_1591_ = v___y_1635_;
v___y_1592_ = v___y_1636_;
v___y_1593_ = v___y_1637_;
v___y_1594_ = v___y_1638_;
v___y_1595_ = v___y_1640_;
v___y_1596_ = v___y_1641_;
v___y_1597_ = v___y_1642_;
v___y_1598_ = v___y_1643_;
v___y_1599_ = v___y_1644_;
v___y_1600_ = v___y_1645_;
v___y_1601_ = v___y_1646_;
v___y_1602_ = v___y_1648_;
v___y_1603_ = v___y_1647_;
v___y_1604_ = v___y_1649_;
goto v___jp_1590_;
}
else
{
lean_object* v___x_1652_; uint8_t v___x_1653_; 
v___x_1652_ = lean_array_get_size(v___y_1646_);
v___x_1653_ = lean_nat_dec_eq(v___x_1652_, v___y_1639_);
lean_dec(v___y_1639_);
if (v___x_1653_ == 0)
{
v___y_1591_ = v___y_1635_;
v___y_1592_ = v___y_1636_;
v___y_1593_ = v___y_1637_;
v___y_1594_ = v___y_1638_;
v___y_1595_ = v___y_1640_;
v___y_1596_ = v___y_1641_;
v___y_1597_ = v___y_1642_;
v___y_1598_ = v___y_1643_;
v___y_1599_ = v___y_1644_;
v___y_1600_ = v___y_1645_;
v___y_1601_ = v___y_1646_;
v___y_1602_ = v___y_1648_;
v___y_1603_ = v___y_1647_;
v___y_1604_ = v___y_1649_;
goto v___jp_1590_;
}
else
{
uint8_t v___x_1654_; 
v___x_1654_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___redArg(v___y_1646_, v___y_1635_, v___x_1652_);
if (v___x_1654_ == 0)
{
v___y_1591_ = v___y_1635_;
v___y_1592_ = v___y_1636_;
v___y_1593_ = v___y_1637_;
v___y_1594_ = v___y_1638_;
v___y_1595_ = v___y_1640_;
v___y_1596_ = v___y_1641_;
v___y_1597_ = v___y_1642_;
v___y_1598_ = v___y_1643_;
v___y_1599_ = v___y_1644_;
v___y_1600_ = v___y_1645_;
v___y_1601_ = v___y_1646_;
v___y_1602_ = v___y_1648_;
v___y_1603_ = v___y_1647_;
v___y_1604_ = v___y_1649_;
goto v___jp_1590_;
}
else
{
lean_dec(v___y_1649_);
lean_dec(v___y_1647_);
lean_dec_ref(v___y_1637_);
lean_dec_ref(v___y_1635_);
v___y_1577_ = v___y_1640_;
v___y_1578_ = v___y_1641_;
v___y_1579_ = v___y_1642_;
v___y_1580_ = v___y_1643_;
v___y_1581_ = v___y_1644_;
v___y_1582_ = v___y_1636_;
v___y_1583_ = v___y_1645_;
v___y_1584_ = v___y_1646_;
v___y_1585_ = v___y_1648_;
v___y_1586_ = v___y_1638_;
goto v___jp_1576_;
}
}
}
}
else
{
uint8_t v_tag_1655_; 
lean_dec(v___y_1647_);
lean_dec_ref(v___y_1646_);
lean_dec_ref(v___y_1642_);
lean_dec(v___y_1639_);
lean_dec_ref(v___y_1637_);
lean_dec_ref(v___y_1635_);
lean_dec(v_guard_x3f_1565_);
lean_dec_ref(v_w_1564_);
v_tag_1655_ = 1;
struct lean_results_1 _res = {v___y_1649_, v_tag_1655_};
return _res;
}
}
v___jp_1656_:
{
lean_object* v___x_1673_; lean_object* v___y_1674_; uint8_t v___y_1675_; 
v___x_1673_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_w_1564_);
lean_inc_ref(v___y_1658_);
lean_inc_ref(v___y_1659_);
lean_inc(v_guard_x3f_1565_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___redArg(v_guard_x3f_1565_, v___y_1659_, v___y_1658_, v_w_1564_, v___y_1657_, v_infosNew_1664_, v___x_1673_, v___y_1658_, v___y_1665_, v___y_1666_, v___y_1667_, v___y_1668_, v___y_1669_, v___y_1670_, v___y_1671_, v___y_1672_);
v___y_1674_ = _res.v0;
v___y_1675_ = _res.v1;
}
if (v___y_1675_ == 0)
{
lean_object* v___x_1676_; uint8_t v___x_1677_; 
lean_inc_ref(v___y_1661_);
v___x_1676_ = lean_apply_1(v___y_1661_, v___y_1662_);
v___x_1677_ = lean_unbox(v___x_1676_);
if (v___x_1677_ == 0)
{
lean_object* v___x_1678_; uint8_t v___x_1679_; 
v___x_1678_ = lean_apply_1(v___y_1661_, v_infosNew_1664_);
v___x_1679_ = lean_unbox(v___x_1678_);
if (v___x_1679_ == 0)
{
lean_object* v___x_1680_; 
lean_dec(v___y_1663_);
lean_dec_ref(v___y_1660_);
lean_dec_ref(v___y_1658_);
lean_dec(v___y_1657_);
v___x_1680_ = l_Lean_mkAppN(v___y_1659_, v___y_1674_);
lean_dec(v___y_1674_);
return l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1564_, v_guard_x3f_1565_, v___x_1680_, v___y_1665_, v___y_1666_, v___y_1667_, v___y_1668_, v___y_1669_, v___y_1670_, v___y_1671_, v___y_1672_);
}
else
{
v___y_1635_ = v___y_1658_;
v___y_1636_ = v___y_1670_;
v___y_1637_ = v___y_1660_;
v___y_1638_ = v___y_1671_;
v___y_1639_ = v___y_1657_;
v___y_1640_ = v___y_1669_;
v___y_1641_ = v___y_1668_;
v___y_1642_ = v___y_1659_;
v___y_1643_ = v___y_1666_;
v___y_1644_ = v___y_1665_;
v___y_1645_ = v___y_1667_;
v___y_1646_ = v___y_1674_;
v___y_1647_ = v___y_1663_;
v___y_1648_ = v___y_1672_;
goto v___jp_1634_;
}
}
else
{
lean_dec_ref(v_infosNew_1664_);
lean_dec_ref(v___y_1661_);
v___y_1635_ = v___y_1658_;
v___y_1636_ = v___y_1670_;
v___y_1637_ = v___y_1660_;
v___y_1638_ = v___y_1671_;
v___y_1639_ = v___y_1657_;
v___y_1640_ = v___y_1669_;
v___y_1641_ = v___y_1668_;
v___y_1642_ = v___y_1659_;
v___y_1643_ = v___y_1666_;
v___y_1644_ = v___y_1665_;
v___y_1645_ = v___y_1667_;
v___y_1646_ = v___y_1674_;
v___y_1647_ = v___y_1663_;
v___y_1648_ = v___y_1672_;
goto v___jp_1634_;
}
}
else
{
uint8_t v_tag_1683_; 
lean_dec_ref(v_infosNew_1664_);
lean_dec(v___y_1663_);
lean_dec_ref(v___y_1662_);
lean_dec_ref(v___y_1661_);
lean_dec_ref(v___y_1660_);
lean_dec_ref(v___y_1659_);
lean_dec_ref(v___y_1658_);
lean_dec(v___y_1657_);
lean_dec(v_guard_x3f_1565_);
lean_dec_ref(v_w_1564_);
v_tag_1683_ = 1;
struct lean_results_1 _res = {v___y_1674_, v_tag_1683_};
return _res;
}
}
v___jp_1684_:
{
lean_object* v___x_1695_; lean_object* v___f_1696_; lean_object* v___y_1697_; uint8_t v___y_1698_; 
v___x_1695_ = lean_array_get_size(v_args_1686_);
v___f_1696_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1696_, 0, v___x_1695_);
lean_inc_ref(v_f_1685_);
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfoNArgs(v_f_1685_, v___x_1695_, v___y_1691_, v___y_1692_, v___y_1693_, v___y_1694_);
v___y_1697_ = _res.v0;
v___y_1698_ = _res.v1;
}
if (v___y_1698_ == 0)
{
lean_object* v_paramInfo_1699_; lean_object* v___x_1700_; lean_object* v_refusal_x3f_1701_; lean_object* v___x_1702_; uint8_t v___x_1703_; lean_object* v___y_1704_; uint8_t v___y_1705_; 
v_paramInfo_1699_ = lean_ctor_get(v___y_1697_, 0);
lean_inc_ref(v_paramInfo_1699_);
lean_dec(v___y_1697_);
v___x_1700_ = lean_st_ref_get(v___y_1690_);
v_refusal_x3f_1701_ = lean_ctor_get(v___x_1700_, 8);
lean_inc(v_refusal_x3f_1701_);
lean_dec(v___x_1700_);
v___x_1702_ = lean_box(0);
v___x_1703_ = 0;
lean_inc_ref(v_args_1686_);
lean_inc_ref(v_f_1685_);
lean_inc(v_guard_x3f_1565_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Guarded_appGuard___redArg(v_guard_x3f_1565_, v_f_1685_, v_args_1686_, v___x_1702_, v___x_1703_, v___y_1691_);
v___y_1704_ = _res.v0;
v___y_1705_ = _res.v1;
}
if (v___y_1705_ == 0)
{
lean_object* v___y_1706_; uint8_t v___y_1707_; 
lean_inc_ref(v_f_1685_);
lean_inc_ref(v_w_1564_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1564_, v___y_1704_, v_f_1685_, v___y_1687_, v___y_1688_, v___y_1689_, v___y_1690_, v___y_1691_, v___y_1692_, v___y_1693_, v___y_1694_);
v___y_1706_ = _res.v0;
v___y_1707_ = _res.v1;
}
if (v___y_1707_ == 0)
{
uint8_t v___x_1708_; 
v___x_1708_ = lean_expr_eqv(v___y_1706_, v_f_1685_);
if (v___x_1708_ == 0)
{
lean_object* v___y_1709_; uint8_t v___y_1710_; 
lean_inc(v___y_1706_);
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfoNArgs(v___y_1706_, v___x_1695_, v___y_1691_, v___y_1692_, v___y_1693_, v___y_1694_);
v___y_1709_ = _res.v0;
v___y_1710_ = _res.v1;
}
if (v___y_1710_ == 0)
{
lean_object* v_paramInfo_1711_; 
v_paramInfo_1711_ = lean_ctor_get(v___y_1709_, 0);
lean_inc_ref(v_paramInfo_1711_);
lean_dec(v___y_1709_);
v___y_1657_ = v___x_1695_;
v___y_1658_ = v_args_1686_;
v___y_1659_ = v___y_1706_;
v___y_1660_ = v_f_1685_;
v___y_1661_ = v___f_1696_;
v___y_1662_ = v_paramInfo_1699_;
v___y_1663_ = v_refusal_x3f_1701_;
v_infosNew_1664_ = v_paramInfo_1711_;
v___y_1665_ = v___y_1687_;
v___y_1666_ = v___y_1688_;
v___y_1667_ = v___y_1689_;
v___y_1668_ = v___y_1690_;
v___y_1669_ = v___y_1691_;
v___y_1670_ = v___y_1692_;
v___y_1671_ = v___y_1693_;
v___y_1672_ = v___y_1694_;
goto v___jp_1656_;
}
else
{
uint8_t v_tag_1712_; 
lean_dec(v___y_1706_);
lean_dec(v_refusal_x3f_1701_);
lean_dec_ref(v_paramInfo_1699_);
lean_dec_ref(v___f_1696_);
lean_dec_ref(v_args_1686_);
lean_dec_ref(v_f_1685_);
lean_dec(v_guard_x3f_1565_);
lean_dec_ref(v_w_1564_);
v_tag_1712_ = 1;
struct lean_results_1 _res = {v___y_1709_, v_tag_1712_};
return _res;
}
}
else
{
lean_inc_ref(v_paramInfo_1699_);
v___y_1657_ = v___x_1695_;
v___y_1658_ = v_args_1686_;
v___y_1659_ = v___y_1706_;
v___y_1660_ = v_f_1685_;
v___y_1661_ = v___f_1696_;
v___y_1662_ = v_paramInfo_1699_;
v___y_1663_ = v_refusal_x3f_1701_;
v_infosNew_1664_ = v_paramInfo_1699_;
v___y_1665_ = v___y_1687_;
v___y_1666_ = v___y_1688_;
v___y_1667_ = v___y_1689_;
v___y_1668_ = v___y_1690_;
v___y_1669_ = v___y_1691_;
v___y_1670_ = v___y_1692_;
v___y_1671_ = v___y_1693_;
v___y_1672_ = v___y_1694_;
goto v___jp_1656_;
}
}
else
{
lean_dec(v_refusal_x3f_1701_);
lean_dec_ref(v_paramInfo_1699_);
lean_dec_ref(v___f_1696_);
lean_dec_ref(v_args_1686_);
lean_dec_ref(v_f_1685_);
lean_dec(v_guard_x3f_1565_);
lean_dec_ref(v_w_1564_);
struct lean_results_1 _res = {v___y_1706_, v___y_1707_};
return _res;
}
}
else
{
uint8_t v_tag_1713_; 
lean_dec(v_refusal_x3f_1701_);
lean_dec_ref(v_paramInfo_1699_);
lean_dec_ref(v___f_1696_);
lean_dec_ref(v_args_1686_);
lean_dec_ref(v_f_1685_);
lean_dec(v_guard_x3f_1565_);
lean_dec_ref(v_w_1564_);
v_tag_1713_ = 1;
struct lean_results_1 _res = {v___y_1704_, v_tag_1713_};
return _res;
}
}
else
{
uint8_t v_tag_1714_; 
lean_dec_ref(v___f_1696_);
lean_dec_ref(v_args_1686_);
lean_dec_ref(v_f_1685_);
lean_dec(v_guard_x3f_1565_);
lean_dec_ref(v_w_1564_);
v_tag_1714_ = 1;
struct lean_results_1 _res = {v___y_1697_, v_tag_1714_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren(lean_object* v_w_1720_, lean_object* v_guard_x3f_1721_, lean_object* v_e_1722_, lean_object* v_a_1723_, lean_object* v_a_1724_, lean_object* v_a_1725_, lean_object* v_a_1726_, lean_object* v_a_1727_, lean_object* v_a_1728_, lean_object* v_a_1729_, lean_object* v_a_1730_){
_start:
{
switch(lean_ptr_tag(v_e_1722_))
{
case 7:
{
lean_object* v___x_1732_; 
v___x_1732_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___closed__0));
return l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall(v_w_1720_, v_guard_x3f_1721_, v___x_1732_, v_e_1722_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_, v_a_1728_, v_a_1729_, v_a_1730_);
}
case 6:
{
lean_object* v___x_1735_; 
v___x_1735_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___closed__0));
return l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda(v_w_1720_, v_guard_x3f_1721_, v___x_1735_, v_e_1722_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_, v_a_1728_, v_a_1729_, v_a_1730_);
}
case 8:
{
lean_object* v___x_1738_; 
v___x_1738_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___closed__0));
return l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet(v_w_1720_, v_guard_x3f_1721_, v___x_1738_, v_e_1722_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_, v_a_1728_, v_a_1729_, v_a_1730_);
}
case 5:
{
lean_object* v___y_1741_; uint8_t v___y_1742_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp(v_w_1720_, v_guard_x3f_1721_, v_e_1722_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_, v_a_1728_, v_a_1729_, v_a_1730_);
v___y_1741_ = _res.v0;
v___y_1742_ = _res.v1;
}
lean_dec_ref_known(v_e_1722_, 2);
struct lean_results_1 _res = {v___y_1741_, v___y_1742_};
return _res;
}
case 10:
{
lean_object* v_data_1743_; lean_object* v_expr_1744_; lean_object* v___f_1745_; lean_object* v___x_1746_; lean_object* v___y_1747_; uint8_t v___y_1748_; 
v_data_1743_ = lean_ctor_get(v_e_1722_, 0);
v_expr_1744_ = lean_ctor_get(v_e_1722_, 1);
lean_inc_ref(v_e_1722_);
lean_inc(v_data_1743_);
lean_inc_ref_n(v_expr_1744_, 2);
v___f_1745_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__0___boxed), 9, 3);
lean_closure_set(v___f_1745_, 0, v_expr_1744_);
lean_closure_set(v___f_1745_, 1, v_data_1743_);
lean_closure_set(v___f_1745_, 2, v_e_1722_);
lean_inc(v_guard_x3f_1721_);
v___x_1746_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_1721_, v___f_1745_);
lean_inc_ref(v_w_1720_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1720_, v___x_1746_, v_expr_1744_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_, v_a_1728_, v_a_1729_, v_a_1730_);
v___y_1747_ = _res.v0;
v___y_1748_ = _res.v1;
}
if (v___y_1748_ == 0)
{
size_t v___x_1749_; size_t v___x_1750_; uint8_t v___x_1751_; 
v___x_1749_ = lean_ptr_addr(v_expr_1744_);
v___x_1750_ = lean_ptr_addr(v___y_1747_);
v___x_1751_ = lean_usize_dec_eq(v___x_1749_, v___x_1750_);
if (v___x_1751_ == 0)
{
lean_object* v___x_1752_; 
lean_inc(v_data_1743_);
lean_dec_ref_known(v_e_1722_, 2);
v___x_1752_ = l_Lean_Expr_mdata___override(v_data_1743_, v___y_1747_);
return l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1720_, v_guard_x3f_1721_, v___x_1752_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_, v_a_1728_, v_a_1729_, v_a_1730_);
}
else
{
lean_dec(v___y_1747_);
return l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1720_, v_guard_x3f_1721_, v_e_1722_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_, v_a_1728_, v_a_1729_, v_a_1730_);
}
}
else
{
lean_dec_ref_known(v_e_1722_, 2);
lean_dec(v_guard_x3f_1721_);
lean_dec_ref(v_w_1720_);
struct lean_results_1 _res = {v___y_1747_, v___y_1748_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_1757_; lean_object* v_idx_1758_; lean_object* v_struct_1759_; lean_object* v___f_1760_; lean_object* v___x_1761_; lean_object* v___y_1762_; uint8_t v___y_1763_; 
v_typeName_1757_ = lean_ctor_get(v_e_1722_, 0);
v_idx_1758_ = lean_ctor_get(v_e_1722_, 1);
v_struct_1759_ = lean_ctor_get(v_e_1722_, 2);
lean_inc_ref(v_e_1722_);
lean_inc(v_idx_1758_);
lean_inc(v_typeName_1757_);
lean_inc_ref_n(v_struct_1759_, 2);
v___f_1760_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___lam__1___boxed), 10, 4);
lean_closure_set(v___f_1760_, 0, v_struct_1759_);
lean_closure_set(v___f_1760_, 1, v_typeName_1757_);
lean_closure_set(v___f_1760_, 2, v_idx_1758_);
lean_closure_set(v___f_1760_, 3, v_e_1722_);
lean_inc(v_guard_x3f_1721_);
v___x_1761_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_1721_, v___f_1760_);
lean_inc_ref(v_w_1720_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1720_, v___x_1761_, v_struct_1759_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_, v_a_1728_, v_a_1729_, v_a_1730_);
v___y_1762_ = _res.v0;
v___y_1763_ = _res.v1;
}
if (v___y_1763_ == 0)
{
size_t v___x_1764_; size_t v___x_1765_; uint8_t v___x_1766_; 
v___x_1764_ = lean_ptr_addr(v_struct_1759_);
v___x_1765_ = lean_ptr_addr(v___y_1762_);
v___x_1766_ = lean_usize_dec_eq(v___x_1764_, v___x_1765_);
if (v___x_1766_ == 0)
{
lean_object* v___x_1767_; 
lean_inc(v_idx_1758_);
lean_inc(v_typeName_1757_);
lean_dec_ref_known(v_e_1722_, 3);
v___x_1767_ = l_Lean_Expr_proj___override(v_typeName_1757_, v_idx_1758_, v___y_1762_);
return l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1720_, v_guard_x3f_1721_, v___x_1767_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_, v_a_1728_, v_a_1729_, v_a_1730_);
}
else
{
lean_dec(v___y_1762_);
return l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1720_, v_guard_x3f_1721_, v_e_1722_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_, v_a_1728_, v_a_1729_, v_a_1730_);
}
}
else
{
lean_dec_ref_known(v_e_1722_, 3);
lean_dec(v_guard_x3f_1721_);
lean_dec_ref(v_w_1720_);
struct lean_results_1 _res = {v___y_1762_, v___y_1763_};
return _res;
}
}
default: 
{
return l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1720_, v_guard_x3f_1721_, v_e_1722_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_, v_a_1728_, v_a_1729_, v_a_1730_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps(lean_object* v_w_1774_, lean_object* v_guard_x3f_1775_, lean_object* v_e_1776_, lean_object* v_a_1777_, lean_object* v_a_1778_, lean_object* v_a_1779_, lean_object* v_a_1780_, lean_object* v_a_1781_, lean_object* v_a_1782_, lean_object* v_a_1783_, lean_object* v_a_1784_){
_start:
{
lean_object* v_toCold_1786_; lean_object* v_currRecDepth_1787_; lean_object* v_ref_1788_; uint16_t v_optionFlags_1789_; uint8_t v_suppressElabErrors_1790_; uint8_t v_checkDeprecated_1791_; uint8_t v_isRecordingDeps_1792_; lean_object* v_maxRecDepth_1793_; lean_object* v___x_1794_; lean_object* v___x_1818_; uint8_t v___x_1819_; 
v_toCold_1786_ = lean_ctor_get(v_a_1783_, 0);
v_currRecDepth_1787_ = lean_ctor_get(v_a_1783_, 1);
v_ref_1788_ = lean_ctor_get(v_a_1783_, 2);
v_optionFlags_1789_ = lean_ctor_get_uint16(v_a_1783_, sizeof(void*)*3);
v_suppressElabErrors_1790_ = lean_ctor_get_uint8(v_a_1783_, sizeof(void*)*3 + 2);
v_checkDeprecated_1791_ = lean_ctor_get_uint8(v_a_1783_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1792_ = lean_ctor_get_uint8(v_a_1783_, sizeof(void*)*3 + 4);
v_maxRecDepth_1793_ = lean_ctor_get(v_toCold_1786_, 3);
v___x_1794_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps___closed__0));
v___x_1818_ = lean_unsigned_to_nat(0u);
v___x_1819_ = lean_nat_dec_eq(v_maxRecDepth_1793_, v___x_1818_);
if (v___x_1819_ == 0)
{
uint8_t v___x_1820_; 
v___x_1820_ = lean_nat_dec_eq(v_currRecDepth_1787_, v_maxRecDepth_1793_);
if (v___x_1820_ == 0)
{
goto v___jp_1795_;
}
else
{
lean_dec_ref(v_e_1776_);
lean_dec(v_guard_x3f_1775_);
lean_dec_ref(v_w_1774_);
lean_inc(v_ref_1788_);
return l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg(v_ref_1788_);
}
}
else
{
goto v___jp_1795_;
}
v___jp_1795_:
{
lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___y_1799_; uint8_t v___y_1800_; 
v___x_1796_ = lean_unsigned_to_nat(1u);
v___x_1797_ = lean_nat_add(v_currRecDepth_1787_, v___x_1796_);
lean_inc(v_ref_1788_);
lean_inc_ref(v_toCold_1786_);
v___x_1798_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1798_, 0, v_toCold_1786_);
lean_ctor_set(v___x_1798_, 1, v___x_1797_);
lean_ctor_set(v___x_1798_, 2, v_ref_1788_);
lean_ctor_set_uint16(v___x_1798_, sizeof(void*)*3, v_optionFlags_1789_);
lean_ctor_set_uint8(v___x_1798_, sizeof(void*)*3 + 2, v_suppressElabErrors_1790_);
lean_ctor_set_uint8(v___x_1798_, sizeof(void*)*3 + 3, v_checkDeprecated_1791_);
lean_ctor_set_uint8(v___x_1798_, sizeof(void*)*3 + 4, v_isRecordingDeps_1792_);
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_1794_, v___x_1798_, v_a_1784_);
v___y_1799_ = _res.v0;
v___y_1800_ = _res.v1;
}
if (v___y_1800_ == 0)
{
lean_object* v_pre_1801_; lean_object* v___x_1802_; 
lean_dec(v___y_1799_);
v_pre_1801_ = lean_ctor_get(v_w_1774_, 0);
lean_inc_ref(v_pre_1801_);
lean_inc(v_a_1784_);
lean_inc_ref(v___x_1798_);
lean_inc(v_a_1782_);
lean_inc_ref(v_a_1781_);
lean_inc(v_a_1780_);
lean_inc_ref(v_a_1779_);
lean_inc(v_a_1778_);
lean_inc_ref(v_e_1776_);
lean_inc(v_guard_x3f_1775_);
v___x_1802_ = lean_apply_10(v_pre_1801_, v_guard_x3f_1775_, v_e_1776_, v_a_1778_, v_a_1779_, v_a_1780_, v_a_1781_, v_a_1782_, v___x_1798_, v_a_1784_, lean_box(0));
if (lean_ptr_tag(v___x_1802_) == 0)
{
lean_object* v_a_1803_; 
v_a_1803_ = lean_ctor_get(v___x_1802_, 0);
lean_inc(v_a_1803_);
lean_dec_ref_known(v___x_1802_, 1);
switch(lean_obj_tag(v_a_1803_))
{
case 0:
{
lean_object* v_e_1804_; uint8_t v_tag_1805_; 
lean_dec_ref_known(v___x_1798_, 3);
lean_dec_ref(v_e_1776_);
lean_dec(v_guard_x3f_1775_);
lean_dec_ref(v_w_1774_);
v_e_1804_ = lean_ctor_get(v_a_1803_, 0);
lean_inc_ref(v_e_1804_);
lean_dec_ref_known(v_a_1803_, 1);
v_tag_1805_ = 0;
struct lean_results_1 _res = {v_e_1804_, v_tag_1805_};
return _res;
}
case 1:
{
lean_object* v_e_1806_; lean_object* v___y_1807_; uint8_t v___y_1808_; 
lean_dec_ref(v_e_1776_);
v_e_1806_ = lean_ctor_get(v_a_1803_, 0);
lean_inc_ref(v_e_1806_);
lean_dec_ref_known(v_a_1803_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1774_, v_guard_x3f_1775_, v_e_1806_, v_a_1777_, v_a_1778_, v_a_1779_, v_a_1780_, v_a_1781_, v_a_1782_, v___x_1798_, v_a_1784_);
v___y_1807_ = _res.v0;
v___y_1808_ = _res.v1;
}
lean_dec_ref_known(v___x_1798_, 3);
struct lean_results_1 _res = {v___y_1807_, v___y_1808_};
return _res;
}
case 2:
{
lean_object* v_e_x3f_1809_; 
v_e_x3f_1809_ = lean_ctor_get(v_a_1803_, 0);
lean_inc(v_e_x3f_1809_);
lean_dec_ref_known(v_a_1803_, 1);
if (!lean_is_scalar(v_e_x3f_1809_))
{
lean_object* v_val_1812_; lean_object* v___y_1813_; uint8_t v___y_1814_; 
lean_dec_ref(v_e_1776_);
v_val_1812_ = lean_ctor_get(v_e_x3f_1809_, 0);
lean_inc(v_val_1812_);
lean_dec_ref_known(v_e_x3f_1809_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren(v_w_1774_, v_guard_x3f_1775_, v_val_1812_, v_a_1777_, v_a_1778_, v_a_1779_, v_a_1780_, v_a_1781_, v_a_1782_, v___x_1798_, v_a_1784_);
v___y_1813_ = _res.v0;
v___y_1814_ = _res.v1;
}
lean_dec_ref_known(v___x_1798_, 3);
struct lean_results_1 _res = {v___y_1813_, v___y_1814_};
return _res;
}
else
{
lean_object* v___y_1810_; uint8_t v___y_1811_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren(v_w_1774_, v_guard_x3f_1775_, v_e_1776_, v_a_1777_, v_a_1778_, v_a_1779_, v_a_1780_, v_a_1781_, v_a_1782_, v___x_1798_, v_a_1784_);
v___y_1810_ = _res.v0;
v___y_1811_ = _res.v1;
}
lean_dec_ref_known(v___x_1798_, 3);
struct lean_results_1 _res = {v___y_1810_, v___y_1811_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_a_1815_; uint8_t v_tag_1816_; 
lean_dec_ref_known(v___x_1798_, 3);
lean_dec_ref(v_e_1776_);
lean_dec(v_guard_x3f_1775_);
lean_dec_ref(v_w_1774_);
v_a_1815_ = lean_ctor_get(v___x_1802_, 0);
lean_inc(v_a_1815_);
lean_dec_ref_known(v___x_1802_, 1);
v_tag_1816_ = 1;
struct lean_results_1 _res = {v_a_1815_, v_tag_1816_};
return _res;
}
}
else
{
uint8_t v_tag_1817_; 
lean_dec_ref_known(v___x_1798_, 3);
lean_dec_ref(v_e_1776_);
lean_dec(v_guard_x3f_1775_);
lean_dec_ref(v_w_1774_);
v_tag_1817_ = 1;
struct lean_results_1 _res = {v___y_1799_, v_tag_1817_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(lean_object* v_w_1823_, lean_object* v_guard_x3f_1824_, lean_object* v_e_1825_, lean_object* v_a_1826_, lean_object* v_a_1827_, lean_object* v_a_1828_, lean_object* v_a_1829_, lean_object* v_a_1830_, lean_object* v_a_1831_, lean_object* v_a_1832_, lean_object* v_a_1833_){
_start:
{
if (lean_obj_tag(v_guard_x3f_1824_) == 1)
{
lean_object* v_val_1835_; lean_object* v___x_1836_; lean_object* v___y_1837_; uint8_t v___y_1838_; 
v_val_1835_ = lean_ctor_get(v_guard_x3f_1824_, 0);
v___x_1836_ = lean_box(0);
lean_inc_ref(v_e_1825_);
lean_inc_ref(v_w_1823_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1823_, v___x_1836_, v_e_1825_, v_a_1826_, v_a_1827_, v_a_1828_, v_a_1829_, v_a_1830_, v_a_1831_, v_a_1832_, v_a_1833_);
v___y_1837_ = _res.v0;
v___y_1838_ = _res.v1;
}
if (v___y_1838_ == 0)
{
uint8_t v___x_1839_; 
v___x_1839_ = lean_expr_eqv(v___y_1837_, v_e_1825_);
if (v___x_1839_ == 0)
{
lean_object* v___x_1840_; 
lean_inc(v_val_1835_);
lean_inc(v_a_1833_);
lean_inc_ref(v_a_1832_);
lean_inc(v_a_1831_);
lean_inc_ref(v_a_1830_);
lean_inc(v___y_1837_);
v___x_1840_ = lean_apply_6(v_val_1835_, v___y_1837_, v_a_1830_, v_a_1831_, v_a_1832_, v_a_1833_, lean_box(0));
if (lean_ptr_tag(v___x_1840_) == 0)
{
lean_object* v_a_1841_; 
v_a_1841_ = lean_ctor_get(v___x_1840_, 0);
lean_inc(v_a_1841_);
lean_dec_ref_known(v___x_1840_, 1);
if (!lean_is_scalar(v_a_1841_))
{
lean_dec_ref_known(v_a_1841_, 1);
lean_dec(v___y_1837_);
return l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps(v_w_1823_, v_guard_x3f_1824_, v_e_1825_, v_a_1826_, v_a_1827_, v_a_1828_, v_a_1829_, v_a_1830_, v_a_1831_, v_a_1832_, v_a_1833_);
}
else
{
uint8_t v_tag_1842_; 
lean_dec_ref_known(v_guard_x3f_1824_, 1);
lean_dec_ref(v_e_1825_);
lean_dec_ref(v_w_1823_);
v_tag_1842_ = 0;
struct lean_results_1 _res = {v___y_1837_, v_tag_1842_};
return _res;
}
}
else
{
lean_object* v_a_1845_; uint8_t v_tag_1846_; 
lean_dec(v___y_1837_);
lean_dec_ref_known(v_guard_x3f_1824_, 1);
lean_dec_ref(v_e_1825_);
lean_dec_ref(v_w_1823_);
v_a_1845_ = lean_ctor_get(v___x_1840_, 0);
lean_inc(v_a_1845_);
lean_dec_ref_known(v___x_1840_, 1);
v_tag_1846_ = 1;
struct lean_results_1 _res = {v_a_1845_, v_tag_1846_};
return _res;
}
}
else
{
uint8_t v_tag_1847_; 
lean_dec(v___y_1837_);
lean_dec_ref_known(v_guard_x3f_1824_, 1);
lean_dec_ref(v_w_1823_);
v_tag_1847_ = 0;
struct lean_results_1 _res = {v_e_1825_, v_tag_1847_};
return _res;
}
}
else
{
lean_dec_ref_known(v_guard_x3f_1824_, 1);
lean_dec_ref(v_e_1825_);
lean_dec_ref(v_w_1823_);
struct lean_results_1 _res = {v___y_1837_, v___y_1838_};
return _res;
}
}
else
{
lean_object* v___x_1848_; lean_object* v___x_1849_; 
lean_dec(v_guard_x3f_1824_);
v___x_1848_ = lean_st_ref_get(v_a_1826_);
v___x_1849_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0___redArg(v___x_1848_, v_e_1825_);
lean_dec(v___x_1848_);
if (!lean_is_scalar(v___x_1849_))
{
lean_object* v_val_1857_; uint8_t v_tag_1858_; 
lean_dec_ref(v_e_1825_);
lean_dec_ref(v_w_1823_);
v_val_1857_ = lean_ctor_get(v___x_1849_, 0);
lean_inc(v_val_1857_);
lean_dec_ref_known(v___x_1849_, 1);
v_tag_1858_ = 0;
struct lean_results_1 _res = {v_val_1857_, v_tag_1858_};
return _res;
}
else
{
lean_object* v___x_1850_; lean_object* v___y_1851_; uint8_t v___y_1852_; 
v___x_1850_ = lean_box(0);
lean_inc_ref(v_e_1825_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps(v_w_1823_, v___x_1850_, v_e_1825_, v_a_1826_, v_a_1827_, v_a_1828_, v_a_1829_, v_a_1830_, v_a_1831_, v_a_1832_, v_a_1833_);
v___y_1851_ = _res.v0;
v___y_1852_ = _res.v1;
}
if (v___y_1852_ == 0)
{
lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; uint8_t v_tag_1856_; 
v___x_1853_ = lean_st_ref_take(v_a_1826_);
lean_inc(v___y_1851_);
v___x_1854_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1___redArg(v___x_1853_, v_e_1825_, v___y_1851_);
v___x_1855_ = lean_st_ref_put(v_a_1826_, v___x_1854_);
v_tag_1856_ = 0;
struct lean_results_1 _res = {v___y_1851_, v_tag_1856_};
return _res;
}
else
{
lean_dec_ref(v_e_1825_);
struct lean_results_1 _res = {v___y_1851_, v___y_1852_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall(lean_object* v_w_1859_, lean_object* v_guard_x3f_1860_, lean_object* v_fvars_1861_, lean_object* v_e_1862_, lean_object* v_a_1863_, lean_object* v_a_1864_, lean_object* v_a_1865_, lean_object* v_a_1866_, lean_object* v_a_1867_, lean_object* v_a_1868_, lean_object* v_a_1869_, lean_object* v_a_1870_){
_start:
{
if (lean_ptr_tag(v_e_1862_) == 7)
{
lean_object* v_binderName_1872_; lean_object* v_binderType_1873_; lean_object* v_body_1874_; uint8_t v_binderInfo_1875_; lean_object* v_localInstances_1876_; lean_object* v_eInst_1877_; lean_object* v___f_1878_; lean_object* v_dGuard_x3f_1879_; lean_object* v___x_1880_; lean_object* v___f_1881_; lean_object* v___x_1882_; lean_object* v___y_1883_; uint8_t v___y_1884_; 
v_binderName_1872_ = lean_ctor_get(v_e_1862_, 0);
lean_inc(v_binderName_1872_);
v_binderType_1873_ = lean_ctor_get(v_e_1862_, 1);
lean_inc_ref(v_binderType_1873_);
v_body_1874_ = lean_ctor_get(v_e_1862_, 2);
lean_inc_ref(v_body_1874_);
v_binderInfo_1875_ = lean_ctor_get_uint8(v_e_1862_, sizeof(void*)*3 + 8);
v_localInstances_1876_ = lean_ctor_get(v_a_1867_, 3);
v_eInst_1877_ = lean_expr_instantiate_rev(v_e_1862_, v_fvars_1861_);
lean_dec_ref_known(v_e_1862_, 3);
lean_inc_ref_n(v_fvars_1861_, 2);
v___f_1878_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1878_, 0, v_fvars_1861_);
lean_closure_set(v___f_1878_, 1, v_eInst_1877_);
lean_inc(v_guard_x3f_1860_);
v_dGuard_x3f_1879_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_1860_, v___f_1878_);
v___x_1880_ = lean_array_get_size(v_localInstances_1876_);
lean_inc_ref(v_w_1859_);
v___f_1881_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__1___boxed), 15, 5);
lean_closure_set(v___f_1881_, 0, v_fvars_1861_);
lean_closure_set(v___f_1881_, 1, v_w_1859_);
lean_closure_set(v___f_1881_, 2, v_guard_x3f_1860_);
lean_closure_set(v___f_1881_, 3, v_body_1874_);
lean_closure_set(v___f_1881_, 4, v___x_1880_);
v___x_1882_ = lean_expr_instantiate_rev(v_binderType_1873_, v_fvars_1861_);
lean_dec_ref(v_fvars_1861_);
lean_dec_ref(v_binderType_1873_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1859_, v_dGuard_x3f_1879_, v___x_1882_, v_a_1863_, v_a_1864_, v_a_1865_, v_a_1866_, v_a_1867_, v_a_1868_, v_a_1869_, v_a_1870_);
v___y_1883_ = _res.v0;
v___y_1884_ = _res.v1;
}
if (v___y_1884_ == 0)
{
uint8_t v___x_1885_; 
v___x_1885_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17___redArg(v_binderName_1872_, v_binderInfo_1875_, v___y_1883_, v___f_1881_, v___x_1885_, v_a_1863_, v_a_1864_, v_a_1865_, v_a_1866_, v_a_1867_, v_a_1868_, v_a_1869_, v_a_1870_);
}
else
{
lean_dec_ref(v___f_1881_);
lean_dec(v_binderName_1872_);
struct lean_results_1 _res = {v___y_1883_, v___y_1884_};
return _res;
}
}
else
{
lean_object* v_rebuild_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___y_1891_; uint8_t v___y_1892_; 
lean_inc_ref(v_fvars_1861_);
lean_inc_ref_n(v_w_1859_, 2);
v_rebuild_1888_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__2___boxed), 8, 2);
lean_closure_set(v_rebuild_1888_, 0, v_w_1859_);
lean_closure_set(v_rebuild_1888_, 1, v_fvars_1861_);
lean_inc(v_guard_x3f_1860_);
v___x_1889_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_guard_x3f_1860_, v_rebuild_1888_);
v___x_1890_ = lean_expr_instantiate_rev(v_e_1862_, v_fvars_1861_);
lean_dec_ref(v_e_1862_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1859_, v___x_1889_, v___x_1890_, v_a_1863_, v_a_1864_, v_a_1865_, v_a_1866_, v_a_1867_, v_a_1868_, v_a_1869_, v_a_1870_);
v___y_1891_ = _res.v0;
v___y_1892_ = _res.v1;
}
if (v___y_1892_ == 0)
{
lean_object* v___y_1893_; uint8_t v___y_1894_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__2(v_w_1859_, v_fvars_1861_, v___y_1891_, v_a_1867_, v_a_1868_, v_a_1869_, v_a_1870_);
v___y_1893_ = _res.v0;
v___y_1894_ = _res.v1;
}
lean_dec_ref(v_fvars_1861_);
if (v___y_1894_ == 0)
{
return l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1859_, v_guard_x3f_1860_, v___y_1893_, v_a_1863_, v_a_1864_, v_a_1865_, v_a_1866_, v_a_1867_, v_a_1868_, v_a_1869_, v_a_1870_);
}
else
{
lean_dec(v_guard_x3f_1860_);
lean_dec_ref(v_w_1859_);
struct lean_results_1 _res = {v___y_1893_, v___y_1894_};
return _res;
}
}
else
{
lean_dec_ref(v_fvars_1861_);
lean_dec(v_guard_x3f_1860_);
lean_dec_ref(v_w_1859_);
struct lean_results_1 _res = {v___y_1891_, v___y_1892_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___boxed(lean_object* v_w_1897_, lean_object* v_guard_x3f_1898_, lean_object* v_fvars_1899_, lean_object* v_e_1900_, lean_object* v_a_1901_, lean_object* v_a_1902_, lean_object* v_a_1903_, lean_object* v_a_1904_, lean_object* v_a_1905_, lean_object* v_a_1906_, lean_object* v_a_1907_, lean_object* v_a_1908_, lean_object* v_a_1909_){
_start:
{
lean_object* v_res_1910_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall(v_w_1897_, v_guard_x3f_1898_, v_fvars_1899_, v_e_1900_, v_a_1901_, v_a_1902_, v_a_1903_, v_a_1904_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_);
v_res_1910_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1910_, 0, _res.v0);
}
lean_dec(v_a_1908_);
lean_dec_ref(v_a_1907_);
lean_dec(v_a_1906_);
lean_dec_ref(v_a_1905_);
lean_dec(v_a_1904_);
lean_dec_ref(v_a_1903_);
lean_dec(v_a_1902_);
lean_dec(v_a_1901_);
return v_res_1910_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___lam__1(lean_object* v_fvars_1911_, lean_object* v_w_1912_, lean_object* v_guard_x3f_1913_, lean_object* v_body_1914_, lean_object* v___x_1915_, lean_object* v_x_1916_, lean_object* v___y_1917_, lean_object* v___y_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_, lean_object* v___y_1921_, lean_object* v___y_1922_, lean_object* v___y_1923_, lean_object* v___y_1924_){
_start:
{
lean_object* v___x_1926_; lean_object* v___x_1927_; 
v___x_1926_ = lean_array_push(v_fvars_1911_, v_x_1916_);
v___x_1927_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitForall___boxed), 13, 4);
lean_closure_set(v___x_1927_, 0, v_w_1912_);
lean_closure_set(v___x_1927_, 1, v_guard_x3f_1913_);
lean_closure_set(v___x_1927_, 2, v___x_1926_);
lean_closure_set(v___x_1927_, 3, v_body_1914_);
return l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_withCacheBelowBinder___redArg(v___x_1915_, v___x_1927_, v___y_1917_, v___y_1918_, v___y_1919_, v___y_1920_, v___y_1921_, v___y_1922_, v___y_1923_, v___y_1924_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded___boxed(lean_object* v_w_1930_, lean_object* v_guard_x3f_1931_, lean_object* v_f_1932_, lean_object* v_args_1933_, lean_object* v_a_1934_, lean_object* v_a_1935_, lean_object* v_a_1936_, lean_object* v_a_1937_, lean_object* v_a_1938_, lean_object* v_a_1939_, lean_object* v_a_1940_, lean_object* v_a_1941_, lean_object* v_a_1942_){
_start:
{
lean_object* v_res_1943_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded(v_w_1930_, v_guard_x3f_1931_, v_f_1932_, v_args_1933_, v_a_1934_, v_a_1935_, v_a_1936_, v_a_1937_, v_a_1938_, v_a_1939_, v_a_1940_, v_a_1941_);
v_res_1943_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1943_, 0, _res.v0);
}
lean_dec(v_a_1941_);
lean_dec_ref(v_a_1940_);
lean_dec(v_a_1939_);
lean_dec_ref(v_a_1938_);
lean_dec(v_a_1937_);
lean_dec_ref(v_a_1936_);
lean_dec(v_a_1935_);
lean_dec(v_a_1934_);
return v_res_1943_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost___boxed(lean_object* v_w_1944_, lean_object* v_guard_x3f_1945_, lean_object* v_e_1946_, lean_object* v_a_1947_, lean_object* v_a_1948_, lean_object* v_a_1949_, lean_object* v_a_1950_, lean_object* v_a_1951_, lean_object* v_a_1952_, lean_object* v_a_1953_, lean_object* v_a_1954_, lean_object* v_a_1955_){
_start:
{
lean_object* v_res_1956_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitPost(v_w_1944_, v_guard_x3f_1945_, v_e_1946_, v_a_1947_, v_a_1948_, v_a_1949_, v_a_1950_, v_a_1951_, v_a_1952_, v_a_1953_, v_a_1954_);
v_res_1956_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1956_, 0, _res.v0);
}
lean_dec(v_a_1954_);
lean_dec_ref(v_a_1953_);
lean_dec(v_a_1952_);
lean_dec_ref(v_a_1951_);
lean_dec(v_a_1950_);
lean_dec_ref(v_a_1949_);
lean_dec(v_a_1948_);
lean_dec(v_a_1947_);
return v_res_1956_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps___boxed(lean_object* v_w_1957_, lean_object* v_guard_x3f_1958_, lean_object* v_e_1959_, lean_object* v_a_1960_, lean_object* v_a_1961_, lean_object* v_a_1962_, lean_object* v_a_1963_, lean_object* v_a_1964_, lean_object* v_a_1965_, lean_object* v_a_1966_, lean_object* v_a_1967_, lean_object* v_a_1968_){
_start:
{
lean_object* v_res_1969_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps(v_w_1957_, v_guard_x3f_1958_, v_e_1959_, v_a_1960_, v_a_1961_, v_a_1962_, v_a_1963_, v_a_1964_, v_a_1965_, v_a_1966_, v_a_1967_);
v_res_1969_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1969_, 0, _res.v0);
}
lean_dec(v_a_1967_);
lean_dec_ref(v_a_1966_);
lean_dec(v_a_1965_);
lean_dec_ref(v_a_1964_);
lean_dec(v_a_1963_);
lean_dec_ref(v_a_1962_);
lean_dec(v_a_1961_);
lean_dec(v_a_1960_);
return v_res_1969_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___redArg___boxed(lean_object** _args){
lean_object* v_guard_x3f_1970_ = _args[0];
lean_object* v_a_1971_ = _args[1];
lean_object* v_args_1972_ = _args[2];
lean_object* v_w_1973_ = _args[3];
lean_object* v_upperBound_1974_ = _args[4];
lean_object* v_infosNew_1975_ = _args[5];
lean_object* v_a_1976_ = _args[6];
lean_object* v_b_1977_ = _args[7];
lean_object* v___y_1978_ = _args[8];
lean_object* v___y_1979_ = _args[9];
lean_object* v___y_1980_ = _args[10];
lean_object* v___y_1981_ = _args[11];
lean_object* v___y_1982_ = _args[12];
lean_object* v___y_1983_ = _args[13];
lean_object* v___y_1984_ = _args[14];
lean_object* v___y_1985_ = _args[15];
lean_object* v___y_1986_ = _args[16];
_start:
{
lean_object* v_res_1987_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___redArg(v_guard_x3f_1970_, v_a_1971_, v_args_1972_, v_w_1973_, v_upperBound_1974_, v_infosNew_1975_, v_a_1976_, v_b_1977_, v___y_1978_, v___y_1979_, v___y_1980_, v___y_1981_, v___y_1982_, v___y_1983_, v___y_1984_, v___y_1985_);
v_res_1987_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1987_, 0, _res.v0);
}
lean_dec(v___y_1985_);
lean_dec_ref(v___y_1984_);
lean_dec(v___y_1983_);
lean_dec_ref(v___y_1982_);
lean_dec(v___y_1981_);
lean_dec_ref(v___y_1980_);
lean_dec(v___y_1979_);
lean_dec(v___y_1978_);
lean_dec_ref(v_infosNew_1975_);
lean_dec(v_upperBound_1974_);
lean_dec_ref(v_args_1972_);
return v_res_1987_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit___boxed(lean_object* v_w_1988_, lean_object* v_guard_x3f_1989_, lean_object* v_e_1990_, lean_object* v_a_1991_, lean_object* v_a_1992_, lean_object* v_a_1993_, lean_object* v_a_1994_, lean_object* v_a_1995_, lean_object* v_a_1996_, lean_object* v_a_1997_, lean_object* v_a_1998_, lean_object* v_a_1999_){
_start:
{
lean_object* v_res_2000_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v_w_1988_, v_guard_x3f_1989_, v_e_1990_, v_a_1991_, v_a_1992_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
v_res_2000_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2000_, 0, _res.v0);
}
lean_dec(v_a_1998_);
lean_dec_ref(v_a_1997_);
lean_dec(v_a_1996_);
lean_dec_ref(v_a_1995_);
lean_dec(v_a_1994_);
lean_dec_ref(v_a_1993_);
lean_dec(v_a_1992_);
lean_dec(v_a_1991_);
return v_res_2000_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren___boxed(lean_object* v_w_2001_, lean_object* v_guard_x3f_2002_, lean_object* v_e_2003_, lean_object* v_a_2004_, lean_object* v_a_2005_, lean_object* v_a_2006_, lean_object* v_a_2007_, lean_object* v_a_2008_, lean_object* v_a_2009_, lean_object* v_a_2010_, lean_object* v_a_2011_, lean_object* v_a_2012_){
_start:
{
lean_object* v_res_2013_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitChildren(v_w_2001_, v_guard_x3f_2002_, v_e_2003_, v_a_2004_, v_a_2005_, v_a_2006_, v_a_2007_, v_a_2008_, v_a_2009_, v_a_2010_, v_a_2011_);
v_res_2013_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2013_, 0, _res.v0);
}
lean_dec(v_a_2011_);
lean_dec_ref(v_a_2010_);
lean_dec(v_a_2009_);
lean_dec_ref(v_a_2008_);
lean_dec(v_a_2007_);
lean_dec_ref(v_a_2006_);
lean_dec(v_a_2005_);
lean_dec(v_a_2004_);
return v_res_2013_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12___redArg___boxed(lean_object* v_guard_x3f_2014_, lean_object* v_a_2015_, lean_object* v_w_2016_, lean_object* v___x_2017_, lean_object* v_upperBound_2018_, lean_object* v_a_2019_, lean_object* v_b_2020_, lean_object* v___y_2021_, lean_object* v___y_2022_, lean_object* v___y_2023_, lean_object* v___y_2024_, lean_object* v___y_2025_, lean_object* v___y_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_, lean_object* v___y_2029_){
_start:
{
lean_object* v_res_2030_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12___redArg(v_guard_x3f_2014_, v_a_2015_, v_w_2016_, v___x_2017_, v_upperBound_2018_, v_a_2019_, v_b_2020_, v___y_2021_, v___y_2022_, v___y_2023_, v___y_2024_, v___y_2025_, v___y_2026_, v___y_2027_, v___y_2028_);
v_res_2030_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2030_, 0, _res.v0);
}
lean_dec(v___y_2028_);
lean_dec_ref(v___y_2027_);
lean_dec(v___y_2026_);
lean_dec_ref(v___y_2025_);
lean_dec(v___y_2024_);
lean_dec_ref(v___y_2023_);
lean_dec(v___y_2022_);
lean_dec(v___y_2021_);
lean_dec(v_upperBound_2018_);
lean_dec_ref(v___x_2017_);
return v_res_2030_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___redArg___boxed(lean_object* v_guard_x3f_2031_, lean_object* v_w_2032_, lean_object* v_a_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_, lean_object* v___y_2039_, lean_object* v___y_2040_, lean_object* v___y_2041_, lean_object* v___y_2042_){
_start:
{
lean_object* v_res_2043_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___redArg(v_guard_x3f_2031_, v_w_2032_, v_a_2033_, v___y_2034_, v___y_2035_, v___y_2036_, v___y_2037_, v___y_2038_, v___y_2039_, v___y_2040_, v___y_2041_);
v_res_2043_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2043_, 0, _res.v0);
}
lean_dec(v___y_2041_);
lean_dec_ref(v___y_2040_);
lean_dec(v___y_2039_);
lean_dec_ref(v___y_2038_);
lean_dec(v___y_2037_);
lean_dec_ref(v___y_2036_);
lean_dec(v___y_2035_);
lean_dec(v___y_2034_);
return v_res_2043_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp___boxed(lean_object* v_w_2044_, lean_object* v_guard_x3f_2045_, lean_object* v_e_2046_, lean_object* v_a_2047_, lean_object* v_a_2048_, lean_object* v_a_2049_, lean_object* v_a_2050_, lean_object* v_a_2051_, lean_object* v_a_2052_, lean_object* v_a_2053_, lean_object* v_a_2054_, lean_object* v_a_2055_){
_start:
{
lean_object* v_res_2056_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp(v_w_2044_, v_guard_x3f_2045_, v_e_2046_, v_a_2047_, v_a_2048_, v_a_2049_, v_a_2050_, v_a_2051_, v_a_2052_, v_a_2053_, v_a_2054_);
v_res_2056_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2056_, 0, _res.v0);
}
lean_dec(v_a_2054_);
lean_dec_ref(v_a_2053_);
lean_dec(v_a_2052_);
lean_dec_ref(v_a_2051_);
lean_dec(v_a_2050_);
lean_dec_ref(v_a_2049_);
lean_dec(v_a_2048_);
lean_dec(v_a_2047_);
lean_dec_ref(v_e_2046_);
return v_res_2056_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3(lean_object* v_00_u03b1_2057_, lean_object* v_ref_2058_, lean_object* v___y_2059_, lean_object* v___y_2060_, lean_object* v___y_2061_, lean_object* v___y_2062_, lean_object* v___y_2063_, lean_object* v___y_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___redArg(v_ref_2058_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3___boxed(lean_object* v_00_u03b1_2070_, lean_object* v_ref_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_, lean_object* v___y_2078_, lean_object* v___y_2079_, lean_object* v___y_2080_){
_start:
{
lean_object* v_res_2081_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitSteps_spec__3(v_00_u03b1_2070_, v_ref_2071_, v___y_2072_, v___y_2073_, v___y_2074_, v___y_2075_, v___y_2076_, v___y_2077_, v___y_2078_, v___y_2079_);
v_res_2081_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2081_, 0, _res.v0);
}
lean_dec(v___y_2079_);
lean_dec_ref(v___y_2078_);
lean_dec(v___y_2077_);
lean_dec_ref(v___y_2076_);
lean_dec(v___y_2075_);
lean_dec_ref(v___y_2074_);
lean_dec(v___y_2073_);
lean_dec(v___y_2072_);
return v_res_2081_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15(lean_object* v_00_u03b1_2082_, lean_object* v_name_2083_, lean_object* v_type_2084_, lean_object* v_val_2085_, lean_object* v_k_2086_, uint8_t v_nondep_2087_, uint8_t v_kind_2088_, lean_object* v___y_2089_, lean_object* v___y_2090_, lean_object* v___y_2091_, lean_object* v___y_2092_, lean_object* v___y_2093_, lean_object* v___y_2094_, lean_object* v___y_2095_, lean_object* v___y_2096_){
_start:
{
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___redArg(v_name_2083_, v_type_2084_, v_val_2085_, v_k_2086_, v_nondep_2087_, v_kind_2088_, v___y_2089_, v___y_2090_, v___y_2091_, v___y_2092_, v___y_2093_, v___y_2094_, v___y_2095_, v___y_2096_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15___boxed(lean_object* v_00_u03b1_2100_, lean_object* v_name_2101_, lean_object* v_type_2102_, lean_object* v_val_2103_, lean_object* v_k_2104_, lean_object* v_nondep_2105_, lean_object* v_kind_2106_, lean_object* v___y_2107_, lean_object* v___y_2108_, lean_object* v___y_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_, lean_object* v___y_2115_){
_start:
{
uint8_t v_nondep_boxed_2116_; uint8_t v_kind_boxed_2117_; lean_object* v_res_2118_; 
v_nondep_boxed_2116_ = lean_unbox(v_nondep_2105_);
v_kind_boxed_2117_ = lean_unbox(v_kind_2106_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLet_spec__15(v_00_u03b1_2100_, v_name_2101_, v_type_2102_, v_val_2103_, v_k_2104_, v_nondep_boxed_2116_, v_kind_boxed_2117_, v___y_2107_, v___y_2108_, v___y_2109_, v___y_2110_, v___y_2111_, v___y_2112_, v___y_2113_, v___y_2114_);
v_res_2118_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2118_, 0, _res.v0);
}
lean_dec(v___y_2114_);
lean_dec_ref(v___y_2113_);
lean_dec(v___y_2112_);
lean_dec_ref(v___y_2111_);
lean_dec(v___y_2110_);
lean_dec_ref(v___y_2109_);
lean_dec(v___y_2108_);
lean_dec(v___y_2107_);
return v_res_2118_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17(lean_object* v_00_u03b1_2119_, lean_object* v_name_2120_, uint8_t v_bi_2121_, lean_object* v_type_2122_, lean_object* v_k_2123_, uint8_t v_kind_2124_, lean_object* v___y_2125_, lean_object* v___y_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_, lean_object* v___y_2129_, lean_object* v___y_2130_, lean_object* v___y_2131_, lean_object* v___y_2132_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17___redArg(v_name_2120_, v_bi_2121_, v_type_2122_, v_k_2123_, v_kind_2124_, v___y_2125_, v___y_2126_, v___y_2127_, v___y_2128_, v___y_2129_, v___y_2130_, v___y_2131_, v___y_2132_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17___boxed(lean_object* v_00_u03b1_2136_, lean_object* v_name_2137_, lean_object* v_bi_2138_, lean_object* v_type_2139_, lean_object* v_k_2140_, lean_object* v_kind_2141_, lean_object* v___y_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_, lean_object* v___y_2148_, lean_object* v___y_2149_, lean_object* v___y_2150_){
_start:
{
uint8_t v_bi_boxed_2151_; uint8_t v_kind_boxed_2152_; lean_object* v_res_2153_; 
v_bi_boxed_2151_ = lean_unbox(v_bi_2138_);
v_kind_boxed_2152_ = lean_unbox(v_kind_2141_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitLambda_spec__17(v_00_u03b1_2136_, v_name_2137_, v_bi_boxed_2151_, v_type_2139_, v_k_2140_, v_kind_boxed_2152_, v___y_2142_, v___y_2143_, v___y_2144_, v___y_2145_, v___y_2146_, v___y_2147_, v___y_2148_, v___y_2149_);
v_res_2153_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2153_, 0, _res.v0);
}
lean_dec(v___y_2149_);
lean_dec_ref(v___y_2148_);
lean_dec(v___y_2147_);
lean_dec_ref(v___y_2146_);
lean_dec(v___y_2145_);
lean_dec_ref(v___y_2144_);
lean_dec(v___y_2143_);
lean_dec(v___y_2142_);
return v_res_2153_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0(lean_object* v_00_u03b2_2154_, lean_object* v_m_2155_, lean_object* v_a_2156_){
_start:
{
lean_object* v___x_2157_; 
v___x_2157_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0___redArg(v_m_2155_, v_a_2156_);
return v___x_2157_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0___boxed(lean_object* v_00_u03b2_2158_, lean_object* v_m_2159_, lean_object* v_a_2160_){
_start:
{
lean_object* v_res_2161_; 
v_res_2161_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0(v_00_u03b2_2158_, v_m_2159_, v_a_2160_);
lean_dec_ref(v_a_2160_);
lean_dec_ref(v_m_2159_);
return v_res_2161_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1(lean_object* v_00_u03b2_2162_, lean_object* v_m_2163_, lean_object* v_a_2164_, lean_object* v_b_2165_){
_start:
{
lean_object* v___x_2166_; 
v___x_2166_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1___redArg(v_m_2163_, v_a_2164_, v_b_2165_);
return v___x_2166_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9(lean_object* v_xs_2167_, lean_object* v_ys_2168_, lean_object* v_hsz_2169_, lean_object* v_x_2170_, lean_object* v_x_2171_){
_start:
{
uint8_t v___x_2172_; 
v___x_2172_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___redArg(v_xs_2167_, v_ys_2168_, v_x_2170_);
return v___x_2172_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9___boxed(lean_object* v_xs_2173_, lean_object* v_ys_2174_, lean_object* v_hsz_2175_, lean_object* v_x_2176_, lean_object* v_x_2177_){
_start:
{
uint8_t v_res_2178_; lean_object* v_r_2179_; 
v_res_2178_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__9(v_xs_2173_, v_ys_2174_, v_hsz_2175_, v_x_2176_, v_x_2177_);
lean_dec_ref(v_ys_2174_);
lean_dec_ref(v_xs_2173_);
v_r_2179_ = lean_box(v_res_2178_);
return v_r_2179_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10(lean_object* v_guard_x3f_2180_, lean_object* v_a_2181_, lean_object* v_args_2182_, lean_object* v_w_2183_, lean_object* v_upperBound_2184_, lean_object* v_infosNew_2185_, lean_object* v_inst_2186_, lean_object* v_R_2187_, lean_object* v_a_2188_, lean_object* v_b_2189_, lean_object* v_c_2190_, lean_object* v___y_2191_, lean_object* v___y_2192_, lean_object* v___y_2193_, lean_object* v___y_2194_, lean_object* v___y_2195_, lean_object* v___y_2196_, lean_object* v___y_2197_, lean_object* v___y_2198_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___redArg(v_guard_x3f_2180_, v_a_2181_, v_args_2182_, v_w_2183_, v_upperBound_2184_, v_infosNew_2185_, v_a_2188_, v_b_2189_, v___y_2191_, v___y_2192_, v___y_2193_, v___y_2194_, v___y_2195_, v___y_2196_, v___y_2197_, v___y_2198_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10___boxed(lean_object** _args){
lean_object* v_guard_x3f_2202_ = _args[0];
lean_object* v_a_2203_ = _args[1];
lean_object* v_args_2204_ = _args[2];
lean_object* v_w_2205_ = _args[3];
lean_object* v_upperBound_2206_ = _args[4];
lean_object* v_infosNew_2207_ = _args[5];
lean_object* v_inst_2208_ = _args[6];
lean_object* v_R_2209_ = _args[7];
lean_object* v_a_2210_ = _args[8];
lean_object* v_b_2211_ = _args[9];
lean_object* v_c_2212_ = _args[10];
lean_object* v___y_2213_ = _args[11];
lean_object* v___y_2214_ = _args[12];
lean_object* v___y_2215_ = _args[13];
lean_object* v___y_2216_ = _args[14];
lean_object* v___y_2217_ = _args[15];
lean_object* v___y_2218_ = _args[16];
lean_object* v___y_2219_ = _args[17];
lean_object* v___y_2220_ = _args[18];
lean_object* v___y_2221_ = _args[19];
_start:
{
lean_object* v_res_2222_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitApp_spec__10(v_guard_x3f_2202_, v_a_2203_, v_args_2204_, v_w_2205_, v_upperBound_2206_, v_infosNew_2207_, v_inst_2208_, v_R_2209_, v_a_2210_, v_b_2211_, v_c_2212_, v___y_2213_, v___y_2214_, v___y_2215_, v___y_2216_, v___y_2217_, v___y_2218_, v___y_2219_, v___y_2220_);
v_res_2222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2222_, 0, _res.v0);
}
lean_dec(v___y_2220_);
lean_dec_ref(v___y_2219_);
lean_dec(v___y_2218_);
lean_dec_ref(v___y_2217_);
lean_dec(v___y_2216_);
lean_dec_ref(v___y_2215_);
lean_dec(v___y_2214_);
lean_dec(v___y_2213_);
lean_dec_ref(v_infosNew_2207_);
lean_dec(v_upperBound_2206_);
lean_dec_ref(v_args_2204_);
return v_res_2222_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12(lean_object* v_guard_x3f_2223_, lean_object* v_a_2224_, lean_object* v_w_2225_, lean_object* v___x_2226_, lean_object* v_upperBound_2227_, lean_object* v_inst_2228_, lean_object* v_R_2229_, lean_object* v_a_2230_, lean_object* v_b_2231_, lean_object* v_c_2232_, lean_object* v___y_2233_, lean_object* v___y_2234_, lean_object* v___y_2235_, lean_object* v___y_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12___redArg(v_guard_x3f_2223_, v_a_2224_, v_w_2225_, v___x_2226_, v_upperBound_2227_, v_a_2230_, v_b_2231_, v___y_2233_, v___y_2234_, v___y_2235_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12___boxed(lean_object** _args){
lean_object* v_guard_x3f_2244_ = _args[0];
lean_object* v_a_2245_ = _args[1];
lean_object* v_w_2246_ = _args[2];
lean_object* v___x_2247_ = _args[3];
lean_object* v_upperBound_2248_ = _args[4];
lean_object* v_inst_2249_ = _args[5];
lean_object* v_R_2250_ = _args[6];
lean_object* v_a_2251_ = _args[7];
lean_object* v_b_2252_ = _args[8];
lean_object* v_c_2253_ = _args[9];
lean_object* v___y_2254_ = _args[10];
lean_object* v___y_2255_ = _args[11];
lean_object* v___y_2256_ = _args[12];
lean_object* v___y_2257_ = _args[13];
lean_object* v___y_2258_ = _args[14];
lean_object* v___y_2259_ = _args[15];
lean_object* v___y_2260_ = _args[16];
lean_object* v___y_2261_ = _args[17];
lean_object* v___y_2262_ = _args[18];
_start:
{
lean_object* v_res_2263_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__12(v_guard_x3f_2244_, v_a_2245_, v_w_2246_, v___x_2247_, v_upperBound_2248_, v_inst_2249_, v_R_2250_, v_a_2251_, v_b_2252_, v_c_2253_, v___y_2254_, v___y_2255_, v___y_2256_, v___y_2257_, v___y_2258_, v___y_2259_, v___y_2260_, v___y_2261_);
v_res_2263_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2263_, 0, _res.v0);
}
lean_dec(v___y_2261_);
lean_dec_ref(v___y_2260_);
lean_dec(v___y_2259_);
lean_dec_ref(v___y_2258_);
lean_dec(v___y_2257_);
lean_dec_ref(v___y_2256_);
lean_dec(v___y_2255_);
lean_dec(v___y_2254_);
lean_dec(v_upperBound_2248_);
lean_dec_ref(v___x_2247_);
return v_res_2263_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13(lean_object* v_guard_x3f_2264_, lean_object* v_w_2265_, lean_object* v_inst_2266_, lean_object* v_a_2267_, lean_object* v___y_2268_, lean_object* v___y_2269_, lean_object* v___y_2270_, lean_object* v___y_2271_, lean_object* v___y_2272_, lean_object* v___y_2273_, lean_object* v___y_2274_, lean_object* v___y_2275_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___redArg(v_guard_x3f_2264_, v_w_2265_, v_a_2267_, v___y_2268_, v___y_2269_, v___y_2270_, v___y_2271_, v___y_2272_, v___y_2273_, v___y_2274_, v___y_2275_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13___boxed(lean_object* v_guard_x3f_2279_, lean_object* v_w_2280_, lean_object* v_inst_2281_, lean_object* v_a_2282_, lean_object* v___y_2283_, lean_object* v___y_2284_, lean_object* v___y_2285_, lean_object* v___y_2286_, lean_object* v___y_2287_, lean_object* v___y_2288_, lean_object* v___y_2289_, lean_object* v___y_2290_, lean_object* v___y_2291_){
_start:
{
lean_object* v_res_2292_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visitAppGuarded_spec__13(v_guard_x3f_2279_, v_w_2280_, v_inst_2281_, v_a_2282_, v___y_2283_, v___y_2284_, v___y_2285_, v___y_2286_, v___y_2287_, v___y_2288_, v___y_2289_, v___y_2290_);
v_res_2292_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2292_, 0, _res.v0);
}
lean_dec(v___y_2290_);
lean_dec_ref(v___y_2289_);
lean_dec(v___y_2288_);
lean_dec_ref(v___y_2287_);
lean_dec(v___y_2286_);
lean_dec_ref(v___y_2285_);
lean_dec(v___y_2284_);
lean_dec(v___y_2283_);
return v_res_2292_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1(lean_object* v_00_u03b2_2293_, lean_object* v_a_2294_, lean_object* v_x_2295_){
_start:
{
lean_object* v___x_2296_; 
v___x_2296_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1___redArg(v_a_2294_, v_x_2295_);
return v___x_2296_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1___boxed(lean_object* v_00_u03b2_2297_, lean_object* v_a_2298_, lean_object* v_x_2299_){
_start:
{
lean_object* v_res_2300_; 
v_res_2300_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__0_spec__1(v_00_u03b2_2297_, v_a_2298_, v_x_2299_);
lean_dec(v_x_2299_);
lean_dec_ref(v_a_2298_);
return v_res_2300_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3(lean_object* v_00_u03b2_2301_, lean_object* v_a_2302_, lean_object* v_x_2303_){
_start:
{
uint8_t v___x_2304_; 
v___x_2304_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3___redArg(v_a_2302_, v_x_2303_);
return v___x_2304_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3___boxed(lean_object* v_00_u03b2_2305_, lean_object* v_a_2306_, lean_object* v_x_2307_){
_start:
{
uint8_t v_res_2308_; lean_object* v_r_2309_; 
v_res_2308_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__3(v_00_u03b2_2305_, v_a_2306_, v_x_2307_);
lean_dec(v_x_2307_);
lean_dec_ref(v_a_2306_);
v_r_2309_ = lean_box(v_res_2308_);
return v_r_2309_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4(lean_object* v_00_u03b2_2310_, lean_object* v_data_2311_){
_start:
{
lean_object* v___x_2312_; 
v___x_2312_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4___redArg(v_data_2311_);
return v___x_2312_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__5(lean_object* v_00_u03b2_2313_, lean_object* v_a_2314_, lean_object* v_b_2315_, lean_object* v_x_2316_){
_start:
{
lean_object* v___x_2317_; 
v___x_2317_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__5___redArg(v_a_2314_, v_b_2315_, v_x_2316_);
return v___x_2317_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16(lean_object* v_00_u03b2_2318_, lean_object* v_i_2319_, lean_object* v_source_2320_, lean_object* v_target_2321_){
_start:
{
lean_object* v___x_2322_; 
v___x_2322_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16___redArg(v_i_2319_, v_source_2320_, v_target_2321_);
return v___x_2322_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16_spec__22(lean_object* v_00_u03b2_2323_, lean_object* v_x_2324_, lean_object* v_x_2325_){
_start:
{
lean_object* v___x_2326_; 
v___x_2326_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit_spec__1_spec__4_spec__16_spec__22___redArg(v_x_2324_, v_x_2325_);
return v___x_2326_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_Guarded_guardedTransformWithCache(lean_object* v_input_2327_, lean_object* v_cache_2328_, lean_object* v_pre_2329_, lean_object* v_post_2330_, lean_object* v_guard_x3f_2331_, uint8_t v_usedLetOnly_2332_, uint8_t v_skipInstances_2333_, lean_object* v_a_2334_, lean_object* v_a_2335_, lean_object* v_a_2336_, lean_object* v_a_2337_, lean_object* v_a_2338_, lean_object* v_a_2339_, lean_object* v_a_2340_){
_start:
{
lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v___y_2344_; uint8_t v___y_2345_; 
v___x_2342_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_2342_, 0, v_pre_2329_);
lean_ctor_set(v___x_2342_, 1, v_post_2330_);
lean_ctor_set_uint8(v___x_2342_, sizeof(void*)*2, v_usedLetOnly_2332_);
lean_ctor_set_uint8(v___x_2342_, sizeof(void*)*2 + 1, v_skipInstances_2333_);
v___x_2343_ = lean_st_mk_ref(v_cache_2328_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_GuardedDSimp_0__Lean_Meta_Simp_Guarded_visit(v___x_2342_, v_guard_x3f_2331_, v_input_2327_, v___x_2343_, v_a_2334_, v_a_2335_, v_a_2336_, v_a_2337_, v_a_2338_, v_a_2339_, v_a_2340_);
v___y_2344_ = _res.v0;
v___y_2345_ = _res.v1;
}
if (v___y_2345_ == 0)
{
lean_object* v___x_2346_; lean_object* v___x_2347_; uint8_t v_tag_2348_; 
v___x_2346_ = lean_st_ref_get(v___x_2343_);
lean_dec(v___x_2343_);
v___x_2347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2347_, 0, v___y_2344_);
lean_ctor_set(v___x_2347_, 1, v___x_2346_);
v_tag_2348_ = 0;
struct lean_results_1 _res = {v___x_2347_, v_tag_2348_};
return _res;
}
else
{
uint8_t v_tag_2349_; 
lean_dec(v___x_2343_);
v_tag_2349_ = 1;
struct lean_results_1 _res = {v___y_2344_, v_tag_2349_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_guardedTransformWithCache___boxed(lean_object* v_input_2350_, lean_object* v_cache_2351_, lean_object* v_pre_2352_, lean_object* v_post_2353_, lean_object* v_guard_x3f_2354_, lean_object* v_usedLetOnly_2355_, lean_object* v_skipInstances_2356_, lean_object* v_a_2357_, lean_object* v_a_2358_, lean_object* v_a_2359_, lean_object* v_a_2360_, lean_object* v_a_2361_, lean_object* v_a_2362_, lean_object* v_a_2363_, lean_object* v_a_2364_){
_start:
{
uint8_t v_usedLetOnly_boxed_2365_; uint8_t v_skipInstances_boxed_2366_; lean_object* v_res_2367_; 
v_usedLetOnly_boxed_2365_ = lean_unbox(v_usedLetOnly_2355_);
v_skipInstances_boxed_2366_ = lean_unbox(v_skipInstances_2356_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Guarded_guardedTransformWithCache(v_input_2350_, v_cache_2351_, v_pre_2352_, v_post_2353_, v_guard_x3f_2354_, v_usedLetOnly_boxed_2365_, v_skipInstances_boxed_2366_, v_a_2357_, v_a_2358_, v_a_2359_, v_a_2360_, v_a_2361_, v_a_2362_, v_a_2363_);
v_res_2367_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2367_, 0, _res.v0);
}
lean_dec(v_a_2363_);
lean_dec_ref(v_a_2362_);
lean_dec(v_a_2361_);
lean_dec_ref(v_a_2360_);
lean_dec(v_a_2359_);
lean_dec_ref(v_a_2358_);
lean_dec(v_a_2357_);
return v_res_2367_;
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
