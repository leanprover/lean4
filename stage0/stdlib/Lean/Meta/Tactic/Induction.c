// Lean compiler output
// Module: Lean.Meta.Tactic.Induction
// Imports: public import Lean.Meta.RecursorInfo public import Lean.Meta.SynthInstance public import Lean.Meta.Tactic.Revert public import Lean.Meta.Tactic.Intro public import Lean.Meta.Tactic.FVarSubst import Lean.Meta.WHNF import Init.Omega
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
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_tagWithErrorName(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_throwTacticEx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_synthInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_Expr_abstractM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_normalizeLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
uint8_t l_Lean_Level_isZero(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_Meta_mkTacticExMsg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
struct lean_results_1 l_Lean_Meta_whnfUntil(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isHeadBetaTarget(lean_object*, uint8_t);
lean_object* l_Lean_Expr_headBeta(lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
struct lean_results_1 l_Lean_Meta_introNCore(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_FVarSubst_insert(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l_Lean_MVarId_tryClear(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
uint8_t l_Lean_BinderInfo_isInstImplicit(uint8_t);
struct lean_results_1 l_Lean_Meta_synthInstance_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_RecursorInfo_firstIndexPos(lean_object*);
struct lean_results_1 l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_eraseMacroScopes(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_revert(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_intro1Core(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_checkNotAssigned(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkRecursorInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTargetArity(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "induction"};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__0_value),LEAN_SCALAR_PTR_LITERAL(78, 130, 81, 169, 97, 77, 195, 126)}};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "failed to generate type class instance parameter"};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__2_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__3_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__4_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "ill-formed recursor"};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__6_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__7_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__8_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_instInhabitedInductionSubgoal_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_instInhabitedInductionSubgoal_default___closed__0 = (const lean_object*)&l_Lean_Meta_instInhabitedInductionSubgoal_default___closed__0_value;
static const lean_ctor_object l_Lean_Meta_instInhabitedInductionSubgoal_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_instInhabitedInductionSubgoal_default___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_instInhabitedInductionSubgoal_default___closed__1 = (const lean_object*)&l_Lean_Meta_instInhabitedInductionSubgoal_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_instInhabitedInductionSubgoal_default = (const lean_object*)&l_Lean_Meta_instInhabitedInductionSubgoal_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_instInhabitedInductionSubgoal = (const lean_object*)&l_Lean_Meta_instInhabitedInductionSubgoal_default___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTypeBody(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTypeBody___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_instInhabitedAltVarNames_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_instInhabitedAltVarNames_default___closed__0 = (const lean_object*)&l_Lean_Meta_instInhabitedAltVarNames_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_instInhabitedAltVarNames_default = (const lean_object*)&l_Lean_Meta_instInhabitedAltVarNames_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_instInhabitedAltVarNames = (const lean_object*)&l_Lean_Meta_instInhabitedAltVarNames_default___closed__0_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__4___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__4___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__8_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__8___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__9___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__0_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__0_value),LEAN_SCALAR_PTR_LITERAL(27, 58, 44, 222, 146, 107, 234, 180)}};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__5;
static const lean_string_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "finalize loop is done, "};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__7;
static const lean_string_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = " subgoals"};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__8_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__9;
static const lean_string_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "name of major premise: "};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__10_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__11;
static const lean_string_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Lean.Meta.Tactic.Induction"};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__12_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 62, .m_capacity = 62, .m_length = 61, .m_data = "_private.Lean.Meta.Tactic.Induction.0.Lean.Meta.finalize.loop"};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__13_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__14_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__15;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__9(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__8_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "unexpected major premise type"};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___lam__1___boxed(lean_object*);
static const lean_closure_object l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__0_value;
static lean_once_cell_t l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__1;
static lean_once_cell_t l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Meta_getMajorTypeIndices_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Meta_getMajorTypeIndices_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1;
static const lean_string_object l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 80, .m_capacity = 80, .m_length = 79, .m_data = "' is an index in major premise, but it depends on index occurring at position #"};
static const lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__3;
static const lean_string_object l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "' is an index in major premise, but it occurs in previous arguments"};
static const lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__4 = (const lean_object*)&l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__4_value;
static lean_once_cell_t l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__5;
static const lean_string_object l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 61, .m_capacity = 61, .m_length = 60, .m_data = "' is an index in major premise, but it occurs more than once"};
static const lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__6 = (const lean_object*)&l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__6_value;
static lean_once_cell_t l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__7;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "major premise type index "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = " is not a variable"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__3;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "major premise type is ill-formed"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__4_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMajorTypeIndices(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMajorTypeIndices___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00Lean_Meta_mkRecursorAppPrefix_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Meta_mkRecursorAppPrefix_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkRecursorAppPrefix___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l_Lean_Meta_mkRecursorAppPrefix___closed__0 = (const lean_object*)&l_Lean_Meta_mkRecursorAppPrefix___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkRecursorAppPrefix___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkRecursorAppPrefix___closed__0_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l_Lean_Meta_mkRecursorAppPrefix___closed__1 = (const lean_object*)&l_Lean_Meta_mkRecursorAppPrefix___closed__1_value;
static const lean_array_object l_Lean_Meta_mkRecursorAppPrefix___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_mkRecursorAppPrefix___closed__2 = (const lean_object*)&l_Lean_Meta_mkRecursorAppPrefix___closed__2_value;
static const lean_ctor_object l_Lean_Meta_mkRecursorAppPrefix___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_mkRecursorAppPrefix___closed__2_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_mkRecursorAppPrefix___closed__3 = (const lean_object*)&l_Lean_Meta_mkRecursorAppPrefix___closed__3_value;
static const lean_string_object l_Lean_Meta_mkRecursorAppPrefix___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_Meta_mkRecursorAppPrefix___closed__4 = (const lean_object*)&l_Lean_Meta_mkRecursorAppPrefix___closed__4_value;
static const lean_string_object l_Lean_Meta_mkRecursorAppPrefix___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "propRecLargeElim"};
static const lean_object* l_Lean_Meta_mkRecursorAppPrefix___closed__5 = (const lean_object*)&l_Lean_Meta_mkRecursorAppPrefix___closed__5_value;
static const lean_ctor_object l_Lean_Meta_mkRecursorAppPrefix___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkRecursorAppPrefix___closed__4_value),LEAN_SCALAR_PTR_LITERAL(43, 31, 155, 49, 49, 182, 172, 127)}};
static const lean_ctor_object l_Lean_Meta_mkRecursorAppPrefix___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkRecursorAppPrefix___closed__6_value_aux_0),((lean_object*)&l_Lean_Meta_mkRecursorAppPrefix___closed__5_value),LEAN_SCALAR_PTR_LITERAL(247, 150, 90, 37, 93, 225, 222, 61)}};
static const lean_object* l_Lean_Meta_mkRecursorAppPrefix___closed__6 = (const lean_object*)&l_Lean_Meta_mkRecursorAppPrefix___closed__6_value;
static const lean_string_object l_Lean_Meta_mkRecursorAppPrefix___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "recursor `"};
static const lean_object* l_Lean_Meta_mkRecursorAppPrefix___closed__7 = (const lean_object*)&l_Lean_Meta_mkRecursorAppPrefix___closed__7_value;
static lean_once_cell_t l_Lean_Meta_mkRecursorAppPrefix___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkRecursorAppPrefix___closed__8;
static const lean_string_object l_Lean_Meta_mkRecursorAppPrefix___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "` can only eliminate into `Prop`"};
static const lean_object* l_Lean_Meta_mkRecursorAppPrefix___closed__9 = (const lean_object*)&l_Lean_Meta_mkRecursorAppPrefix___closed__9_value;
static lean_once_cell_t l_Lean_Meta_mkRecursorAppPrefix___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkRecursorAppPrefix___closed__10;
static const lean_string_object l_Lean_Meta_mkRecursorAppPrefix___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "major premise is not of the form (C ...)"};
static const lean_object* l_Lean_Meta_mkRecursorAppPrefix___closed__11 = (const lean_object*)&l_Lean_Meta_mkRecursorAppPrefix___closed__11_value;
static const lean_ctor_object l_Lean_Meta_mkRecursorAppPrefix___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_mkRecursorAppPrefix___closed__11_value)}};
static const lean_object* l_Lean_Meta_mkRecursorAppPrefix___closed__12 = (const lean_object*)&l_Lean_Meta_mkRecursorAppPrefix___closed__12_value;
static const lean_ctor_object l_Lean_Meta_mkRecursorAppPrefix___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_mkRecursorAppPrefix___closed__12_value)}};
static const lean_object* l_Lean_Meta_mkRecursorAppPrefix___closed__13 = (const lean_object*)&l_Lean_Meta_mkRecursorAppPrefix___closed__13_value;
static const lean_ctor_object l_Lean_Meta_mkRecursorAppPrefix___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkRecursorAppPrefix___closed__13_value)}};
static const lean_object* l_Lean_Meta_mkRecursorAppPrefix___closed__14 = (const lean_object*)&l_Lean_Meta_mkRecursorAppPrefix___closed__14_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkRecursorAppPrefix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkRecursorAppPrefix___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_induction___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_induction___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_induction_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_induction_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_induction_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_induction_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_MVarId_induction_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_MVarId_induction_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_induction___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "after revert&intro\n"};
static const lean_object* l_Lean_MVarId_induction___lam__1___closed__0 = (const lean_object*)&l_Lean_MVarId_induction___lam__1___closed__0_value;
static lean_once_cell_t l_Lean_MVarId_induction___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_induction___lam__1___closed__1;
static const lean_string_object l_Lean_MVarId_induction___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "recursor '"};
static const lean_object* l_Lean_MVarId_induction___lam__1___closed__2 = (const lean_object*)&l_Lean_MVarId_induction___lam__1___closed__2_value;
static lean_once_cell_t l_Lean_MVarId_induction___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_induction___lam__1___closed__3;
static const lean_string_object l_Lean_MVarId_induction___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 82, .m_capacity = 82, .m_length = 81, .m_data = "' does not support dependent elimination, but conclusion depends on major premise"};
static const lean_object* l_Lean_MVarId_induction___lam__1___closed__4 = (const lean_object*)&l_Lean_MVarId_induction___lam__1___closed__4_value;
static lean_once_cell_t l_Lean_MVarId_induction___lam__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_induction___lam__1___closed__5;
static const lean_string_object l_Lean_MVarId_induction___lam__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "initial\n"};
static const lean_object* l_Lean_MVarId_induction___lam__1___closed__6 = (const lean_object*)&l_Lean_MVarId_induction___lam__1___closed__6_value;
static lean_once_cell_t l_Lean_MVarId_induction___lam__1___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_induction___lam__1___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_induction___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_induction___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_induction(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_induction___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__0_value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__1_value),LEAN_SCALAR_PTR_LITERAL(195, 68, 87, 56, 63, 220, 109, 253)}};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Induction"};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(200, 161, 153, 93, 172, 95, 141, 251)}};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(33, 195, 219, 148, 137, 228, 88, 235)}};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(68, 113, 129, 206, 9, 87, 13, 178)}};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__0_value),LEAN_SCALAR_PTR_LITERAL(152, 143, 189, 240, 107, 203, 213, 249)}};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(85, 74, 162, 121, 91, 90, 201, 140)}};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(232, 112, 100, 153, 45, 77, 246, 77)}};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(65, 136, 94, 243, 100, 124, 110, 115)}};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__0_value),LEAN_SCALAR_PTR_LITERAL(129, 114, 213, 115, 63, 176, 63, 0)}};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__1_value),LEAN_SCALAR_PTR_LITERAL(136, 188, 18, 124, 108, 218, 130, 11)}};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(31, 31, 91, 195, 199, 49, 171, 123)}};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTargetArity(lean_object* v_x_1_){
_start:
{
switch(lean_ptr_tag(v_x_1_))
{
case 10:
{
lean_object* v_expr_2_; 
v_expr_2_ = lean_ctor_get(v_x_1_, 1);
lean_inc_ref(v_expr_2_);
lean_dec_ref_known(v_x_1_, 2);
v_x_1_ = v_expr_2_;
goto _start;
}
case 7:
{
lean_object* v_body_4_; lean_object* v___x_5_; lean_object* v___x_6_; lean_object* v___x_7_; 
v_body_4_ = lean_ctor_get(v_x_1_, 2);
lean_inc_ref(v_body_4_);
lean_dec_ref_known(v_x_1_, 3);
v___x_5_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTargetArity(v_body_4_);
v___x_6_ = lean_unsigned_to_nat(1u);
v___x_7_ = lean_nat_add(v___x_5_, v___x_6_);
lean_dec(v___x_5_);
return v___x_7_;
}
default: 
{
uint8_t v___x_8_; uint8_t v___x_9_; 
v___x_8_ = 0;
v___x_9_ = l_Lean_Expr_isHeadBetaTarget(v_x_1_, v___x_8_);
if (v___x_9_ == 0)
{
lean_object* v___x_10_; 
lean_dec_ref(v_x_1_);
v___x_10_ = lean_unsigned_to_nat(0u);
return v___x_10_;
}
else
{
lean_object* v___x_11_; 
v___x_11_ = l_Lean_Expr_headBeta(v_x_1_);
lean_dec_ref(v_x_1_);
v_x_1_ = v___x_11_;
goto _start;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams(lean_object* v_mvarId_30_, lean_object* v_majorTypeArgs_31_, lean_object* v_x_32_, lean_object* v_x_33_, lean_object* v_a_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_){
_start:
{
if (!lean_is_scalar(v_x_32_))
{
lean_object* v_head_40_; lean_object* v_tail_41_; lean_object* v_a_43_; 
v_head_40_ = lean_ctor_get(v_x_32_, 0);
lean_inc(v_head_40_);
v_tail_41_ = lean_ctor_get(v_x_32_, 1);
lean_inc(v_tail_41_);
lean_dec_ref_known(v_x_32_, 2);
if (!lean_is_scalar(v_head_40_))
{
lean_object* v_val_74_; lean_object* v___x_76_; uint8_t v_isShared_77_; uint8_t v_isSharedCheck_91_; 
v_val_74_ = lean_ctor_get(v_head_40_, 0);
v_isSharedCheck_91_ = !lean_is_exclusive(v_head_40_);
if (v_isSharedCheck_91_ == 0)
{
v___x_76_ = v_head_40_;
v_isShared_77_ = v_isSharedCheck_91_;
goto v_resetjp_75_;
}
else
{
lean_inc(v_val_74_);
lean_dec(v_head_40_);
v___x_76_ = lean_box(0);
v_isShared_77_ = v_isSharedCheck_91_;
goto v_resetjp_75_;
}
v_resetjp_75_:
{
lean_object* v___x_78_; uint8_t v___x_79_; 
v___x_78_ = lean_array_get_size(v_majorTypeArgs_31_);
v___x_79_ = lean_nat_dec_lt(v_val_74_, v___x_78_);
if (v___x_79_ == 0)
{
lean_object* v___x_80_; lean_object* v___x_82_; 
lean_dec(v_val_74_);
lean_dec(v_tail_41_);
lean_dec_ref(v_x_33_);
v___x_80_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__1));
if (v_isShared_77_ == 0)
{
lean_ctor_set(v___x_76_, 0, v_mvarId_30_);
v___x_82_ = v___x_76_;
goto v_reusejp_81_;
}
else
{
lean_object* v_reuseFailAlloc_86_; 
v_reuseFailAlloc_86_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_86_, 0, v_mvarId_30_);
v___x_82_ = v_reuseFailAlloc_86_;
goto v_reusejp_81_;
}
v_reusejp_81_:
{
lean_object* v___x_83_; 
v___x_83_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9));
return l_Lean_Meta_throwTacticEx___redArg(v___x_80_, v___x_82_, v___x_83_, v_a_34_, v_a_35_, v_a_36_, v_a_37_);
}
}
else
{
lean_object* v___x_87_; lean_object* v___x_88_; 
lean_del_object(v___x_76_);
v___x_87_ = lean_array_fget_borrowed(v_majorTypeArgs_31_, v_val_74_);
lean_dec(v_val_74_);
lean_inc(v___x_87_);
v___x_88_ = l_Lean_Expr_app___override(v_x_33_, v___x_87_);
v_x_32_ = v_tail_41_;
v_x_33_ = v___x_88_;
goto _start;
}
}
}
else
{
lean_object* v___x_47_; 
lean_inc_ref(v_x_33_);
v___x_47_ = lean_infer_type(v_x_33_, v_a_34_, v_a_35_, v_a_36_, v_a_37_);
if (lean_ptr_tag(v___x_47_) == 0)
{
lean_object* v_a_48_; lean_object* v___x_50_; uint8_t v_isShared_51_; uint8_t v_isSharedCheck_73_; 
v_a_48_ = lean_ctor_get(v___x_47_, 0);
v_isSharedCheck_73_ = !lean_is_exclusive(v___x_47_);
if (v_isSharedCheck_73_ == 0)
{
v___x_50_ = v___x_47_;
v_isShared_51_ = v_isSharedCheck_73_;
goto v_resetjp_49_;
}
else
{
lean_inc(v_a_48_);
lean_dec(v___x_47_);
v___x_50_ = lean_box(0);
v_isShared_51_ = v_isSharedCheck_73_;
goto v_resetjp_49_;
}
v_resetjp_49_:
{
lean_object* v___y_52_; uint8_t v___y_53_; 
{
struct lean_results_1 _res = l_Lean_Meta_whnfForall(v_a_48_, v_a_34_, v_a_35_, v_a_36_, v_a_37_);
v___y_52_ = _res.v0;
v___y_53_ = _res.v1;
}
if (v___y_53_ == 0)
{
if (lean_obj_tag(v___y_52_) == 7)
{
lean_object* v_binderType_54_; lean_object* v___y_55_; uint8_t v___y_56_; 
v_binderType_54_ = lean_ctor_get(v___y_52_, 1);
lean_inc_ref(v_binderType_54_);
lean_dec_ref_known(v___y_52_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_synthInstance(v_binderType_54_, v_head_40_, v_a_34_, v_a_35_, v_a_36_, v_a_37_);
v___y_55_ = _res.v0;
v___y_56_ = _res.v1;
}
if (v___y_56_ == 0)
{
lean_del_object(v___x_50_);
v_a_43_ = v___y_55_;
goto v___jp_42_;
}
else
{
uint8_t v___x_57_; 
v___x_57_ = l_Lean_Exception_isInterrupt(v___y_55_);
if (v___x_57_ == 0)
{
uint8_t v___x_58_; 
lean_inc(v___y_55_);
v___x_58_ = l_Lean_Exception_isRuntime(v___y_55_);
if (v___x_58_ == 0)
{
lean_object* v___x_59_; lean_object* v___x_61_; 
lean_dec(v___y_55_);
v___x_59_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__1));
lean_inc(v_mvarId_30_);
if (v_isShared_51_ == 0)
{
lean_ctor_set_tag(v___x_50_, 1);
lean_ctor_set(v___x_50_, 0, v_mvarId_30_);
v___x_61_ = v___x_50_;
goto v_reusejp_60_;
}
else
{
lean_object* v_reuseFailAlloc_65_; 
v_reuseFailAlloc_65_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_65_, 0, v_mvarId_30_);
v___x_61_ = v_reuseFailAlloc_65_;
goto v_reusejp_60_;
}
v_reusejp_60_:
{
lean_object* v___x_62_; lean_object* v___y_63_; uint8_t v___y_64_; 
v___x_62_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__5));
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___x_59_, v___x_61_, v___x_62_, v_a_34_, v_a_35_, v_a_36_, v_a_37_);
v___y_63_ = _res.v0;
v___y_64_ = _res.v1;
}
if (v___y_64_ == 0)
{
v_a_43_ = v___y_63_;
goto v___jp_42_;
}
else
{
lean_dec(v_tail_41_);
lean_dec_ref(v_x_33_);
lean_dec(v_mvarId_30_);
struct lean_results_1 _res = {v___y_63_, v___y_64_};
return _res;
}
}
}
else
{
lean_del_object(v___x_50_);
lean_dec(v_tail_41_);
lean_dec_ref(v_x_33_);
lean_dec(v_mvarId_30_);
struct lean_results_1 _res = {v___y_55_, v___y_56_};
return _res;
}
}
else
{
lean_del_object(v___x_50_);
lean_dec(v_tail_41_);
lean_dec_ref(v_x_33_);
lean_dec(v_mvarId_30_);
struct lean_results_1 _res = {v___y_55_, v___y_56_};
return _res;
}
}
}
else
{
lean_object* v___x_66_; lean_object* v___x_68_; 
lean_dec(v___y_52_);
lean_dec(v_tail_41_);
lean_dec_ref(v_x_33_);
v___x_66_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__1));
if (v_isShared_51_ == 0)
{
lean_ctor_set_tag(v___x_50_, 1);
lean_ctor_set(v___x_50_, 0, v_mvarId_30_);
v___x_68_ = v___x_50_;
goto v_reusejp_67_;
}
else
{
lean_object* v_reuseFailAlloc_72_; 
v_reuseFailAlloc_72_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_72_, 0, v_mvarId_30_);
v___x_68_ = v_reuseFailAlloc_72_;
goto v_reusejp_67_;
}
v_reusejp_67_:
{
lean_object* v___x_69_; 
v___x_69_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9));
return l_Lean_Meta_throwTacticEx___redArg(v___x_66_, v___x_68_, v___x_69_, v_a_34_, v_a_35_, v_a_36_, v_a_37_);
}
}
}
else
{
lean_del_object(v___x_50_);
lean_dec(v_tail_41_);
lean_dec_ref(v_x_33_);
lean_dec(v_mvarId_30_);
struct lean_results_1 _res = {v___y_52_, v___y_53_};
return _res;
}
}
}
else
{
lean_dec(v_tail_41_);
lean_dec_ref(v_x_33_);
lean_dec(v_mvarId_30_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_47_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_47_);
lean_dec_ref(v___x_47_);
return _res;
}
}
v___jp_42_:
{
lean_object* v___x_44_; 
v___x_44_ = l_Lean_Expr_app___override(v_x_33_, v_a_43_);
v_x_32_ = v_tail_41_;
v_x_33_ = v___x_44_;
goto _start;
}
}
else
{
uint8_t v_tag_39_; 
lean_dec(v_mvarId_30_);
v_tag_39_ = 0;
struct lean_results_1 _res = {v_x_33_, v_tag_39_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___boxed(lean_object* v_mvarId_92_, lean_object* v_majorTypeArgs_93_, lean_object* v_x_94_, lean_object* v_x_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_, lean_object* v_a_100_){
_start:
{
lean_object* v_res_101_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams(v_mvarId_92_, v_majorTypeArgs_93_, v_x_94_, v_x_95_, v_a_96_, v_a_97_, v_a_98_, v_a_99_);
v_res_101_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_101_, 0, _res.v0);
}
lean_dec(v_a_99_);
lean_dec_ref(v_a_98_);
lean_dec(v_a_97_);
lean_dec_ref(v_a_96_);
lean_dec_ref(v_majorTypeArgs_93_);
return v_res_101_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTypeBody(lean_object* v_mvarId_110_, lean_object* v_type_111_, lean_object* v_x_112_, lean_object* v_a_113_, lean_object* v_a_114_, lean_object* v_a_115_, lean_object* v_a_116_){
_start:
{
lean_object* v___y_118_; uint8_t v___y_119_; 
{
struct lean_results_1 _res = l_Lean_Meta_whnfForall(v_type_111_, v_a_113_, v_a_114_, v_a_115_, v_a_116_);
v___y_118_ = _res.v0;
v___y_119_ = _res.v1;
}
if (v___y_119_ == 0)
{
if (lean_obj_tag(v___y_118_) == 7)
{
lean_object* v_body_120_; lean_object* v___x_121_; uint8_t v_tag_122_; 
lean_dec(v_mvarId_110_);
v_body_120_ = lean_ctor_get(v___y_118_, 2);
lean_inc_ref(v_body_120_);
lean_dec_ref_known(v___y_118_, 3);
v___x_121_ = lean_expr_instantiate1(v_body_120_, v_x_112_);
lean_dec_ref(v_body_120_);
v_tag_122_ = 0;
struct lean_results_1 _res = {v___x_121_, v_tag_122_};
return _res;
}
else
{
lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; 
lean_dec(v___y_118_);
v___x_123_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__1));
v___x_124_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_124_, 0, v_mvarId_110_);
v___x_125_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9));
return l_Lean_Meta_throwTacticEx___redArg(v___x_123_, v___x_124_, v___x_125_, v_a_113_, v_a_114_, v_a_115_, v_a_116_);
}
}
else
{
lean_dec(v_mvarId_110_);
struct lean_results_1 _res = {v___y_118_, v___y_119_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTypeBody___boxed(lean_object* v_mvarId_128_, lean_object* v_type_129_, lean_object* v_x_130_, lean_object* v_a_131_, lean_object* v_a_132_, lean_object* v_a_133_, lean_object* v_a_134_, lean_object* v_a_135_){
_start:
{
lean_object* v_res_136_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTypeBody(v_mvarId_128_, v_type_129_, v_x_130_, v_a_131_, v_a_132_, v_a_133_, v_a_134_);
v_res_136_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_136_, 0, _res.v0);
}
lean_dec(v_a_134_);
lean_dec_ref(v_a_133_);
lean_dec(v_a_132_);
lean_dec_ref(v_a_131_);
lean_dec_ref(v_x_130_);
return v_res_136_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__4(lean_object* v_msg_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_, lean_object* v___y_147_){
_start:
{
lean_object* v___f_149_; lean_object* v___x_6340__overap_150_; lean_object* v___x_151_; 
v___f_149_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__4___closed__0));
v___x_6340__overap_150_ = lean_panic_fn_borrowed(v___f_149_, v_msg_143_);
lean_inc(v___y_147_);
lean_inc_ref(v___y_146_);
lean_inc(v___y_145_);
lean_inc_ref(v___y_144_);
v___x_151_ = lean_apply_5(v___x_6340__overap_150_, v___y_144_, v___y_145_, v___y_146_, v___y_147_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_151_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_151_);
lean_dec_ref(v___x_151_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__4___boxed(lean_object* v_msg_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_){
_start:
{
lean_object* v_res_158_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__4(v_msg_152_, v___y_153_, v___y_154_, v___y_155_, v___y_156_);
v_res_158_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_158_, 0, _res.v0);
}
lean_dec(v___y_156_);
lean_dec_ref(v___y_155_);
lean_dec(v___y_154_);
lean_dec_ref(v___y_153_);
return v_res_158_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__2___redArg(lean_object* v___x_159_, lean_object* v_reverted_160_, lean_object* v_fst_161_, lean_object* v_n_162_, lean_object* v_j_163_, lean_object* v_a_164_){
_start:
{
lean_object* v_zero_165_; uint8_t v_isZero_166_; 
v_zero_165_ = lean_unsigned_to_nat(0u);
v_isZero_166_ = lean_nat_dec_eq(v_j_163_, v_zero_165_);
if (v_isZero_166_ == 1)
{
lean_dec(v_j_163_);
return v_a_164_;
}
else
{
lean_object* v___x_167_; lean_object* v_n_168_; lean_object* v___x_169_; lean_object* v___x_170_; uint8_t v___x_171_; 
v___x_167_ = lean_unsigned_to_nat(1u);
v_n_168_ = lean_nat_sub(v_j_163_, v___x_167_);
v___x_169_ = lean_nat_sub(v_n_162_, v_j_163_);
lean_dec(v_j_163_);
v___x_170_ = lean_nat_add(v___x_159_, v___x_167_);
v___x_171_ = lean_nat_dec_lt(v___x_169_, v___x_170_);
lean_dec(v___x_170_);
if (v___x_171_ == 0)
{
lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; 
v___x_172_ = lean_box(0);
v___x_173_ = lean_array_fget_borrowed(v_reverted_160_, v___x_169_);
v___x_174_ = lean_nat_sub(v___x_169_, v___x_159_);
lean_dec(v___x_169_);
v___x_175_ = lean_nat_sub(v___x_174_, v___x_167_);
lean_dec(v___x_174_);
v___x_176_ = lean_array_get_borrowed(v___x_172_, v_fst_161_, v___x_175_);
lean_dec(v___x_175_);
lean_inc(v___x_176_);
v___x_177_ = l_Lean_mkFVar(v___x_176_);
lean_inc(v___x_173_);
v___x_178_ = l_Lean_Meta_FVarSubst_insert(v_a_164_, v___x_173_, v___x_177_);
v_j_163_ = v_n_168_;
v_a_164_ = v___x_178_;
goto _start;
}
else
{
lean_dec(v___x_169_);
v_j_163_ = v_n_168_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__2___redArg___boxed(lean_object* v___x_181_, lean_object* v_reverted_182_, lean_object* v_fst_183_, lean_object* v_n_184_, lean_object* v_j_185_, lean_object* v_a_186_){
_start:
{
lean_object* v_res_187_; 
v_res_187_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__2___redArg(v___x_181_, v_reverted_182_, v_fst_183_, v_n_184_, v_j_185_, v_a_186_);
lean_dec(v_n_184_);
lean_dec_ref(v_fst_183_);
lean_dec_ref(v_reverted_182_);
lean_dec(v___x_181_);
return v_res_187_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__5(lean_object* v_mvarId_188_, lean_object* v_as_189_, size_t v_i_190_, size_t v_stop_191_, lean_object* v_b_192_, lean_object* v___y_193_, lean_object* v___y_194_, lean_object* v___y_195_, lean_object* v___y_196_){
_start:
{
uint8_t v___x_198_; 
v___x_198_ = lean_usize_dec_eq(v_i_190_, v_stop_191_);
if (v___x_198_ == 0)
{
lean_object* v_fst_199_; lean_object* v_snd_200_; lean_object* v___x_202_; uint8_t v_isShared_203_; uint8_t v_isSharedCheck_216_; 
v_fst_199_ = lean_ctor_get(v_b_192_, 0);
v_snd_200_ = lean_ctor_get(v_b_192_, 1);
v_isSharedCheck_216_ = !lean_is_exclusive(v_b_192_);
if (v_isSharedCheck_216_ == 0)
{
v___x_202_ = v_b_192_;
v_isShared_203_ = v_isSharedCheck_216_;
goto v_resetjp_201_;
}
else
{
lean_inc(v_snd_200_);
lean_inc(v_fst_199_);
lean_dec(v_b_192_);
v___x_202_ = lean_box(0);
v_isShared_203_ = v_isSharedCheck_216_;
goto v_resetjp_201_;
}
v_resetjp_201_:
{
lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___y_206_; uint8_t v___y_207_; 
v___x_204_ = lean_array_uget_borrowed(v_as_189_, v_i_190_);
lean_inc(v___x_204_);
v___x_205_ = l_Lean_Expr_app___override(v_fst_199_, v___x_204_);
lean_inc(v_mvarId_188_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTypeBody(v_mvarId_188_, v_snd_200_, v___x_204_, v___y_193_, v___y_194_, v___y_195_, v___y_196_);
v___y_206_ = _res.v0;
v___y_207_ = _res.v1;
}
if (v___y_207_ == 0)
{
lean_object* v___x_209_; 
if (v_isShared_203_ == 0)
{
lean_ctor_set(v___x_202_, 1, v___y_206_);
lean_ctor_set(v___x_202_, 0, v___x_205_);
v___x_209_ = v___x_202_;
goto v_reusejp_208_;
}
else
{
lean_object* v_reuseFailAlloc_214_; 
v_reuseFailAlloc_214_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_214_, 0, v___x_205_);
lean_ctor_set(v_reuseFailAlloc_214_, 1, v___y_206_);
v___x_209_ = v_reuseFailAlloc_214_;
goto v_reusejp_208_;
}
v_reusejp_208_:
{
size_t v___x_210_; size_t v___x_211_; 
v___x_210_ = ((size_t)1ULL);
v___x_211_ = lean_usize_add(v_i_190_, v___x_210_);
v_i_190_ = v___x_211_;
v_b_192_ = v___x_209_;
goto _start;
}
}
else
{
uint8_t v_tag_215_; 
lean_dec_ref(v___x_205_);
lean_del_object(v___x_202_);
lean_dec(v_mvarId_188_);
v_tag_215_ = 1;
struct lean_results_1 _res = {v___y_206_, v_tag_215_};
return _res;
}
}
}
else
{
uint8_t v_tag_217_; 
lean_dec(v_mvarId_188_);
v_tag_217_ = 0;
struct lean_results_1 _res = {v_b_192_, v_tag_217_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__5___boxed(lean_object* v_mvarId_218_, lean_object* v_as_219_, lean_object* v_i_220_, lean_object* v_stop_221_, lean_object* v_b_222_, lean_object* v___y_223_, lean_object* v___y_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_){
_start:
{
size_t v_i_boxed_228_; size_t v_stop_boxed_229_; lean_object* v_res_230_; 
v_i_boxed_228_ = lean_unbox_usize(v_i_220_);
lean_dec(v_i_220_);
v_stop_boxed_229_ = lean_unbox_usize(v_stop_221_);
lean_dec(v_stop_221_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__5(v_mvarId_218_, v_as_219_, v_i_boxed_228_, v_stop_boxed_229_, v_b_222_, v___y_223_, v___y_224_, v___y_225_, v___y_226_);
v_res_230_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_230_, 0, _res.v0);
}
lean_dec(v___y_226_);
lean_dec_ref(v___y_225_);
lean_dec(v___y_224_);
lean_dec_ref(v___y_223_);
lean_dec_ref(v_as_219_);
return v_res_230_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__8_spec__9___redArg(lean_object* v_x_231_, lean_object* v_x_232_, lean_object* v_x_233_, lean_object* v_x_234_){
_start:
{
lean_object* v_ks_235_; lean_object* v_vs_236_; lean_object* v___x_238_; uint8_t v_isShared_239_; uint8_t v_isSharedCheck_260_; 
v_ks_235_ = lean_ctor_get(v_x_231_, 0);
v_vs_236_ = lean_ctor_get(v_x_231_, 1);
v_isSharedCheck_260_ = !lean_is_exclusive(v_x_231_);
if (v_isSharedCheck_260_ == 0)
{
v___x_238_ = v_x_231_;
v_isShared_239_ = v_isSharedCheck_260_;
goto v_resetjp_237_;
}
else
{
lean_inc(v_vs_236_);
lean_inc(v_ks_235_);
lean_dec(v_x_231_);
v___x_238_ = lean_box(0);
v_isShared_239_ = v_isSharedCheck_260_;
goto v_resetjp_237_;
}
v_resetjp_237_:
{
lean_object* v___x_240_; uint8_t v___x_241_; 
v___x_240_ = lean_array_get_size(v_ks_235_);
v___x_241_ = lean_nat_dec_lt(v_x_232_, v___x_240_);
if (v___x_241_ == 0)
{
lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_245_; 
lean_dec(v_x_232_);
v___x_242_ = lean_array_push(v_ks_235_, v_x_233_);
v___x_243_ = lean_array_push(v_vs_236_, v_x_234_);
if (v_isShared_239_ == 0)
{
lean_ctor_set(v___x_238_, 1, v___x_243_);
lean_ctor_set(v___x_238_, 0, v___x_242_);
v___x_245_ = v___x_238_;
goto v_reusejp_244_;
}
else
{
lean_object* v_reuseFailAlloc_246_; 
v_reuseFailAlloc_246_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_246_, 0, v___x_242_);
lean_ctor_set(v_reuseFailAlloc_246_, 1, v___x_243_);
v___x_245_ = v_reuseFailAlloc_246_;
goto v_reusejp_244_;
}
v_reusejp_244_:
{
return v___x_245_;
}
}
else
{
lean_object* v_k_x27_247_; uint8_t v___x_248_; 
v_k_x27_247_ = lean_array_fget_borrowed(v_ks_235_, v_x_232_);
v___x_248_ = l_Lean_instBEqMVarId_beq(v_x_233_, v_k_x27_247_);
if (v___x_248_ == 0)
{
lean_object* v___x_250_; 
if (v_isShared_239_ == 0)
{
v___x_250_ = v___x_238_;
goto v_reusejp_249_;
}
else
{
lean_object* v_reuseFailAlloc_254_; 
v_reuseFailAlloc_254_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_254_, 0, v_ks_235_);
lean_ctor_set(v_reuseFailAlloc_254_, 1, v_vs_236_);
v___x_250_ = v_reuseFailAlloc_254_;
goto v_reusejp_249_;
}
v_reusejp_249_:
{
lean_object* v___x_251_; lean_object* v___x_252_; 
v___x_251_ = lean_unsigned_to_nat(1u);
v___x_252_ = lean_nat_add(v_x_232_, v___x_251_);
lean_dec(v_x_232_);
v_x_231_ = v___x_250_;
v_x_232_ = v___x_252_;
goto _start;
}
}
else
{
lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_258_; 
v___x_255_ = lean_array_fset(v_ks_235_, v_x_232_, v_x_233_);
v___x_256_ = lean_array_fset(v_vs_236_, v_x_232_, v_x_234_);
lean_dec(v_x_232_);
if (v_isShared_239_ == 0)
{
lean_ctor_set(v___x_238_, 1, v___x_256_);
lean_ctor_set(v___x_238_, 0, v___x_255_);
v___x_258_ = v___x_238_;
goto v_reusejp_257_;
}
else
{
lean_object* v_reuseFailAlloc_259_; 
v_reuseFailAlloc_259_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_259_, 0, v___x_255_);
lean_ctor_set(v_reuseFailAlloc_259_, 1, v___x_256_);
v___x_258_ = v_reuseFailAlloc_259_;
goto v_reusejp_257_;
}
v_reusejp_257_:
{
return v___x_258_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__8___redArg(lean_object* v_n_261_, lean_object* v_k_262_, lean_object* v_v_263_){
_start:
{
lean_object* v___x_264_; lean_object* v___x_265_; 
v___x_264_ = lean_unsigned_to_nat(0u);
v___x_265_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__8_spec__9___redArg(v_n_261_, v___x_264_, v_k_262_, v_v_263_);
return v___x_265_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_266_; 
v___x_266_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_266_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg(lean_object* v_x_267_, size_t v_x_268_, size_t v_x_269_, lean_object* v_x_270_, lean_object* v_x_271_){
_start:
{
if (lean_ptr_tag(v_x_267_) == 0)
{
lean_object* v_es_272_; size_t v___x_273_; size_t v___x_274_; lean_object* v_j_275_; lean_object* v___x_276_; uint8_t v___x_277_; 
v_es_272_ = lean_ctor_get(v_x_267_, 0);
v___x_273_ = ((size_t)31ULL);
v___x_274_ = lean_usize_land(v_x_268_, v___x_273_);
v_j_275_ = lean_usize_to_nat(v___x_274_);
v___x_276_ = lean_array_get_size(v_es_272_);
v___x_277_ = lean_nat_dec_lt(v_j_275_, v___x_276_);
if (v___x_277_ == 0)
{
lean_dec(v_j_275_);
lean_dec(v_x_271_);
lean_dec(v_x_270_);
return v_x_267_;
}
else
{
lean_object* v___x_279_; uint8_t v_isShared_280_; uint8_t v_isSharedCheck_317_; 
lean_inc_ref(v_es_272_);
v_isSharedCheck_317_ = !lean_is_exclusive(v_x_267_);
if (v_isSharedCheck_317_ == 0)
{
lean_object* v_unused_318_; 
v_unused_318_ = lean_ctor_get(v_x_267_, 0);
lean_dec(v_unused_318_);
v___x_279_ = v_x_267_;
v_isShared_280_ = v_isSharedCheck_317_;
goto v_resetjp_278_;
}
else
{
lean_dec(v_x_267_);
v___x_279_ = lean_box(0);
v_isShared_280_ = v_isSharedCheck_317_;
goto v_resetjp_278_;
}
v_resetjp_278_:
{
lean_object* v_xs_281_; lean_object* v_v_282_; lean_object* v___x_283_; lean_object* v_xs_x27_284_; lean_object* v___y_286_; 
v_xs_281_ = lean_ensure_exclusive_array(v_es_272_);
v_v_282_ = lean_array_fget_borrowed(v_xs_281_, v_j_275_);
v___x_283_ = lean_box(0);
v_xs_x27_284_ = lean_array_fset_exclusive_no_dec(v_xs_281_, v_j_275_, v___x_283_);
switch(lean_obj_tag(v_v_282_))
{
case 0:
{
lean_object* v_key_291_; lean_object* v_val_292_; lean_object* v___x_294_; uint8_t v_isShared_295_; uint8_t v_isSharedCheck_302_; 
v_key_291_ = lean_ctor_get(v_v_282_, 0);
v_val_292_ = lean_ctor_get(v_v_282_, 1);
v_isSharedCheck_302_ = !lean_is_exclusive(v_v_282_);
if (v_isSharedCheck_302_ == 0)
{
v___x_294_ = v_v_282_;
v_isShared_295_ = v_isSharedCheck_302_;
goto v_resetjp_293_;
}
else
{
lean_inc(v_val_292_);
lean_inc(v_key_291_);
lean_dec(v_v_282_);
v___x_294_ = lean_box(0);
v_isShared_295_ = v_isSharedCheck_302_;
goto v_resetjp_293_;
}
v_resetjp_293_:
{
uint8_t v___x_296_; 
v___x_296_ = l_Lean_instBEqMVarId_beq(v_x_270_, v_key_291_);
if (v___x_296_ == 0)
{
lean_object* v___x_297_; lean_object* v___x_298_; 
lean_del_object(v___x_294_);
v___x_297_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_291_, v_val_292_, v_x_270_, v_x_271_);
v___x_298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_298_, 0, v___x_297_);
v___y_286_ = v___x_298_;
goto v___jp_285_;
}
else
{
lean_object* v___x_300_; 
lean_dec(v_val_292_);
lean_dec(v_key_291_);
if (v_isShared_295_ == 0)
{
lean_ctor_set(v___x_294_, 1, v_x_271_);
lean_ctor_set(v___x_294_, 0, v_x_270_);
v___x_300_ = v___x_294_;
goto v_reusejp_299_;
}
else
{
lean_object* v_reuseFailAlloc_301_; 
v_reuseFailAlloc_301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_301_, 0, v_x_270_);
lean_ctor_set(v_reuseFailAlloc_301_, 1, v_x_271_);
v___x_300_ = v_reuseFailAlloc_301_;
goto v_reusejp_299_;
}
v_reusejp_299_:
{
v___y_286_ = v___x_300_;
goto v___jp_285_;
}
}
}
}
case 1:
{
lean_object* v_node_303_; lean_object* v___x_305_; uint8_t v_isShared_306_; uint8_t v_isSharedCheck_315_; 
v_node_303_ = lean_ctor_get(v_v_282_, 0);
v_isSharedCheck_315_ = !lean_is_exclusive(v_v_282_);
if (v_isSharedCheck_315_ == 0)
{
v___x_305_ = v_v_282_;
v_isShared_306_ = v_isSharedCheck_315_;
goto v_resetjp_304_;
}
else
{
lean_inc(v_node_303_);
lean_dec(v_v_282_);
v___x_305_ = lean_box(0);
v_isShared_306_ = v_isSharedCheck_315_;
goto v_resetjp_304_;
}
v_resetjp_304_:
{
size_t v___x_307_; size_t v___x_308_; size_t v___x_309_; size_t v___x_310_; lean_object* v___x_311_; lean_object* v___x_313_; 
v___x_307_ = ((size_t)5ULL);
v___x_308_ = lean_usize_shift_right(v_x_268_, v___x_307_);
v___x_309_ = ((size_t)1ULL);
v___x_310_ = lean_usize_add(v_x_269_, v___x_309_);
v___x_311_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg(v_node_303_, v___x_308_, v___x_310_, v_x_270_, v_x_271_);
if (v_isShared_306_ == 0)
{
lean_ctor_set(v___x_305_, 0, v___x_311_);
v___x_313_ = v___x_305_;
goto v_reusejp_312_;
}
else
{
lean_object* v_reuseFailAlloc_314_; 
v_reuseFailAlloc_314_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_314_, 0, v___x_311_);
v___x_313_ = v_reuseFailAlloc_314_;
goto v_reusejp_312_;
}
v_reusejp_312_:
{
v___y_286_ = v___x_313_;
goto v___jp_285_;
}
}
}
case 2:
{
lean_object* v___x_316_; 
v___x_316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_316_, 0, v_x_270_);
lean_ctor_set(v___x_316_, 1, v_x_271_);
v___y_286_ = v___x_316_;
goto v___jp_285_;
}
default: LEAN_UNREACHABLE();
}
v___jp_285_:
{
lean_object* v___x_287_; lean_object* v___x_289_; 
v___x_287_ = lean_array_fset(v_xs_x27_284_, v_j_275_, v___y_286_);
lean_dec(v_j_275_);
if (v_isShared_280_ == 0)
{
lean_ctor_set(v___x_279_, 0, v___x_287_);
v___x_289_ = v___x_279_;
goto v_reusejp_288_;
}
else
{
lean_object* v_reuseFailAlloc_290_; 
v_reuseFailAlloc_290_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_290_, 0, v___x_287_);
v___x_289_ = v_reuseFailAlloc_290_;
goto v_reusejp_288_;
}
v_reusejp_288_:
{
return v___x_289_;
}
}
}
}
}
else
{
lean_object* v_ks_319_; lean_object* v_vs_320_; lean_object* v___x_322_; uint8_t v_isShared_323_; uint8_t v_isSharedCheck_338_; 
v_ks_319_ = lean_ctor_get(v_x_267_, 0);
v_vs_320_ = lean_ctor_get(v_x_267_, 1);
v_isSharedCheck_338_ = !lean_is_exclusive(v_x_267_);
if (v_isSharedCheck_338_ == 0)
{
v___x_322_ = v_x_267_;
v_isShared_323_ = v_isSharedCheck_338_;
goto v_resetjp_321_;
}
else
{
lean_inc(v_vs_320_);
lean_inc(v_ks_319_);
lean_dec(v_x_267_);
v___x_322_ = lean_box(0);
v_isShared_323_ = v_isSharedCheck_338_;
goto v_resetjp_321_;
}
v_resetjp_321_:
{
lean_object* v___x_325_; 
if (v_isShared_323_ == 0)
{
v___x_325_ = v___x_322_;
goto v_reusejp_324_;
}
else
{
lean_object* v_reuseFailAlloc_337_; 
v_reuseFailAlloc_337_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_337_, 0, v_ks_319_);
lean_ctor_set(v_reuseFailAlloc_337_, 1, v_vs_320_);
v___x_325_ = v_reuseFailAlloc_337_;
goto v_reusejp_324_;
}
v_reusejp_324_:
{
lean_object* v_newNode_326_; size_t v___x_327_; uint8_t v___x_328_; 
v_newNode_326_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__8___redArg(v___x_325_, v_x_270_, v_x_271_);
v___x_327_ = ((size_t)7ULL);
v___x_328_ = lean_usize_dec_le(v___x_327_, v_x_269_);
if (v___x_328_ == 0)
{
lean_object* v___x_329_; lean_object* v___x_330_; uint8_t v___x_331_; 
v___x_329_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_326_);
v___x_330_ = lean_unsigned_to_nat(4u);
v___x_331_ = lean_nat_dec_lt(v___x_329_, v___x_330_);
lean_dec(v___x_329_);
if (v___x_331_ == 0)
{
lean_object* v_ks_332_; lean_object* v_vs_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; 
v_ks_332_ = lean_ctor_get(v_newNode_326_, 0);
lean_inc_ref(v_ks_332_);
v_vs_333_ = lean_ctor_get(v_newNode_326_, 1);
lean_inc_ref(v_vs_333_);
lean_dec_ref(v_newNode_326_);
v___x_334_ = lean_unsigned_to_nat(0u);
v___x_335_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_336_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__9___redArg(v_x_269_, v_ks_332_, v_vs_333_, v___x_334_, v___x_335_);
lean_dec_ref(v_vs_333_);
lean_dec_ref(v_ks_332_);
return v___x_336_;
}
else
{
return v_newNode_326_;
}
}
else
{
return v_newNode_326_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__9___redArg(size_t v_depth_339_, lean_object* v_keys_340_, lean_object* v_vals_341_, lean_object* v_i_342_, lean_object* v_entries_343_){
_start:
{
lean_object* v___x_344_; uint8_t v___x_345_; 
v___x_344_ = lean_array_get_size(v_keys_340_);
v___x_345_ = lean_nat_dec_lt(v_i_342_, v___x_344_);
if (v___x_345_ == 0)
{
lean_dec(v_i_342_);
return v_entries_343_;
}
else
{
lean_object* v_k_346_; lean_object* v_v_347_; uint64_t v___x_348_; size_t v_h_349_; size_t v___x_350_; lean_object* v___x_351_; size_t v___x_352_; size_t v___x_353_; size_t v___x_354_; size_t v_h_355_; lean_object* v___x_356_; lean_object* v___x_357_; 
v_k_346_ = lean_array_fget_borrowed(v_keys_340_, v_i_342_);
v_v_347_ = lean_array_fget_borrowed(v_vals_341_, v_i_342_);
v___x_348_ = l_Lean_instHashableMVarId_hash(v_k_346_);
v_h_349_ = lean_uint64_to_usize(v___x_348_);
v___x_350_ = ((size_t)5ULL);
v___x_351_ = lean_unsigned_to_nat(1u);
v___x_352_ = ((size_t)1ULL);
v___x_353_ = lean_usize_sub(v_depth_339_, v___x_352_);
v___x_354_ = lean_usize_mul(v___x_350_, v___x_353_);
v_h_355_ = lean_usize_shift_right(v_h_349_, v___x_354_);
v___x_356_ = lean_nat_add(v_i_342_, v___x_351_);
lean_dec(v_i_342_);
lean_inc(v_v_347_);
lean_inc(v_k_346_);
v___x_357_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg(v_entries_343_, v_h_355_, v_depth_339_, v_k_346_, v_v_347_);
v_i_342_ = v___x_356_;
v_entries_343_ = v___x_357_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__9___redArg___boxed(lean_object* v_depth_359_, lean_object* v_keys_360_, lean_object* v_vals_361_, lean_object* v_i_362_, lean_object* v_entries_363_){
_start:
{
size_t v_depth_boxed_364_; lean_object* v_res_365_; 
v_depth_boxed_364_ = lean_unbox_usize(v_depth_359_);
lean_dec(v_depth_359_);
v_res_365_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__9___redArg(v_depth_boxed_364_, v_keys_360_, v_vals_361_, v_i_362_, v_entries_363_);
lean_dec_ref(v_vals_361_);
lean_dec_ref(v_keys_360_);
return v_res_365_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_x_366_, lean_object* v_x_367_, lean_object* v_x_368_, lean_object* v_x_369_, lean_object* v_x_370_){
_start:
{
size_t v_x_7460__boxed_371_; size_t v_x_7461__boxed_372_; lean_object* v_res_373_; 
v_x_7460__boxed_371_ = lean_unbox_usize(v_x_367_);
lean_dec(v_x_367_);
v_x_7461__boxed_372_ = lean_unbox_usize(v_x_368_);
lean_dec(v_x_368_);
v_res_373_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg(v_x_366_, v_x_7460__boxed_371_, v_x_7461__boxed_372_, v_x_369_, v_x_370_);
return v_res_373_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0___redArg(lean_object* v_x_374_, lean_object* v_x_375_, lean_object* v_x_376_){
_start:
{
uint64_t v___x_377_; size_t v___x_378_; size_t v___x_379_; lean_object* v___x_380_; 
v___x_377_ = l_Lean_instHashableMVarId_hash(v_x_375_);
v___x_378_ = lean_uint64_to_usize(v___x_377_);
v___x_379_ = ((size_t)1ULL);
v___x_380_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg(v_x_374_, v___x_378_, v___x_379_, v_x_375_, v_x_376_);
return v___x_380_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0___redArg(lean_object* v_mvarId_381_, lean_object* v_val_382_, lean_object* v___y_383_){
_start:
{
lean_object* v___x_385_; lean_object* v_mctx_386_; lean_object* v_cache_387_; lean_object* v_zetaDeltaFVarIds_388_; lean_object* v_postponed_389_; lean_object* v_diag_390_; lean_object* v___x_392_; uint8_t v_isShared_393_; uint8_t v_isSharedCheck_419_; 
v___x_385_ = lean_st_ref_take(v___y_383_);
v_mctx_386_ = lean_ctor_get(v___x_385_, 0);
v_cache_387_ = lean_ctor_get(v___x_385_, 1);
v_zetaDeltaFVarIds_388_ = lean_ctor_get(v___x_385_, 2);
v_postponed_389_ = lean_ctor_get(v___x_385_, 3);
v_diag_390_ = lean_ctor_get(v___x_385_, 4);
v_isSharedCheck_419_ = !lean_is_exclusive(v___x_385_);
if (v_isSharedCheck_419_ == 0)
{
v___x_392_ = v___x_385_;
v_isShared_393_ = v_isSharedCheck_419_;
goto v_resetjp_391_;
}
else
{
lean_inc(v_diag_390_);
lean_inc(v_postponed_389_);
lean_inc(v_zetaDeltaFVarIds_388_);
lean_inc(v_cache_387_);
lean_inc(v_mctx_386_);
lean_dec(v___x_385_);
v___x_392_ = lean_box(0);
v_isShared_393_ = v_isSharedCheck_419_;
goto v_resetjp_391_;
}
v_resetjp_391_:
{
lean_object* v_depth_394_; lean_object* v_levelAssignDepth_395_; lean_object* v_lmvarCounter_396_; lean_object* v_mvarCounter_397_; lean_object* v_lDecls_398_; lean_object* v_decls_399_; lean_object* v_userNames_400_; lean_object* v_lAssignment_401_; lean_object* v_eAssignment_402_; lean_object* v_dAssignment_403_; lean_object* v_instanceTypedMVars_404_; lean_object* v___x_406_; uint8_t v_isShared_407_; uint8_t v_isSharedCheck_418_; 
v_depth_394_ = lean_ctor_get(v_mctx_386_, 0);
v_levelAssignDepth_395_ = lean_ctor_get(v_mctx_386_, 1);
v_lmvarCounter_396_ = lean_ctor_get(v_mctx_386_, 2);
v_mvarCounter_397_ = lean_ctor_get(v_mctx_386_, 3);
v_lDecls_398_ = lean_ctor_get(v_mctx_386_, 4);
v_decls_399_ = lean_ctor_get(v_mctx_386_, 5);
v_userNames_400_ = lean_ctor_get(v_mctx_386_, 6);
v_lAssignment_401_ = lean_ctor_get(v_mctx_386_, 7);
v_eAssignment_402_ = lean_ctor_get(v_mctx_386_, 8);
v_dAssignment_403_ = lean_ctor_get(v_mctx_386_, 9);
v_instanceTypedMVars_404_ = lean_ctor_get(v_mctx_386_, 10);
v_isSharedCheck_418_ = !lean_is_exclusive(v_mctx_386_);
if (v_isSharedCheck_418_ == 0)
{
v___x_406_ = v_mctx_386_;
v_isShared_407_ = v_isSharedCheck_418_;
goto v_resetjp_405_;
}
else
{
lean_inc(v_instanceTypedMVars_404_);
lean_inc(v_dAssignment_403_);
lean_inc(v_eAssignment_402_);
lean_inc(v_lAssignment_401_);
lean_inc(v_userNames_400_);
lean_inc(v_decls_399_);
lean_inc(v_lDecls_398_);
lean_inc(v_mvarCounter_397_);
lean_inc(v_lmvarCounter_396_);
lean_inc(v_levelAssignDepth_395_);
lean_inc(v_depth_394_);
lean_dec(v_mctx_386_);
v___x_406_ = lean_box(0);
v_isShared_407_ = v_isSharedCheck_418_;
goto v_resetjp_405_;
}
v_resetjp_405_:
{
lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_411_; 
v___x_408_ = lean_box(0);
v___x_409_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0___redArg(v_eAssignment_402_, v_mvarId_381_, v_val_382_);
if (v_isShared_407_ == 0)
{
lean_ctor_set(v___x_406_, 8, v___x_409_);
v___x_411_ = v___x_406_;
goto v_reusejp_410_;
}
else
{
lean_object* v_reuseFailAlloc_417_; 
v_reuseFailAlloc_417_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_417_, 0, v_depth_394_);
lean_ctor_set(v_reuseFailAlloc_417_, 1, v_levelAssignDepth_395_);
lean_ctor_set(v_reuseFailAlloc_417_, 2, v_lmvarCounter_396_);
lean_ctor_set(v_reuseFailAlloc_417_, 3, v_mvarCounter_397_);
lean_ctor_set(v_reuseFailAlloc_417_, 4, v_lDecls_398_);
lean_ctor_set(v_reuseFailAlloc_417_, 5, v_decls_399_);
lean_ctor_set(v_reuseFailAlloc_417_, 6, v_userNames_400_);
lean_ctor_set(v_reuseFailAlloc_417_, 7, v_lAssignment_401_);
lean_ctor_set(v_reuseFailAlloc_417_, 8, v___x_409_);
lean_ctor_set(v_reuseFailAlloc_417_, 9, v_dAssignment_403_);
lean_ctor_set(v_reuseFailAlloc_417_, 10, v_instanceTypedMVars_404_);
v___x_411_ = v_reuseFailAlloc_417_;
goto v_reusejp_410_;
}
v_reusejp_410_:
{
lean_object* v___x_413_; 
if (v_isShared_393_ == 0)
{
lean_ctor_set(v___x_392_, 0, v___x_411_);
v___x_413_ = v___x_392_;
goto v_reusejp_412_;
}
else
{
lean_object* v_reuseFailAlloc_416_; 
v_reuseFailAlloc_416_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_416_, 0, v___x_411_);
lean_ctor_set(v_reuseFailAlloc_416_, 1, v_cache_387_);
lean_ctor_set(v_reuseFailAlloc_416_, 2, v_zetaDeltaFVarIds_388_);
lean_ctor_set(v_reuseFailAlloc_416_, 3, v_postponed_389_);
lean_ctor_set(v_reuseFailAlloc_416_, 4, v_diag_390_);
v___x_413_ = v_reuseFailAlloc_416_;
goto v_reusejp_412_;
}
v_reusejp_412_:
{
lean_object* v___x_414_; uint8_t v_tag_415_; 
v___x_414_ = lean_st_ref_put(v___y_383_, v___x_413_);
v_tag_415_ = 0;
struct lean_results_1 _res = {v___x_408_, v_tag_415_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0___redArg___boxed(lean_object* v_mvarId_420_, lean_object* v_val_421_, lean_object* v___y_422_, lean_object* v___y_423_){
_start:
{
lean_object* v_res_424_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0___redArg(v_mvarId_420_, v_val_421_, v___y_422_);
v_res_424_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_424_, 0, _res.v0);
}
lean_dec(v___y_422_);
return v_res_424_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__3(size_t v_sz_425_, size_t v_i_426_, lean_object* v_bs_427_){
_start:
{
uint8_t v___x_428_; 
v___x_428_ = lean_usize_dec_lt(v_i_426_, v_sz_425_);
if (v___x_428_ == 0)
{
return v_bs_427_;
}
else
{
lean_object* v_v_429_; lean_object* v___x_430_; lean_object* v_bs_x27_431_; lean_object* v___x_432_; size_t v___x_433_; size_t v___x_434_; lean_object* v___x_435_; 
v_v_429_ = lean_array_uget(v_bs_427_, v_i_426_);
v___x_430_ = lean_unsigned_to_nat(0u);
v_bs_x27_431_ = lean_array_uset(v_bs_427_, v_i_426_, v___x_430_);
v___x_432_ = l_Lean_mkFVar(v_v_429_);
v___x_433_ = ((size_t)1ULL);
v___x_434_ = lean_usize_add(v_i_426_, v___x_433_);
v___x_435_ = lean_array_uset(v_bs_x27_431_, v_i_426_, v___x_432_);
v_i_426_ = v___x_434_;
v_bs_427_ = v___x_435_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__3___boxed(lean_object* v_sz_437_, lean_object* v_i_438_, lean_object* v_bs_439_){
_start:
{
size_t v_sz_boxed_440_; size_t v_i_boxed_441_; lean_object* v_res_442_; 
v_sz_boxed_440_ = lean_unbox_usize(v_sz_437_);
lean_dec(v_sz_437_);
v_i_boxed_441_ = lean_unbox_usize(v_i_438_);
lean_dec(v_i_438_);
v_res_442_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__3(v_sz_boxed_440_, v_i_boxed_441_, v_bs_439_);
return v_res_442_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1_spec__2(lean_object* v_msgData_443_, lean_object* v___y_444_, lean_object* v___y_445_, lean_object* v___y_446_, lean_object* v___y_447_){
_start:
{
lean_object* v___x_449_; lean_object* v_env_450_; uint8_t v___x_451_; lean_object* v_env_452_; lean_object* v___x_453_; lean_object* v_toCold_454_; lean_object* v_mctx_455_; lean_object* v_lctx_456_; lean_object* v_options_457_; lean_object* v___x_458_; lean_object* v___x_459_; uint8_t v_tag_460_; 
v___x_449_ = lean_st_ref_get(v___y_447_);
v_env_450_ = lean_ctor_get(v___x_449_, 0);
lean_inc_ref(v_env_450_);
lean_dec(v___x_449_);
v___x_451_ = 0;
v_env_452_ = l_Lean_Environment_setRecordingDeps(v_env_450_, v___x_451_);
v___x_453_ = lean_st_ref_get(v___y_445_);
v_toCold_454_ = lean_ctor_get(v___y_446_, 0);
v_mctx_455_ = lean_ctor_get(v___x_453_, 0);
lean_inc_ref(v_mctx_455_);
lean_dec(v___x_453_);
v_lctx_456_ = lean_ctor_get(v___y_444_, 2);
v_options_457_ = lean_ctor_get(v_toCold_454_, 2);
lean_inc_ref(v_options_457_);
lean_inc_ref(v_lctx_456_);
v___x_458_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_458_, 0, v_env_452_);
lean_ctor_set(v___x_458_, 1, v_mctx_455_);
lean_ctor_set(v___x_458_, 2, v_lctx_456_);
lean_ctor_set(v___x_458_, 3, v_options_457_);
v___x_459_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_459_, 0, v___x_458_);
lean_ctor_set(v___x_459_, 1, v_msgData_443_);
v_tag_460_ = 0;
struct lean_results_1 _res = {v___x_459_, v_tag_460_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1_spec__2___boxed(lean_object* v_msgData_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_){
_start:
{
lean_object* v_res_467_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1_spec__2(v_msgData_461_, v___y_462_, v___y_463_, v___y_464_, v___y_465_);
v_res_467_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_467_, 0, _res.v0);
}
lean_dec(v___y_465_);
lean_dec_ref(v___y_464_);
lean_dec(v___y_463_);
lean_dec_ref(v___y_462_);
return v_res_467_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1(lean_object* v_cls_471_, lean_object* v_msg_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_){
_start:
{
lean_object* v_ref_478_; lean_object* v___y_479_; uint8_t v___y_480_; lean_object* v___x_481_; lean_object* v_traceState_482_; lean_object* v_env_483_; lean_object* v_nextMacroScope_484_; lean_object* v_ngen_485_; lean_object* v_auxDeclNGen_486_; lean_object* v_cache_487_; lean_object* v_recordedDeps_488_; lean_object* v_messages_489_; lean_object* v_infoState_490_; lean_object* v_snapshotTasks_491_; lean_object* v___x_493_; uint8_t v_isShared_494_; uint8_t v_isSharedCheck_519_; 
v_ref_478_ = lean_ctor_get(v___y_475_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1_spec__2(v_msg_472_, v___y_473_, v___y_474_, v___y_475_, v___y_476_);
v___y_479_ = _res.v0;
v___y_480_ = _res.v1;
}
v___x_481_ = lean_st_ref_take(v___y_476_);
v_traceState_482_ = lean_ctor_get(v___x_481_, 4);
v_env_483_ = lean_ctor_get(v___x_481_, 0);
v_nextMacroScope_484_ = lean_ctor_get(v___x_481_, 1);
v_ngen_485_ = lean_ctor_get(v___x_481_, 2);
v_auxDeclNGen_486_ = lean_ctor_get(v___x_481_, 3);
v_cache_487_ = lean_ctor_get(v___x_481_, 5);
v_recordedDeps_488_ = lean_ctor_get(v___x_481_, 6);
v_messages_489_ = lean_ctor_get(v___x_481_, 7);
v_infoState_490_ = lean_ctor_get(v___x_481_, 8);
v_snapshotTasks_491_ = lean_ctor_get(v___x_481_, 9);
v_isSharedCheck_519_ = !lean_is_exclusive(v___x_481_);
if (v_isSharedCheck_519_ == 0)
{
v___x_493_ = v___x_481_;
v_isShared_494_ = v_isSharedCheck_519_;
goto v_resetjp_492_;
}
else
{
lean_inc(v_snapshotTasks_491_);
lean_inc(v_infoState_490_);
lean_inc(v_messages_489_);
lean_inc(v_recordedDeps_488_);
lean_inc(v_cache_487_);
lean_inc(v_traceState_482_);
lean_inc(v_auxDeclNGen_486_);
lean_inc(v_ngen_485_);
lean_inc(v_nextMacroScope_484_);
lean_inc(v_env_483_);
lean_dec(v___x_481_);
v___x_493_ = lean_box(0);
v_isShared_494_ = v_isSharedCheck_519_;
goto v_resetjp_492_;
}
v_resetjp_492_:
{
uint64_t v_tid_495_; lean_object* v_traces_496_; lean_object* v___x_498_; uint8_t v_isShared_499_; uint8_t v_isSharedCheck_518_; 
v_tid_495_ = lean_ctor_get_uint64(v_traceState_482_, sizeof(void*)*1);
v_traces_496_ = lean_ctor_get(v_traceState_482_, 0);
v_isSharedCheck_518_ = !lean_is_exclusive(v_traceState_482_);
if (v_isSharedCheck_518_ == 0)
{
v___x_498_ = v_traceState_482_;
v_isShared_499_ = v_isSharedCheck_518_;
goto v_resetjp_497_;
}
else
{
lean_inc(v_traces_496_);
lean_dec(v_traceState_482_);
v___x_498_ = lean_box(0);
v_isShared_499_ = v_isSharedCheck_518_;
goto v_resetjp_497_;
}
v_resetjp_497_:
{
lean_object* v___x_500_; lean_object* v___x_501_; double v___x_502_; uint8_t v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_511_; 
v___x_500_ = lean_box(0);
v___x_501_ = lean_box(0);
v___x_502_ = lean_float_of_bits(0ULL);
v___x_503_ = 0;
v___x_504_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___closed__0));
v___x_505_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_505_, 0, v_cls_471_);
lean_ctor_set(v___x_505_, 1, v___x_501_);
lean_ctor_set(v___x_505_, 2, v___x_504_);
lean_ctor_set_float(v___x_505_, sizeof(void*)*3, v___x_502_);
lean_ctor_set_float(v___x_505_, sizeof(void*)*3 + 8, v___x_502_);
lean_ctor_set_uint8(v___x_505_, sizeof(void*)*3 + 16, v___x_503_);
v___x_506_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___closed__1));
v___x_507_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_507_, 0, v___x_505_);
lean_ctor_set(v___x_507_, 1, v___y_479_);
lean_ctor_set(v___x_507_, 2, v___x_506_);
lean_inc(v_ref_478_);
v___x_508_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_508_, 0, v_ref_478_);
lean_ctor_set(v___x_508_, 1, v___x_507_);
v___x_509_ = l_Lean_PersistentArray_push___redArg(v_traces_496_, v___x_508_);
if (v_isShared_499_ == 0)
{
lean_ctor_set(v___x_498_, 0, v___x_509_);
v___x_511_ = v___x_498_;
goto v_reusejp_510_;
}
else
{
lean_object* v_reuseFailAlloc_517_; 
v_reuseFailAlloc_517_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_517_, 0, v___x_509_);
lean_ctor_set_uint64(v_reuseFailAlloc_517_, sizeof(void*)*1, v_tid_495_);
v___x_511_ = v_reuseFailAlloc_517_;
goto v_reusejp_510_;
}
v_reusejp_510_:
{
lean_object* v___x_513_; 
if (v_isShared_494_ == 0)
{
lean_ctor_set(v___x_493_, 4, v___x_511_);
v___x_513_ = v___x_493_;
goto v_reusejp_512_;
}
else
{
lean_object* v_reuseFailAlloc_516_; 
v_reuseFailAlloc_516_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_516_, 0, v_env_483_);
lean_ctor_set(v_reuseFailAlloc_516_, 1, v_nextMacroScope_484_);
lean_ctor_set(v_reuseFailAlloc_516_, 2, v_ngen_485_);
lean_ctor_set(v_reuseFailAlloc_516_, 3, v_auxDeclNGen_486_);
lean_ctor_set(v_reuseFailAlloc_516_, 4, v___x_511_);
lean_ctor_set(v_reuseFailAlloc_516_, 5, v_cache_487_);
lean_ctor_set(v_reuseFailAlloc_516_, 6, v_recordedDeps_488_);
lean_ctor_set(v_reuseFailAlloc_516_, 7, v_messages_489_);
lean_ctor_set(v_reuseFailAlloc_516_, 8, v_infoState_490_);
lean_ctor_set(v_reuseFailAlloc_516_, 9, v_snapshotTasks_491_);
v___x_513_ = v_reuseFailAlloc_516_;
goto v_reusejp_512_;
}
v_reusejp_512_:
{
lean_object* v___x_514_; uint8_t v_tag_515_; 
v___x_514_ = lean_st_ref_put(v___y_476_, v___x_513_);
v_tag_515_ = 0;
struct lean_results_1 _res = {v___x_500_, v_tag_515_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___boxed(lean_object* v_cls_520_, lean_object* v_msg_521_, lean_object* v___y_522_, lean_object* v___y_523_, lean_object* v___y_524_, lean_object* v___y_525_, lean_object* v___y_526_){
_start:
{
lean_object* v_res_527_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1(v_cls_520_, v_msg_521_, v___y_522_, v___y_523_, v___y_524_, v___y_525_);
v_res_527_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_527_, 0, _res.v0);
}
lean_dec(v___y_525_);
lean_dec_ref(v___y_524_);
lean_dec(v___y_523_);
lean_dec_ref(v___y_522_);
return v_res_527_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__5(void){
_start:
{
lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; 
v___x_537_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__2));
v___x_538_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__4));
v___x_539_ = l_Lean_Name_append(v___x_538_, v___x_537_);
return v___x_539_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__7(void){
_start:
{
lean_object* v___x_541_; lean_object* v___x_542_; 
v___x_541_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__6));
v___x_542_ = l_Lean_stringToMessageData(v___x_541_);
return v___x_542_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__9(void){
_start:
{
lean_object* v___x_544_; lean_object* v___x_545_; 
v___x_544_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__8));
v___x_545_ = l_Lean_stringToMessageData(v___x_544_);
return v___x_545_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__11(void){
_start:
{
lean_object* v___x_547_; lean_object* v___x_548_; 
v___x_547_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__10));
v___x_548_ = l_Lean_stringToMessageData(v___x_547_);
return v___x_548_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__15(void){
_start:
{
lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; 
v___x_552_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__14));
v___x_553_ = lean_unsigned_to_nat(15u);
v___x_554_ = lean_unsigned_to_nat(120u);
v___x_555_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__13));
v___x_556_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__12));
v___x_557_ = l_mkPanicMessageWithDecl(v___x_556_, v___x_555_, v___x_554_, v___x_553_, v___x_552_);
return v___x_557_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop(lean_object* v_mvarId_558_, lean_object* v_givenNames_559_, lean_object* v_recursorInfo_560_, lean_object* v_reverted_561_, lean_object* v_major_562_, lean_object* v_indices_563_, lean_object* v_baseSubst_564_, lean_object* v_initialArity_565_, lean_object* v_numMinors_566_, lean_object* v_pos_567_, lean_object* v_minorIdx_568_, lean_object* v_recursor_569_, lean_object* v_recursorType_570_, uint8_t v_consumedMajor_571_, lean_object* v_subgoals_572_, lean_object* v_a_573_, lean_object* v_a_574_, lean_object* v_a_575_, lean_object* v_a_576_){
_start:
{
lean_object* v___y_579_; lean_object* v___y_580_; lean_object* v___y_581_; lean_object* v___y_582_; lean_object* v___y_607_; uint8_t v___y_608_; 
{
struct lean_results_1 _res = l_Lean_Meta_whnfForall(v_recursorType_570_, v_a_573_, v_a_574_, v_a_575_, v_a_576_);
v___y_607_ = _res.v0;
v___y_608_ = _res.v1;
}
if (v___y_608_ == 0)
{
uint8_t v___x_616_; 
v___x_616_ = l_Lean_Expr_isForall(v___y_607_);
if (v___x_616_ == 0)
{
lean_dec(v___y_607_);
lean_dec(v_minorIdx_568_);
lean_dec(v_pos_567_);
lean_dec(v_baseSubst_564_);
lean_dec_ref(v_major_562_);
goto v___jp_609_;
}
else
{
lean_object* v_numArgs_617_; uint8_t v___x_618_; lean_object* v___y_620_; lean_object* v___y_621_; lean_object* v___y_622_; uint8_t v___y_623_; lean_object* v___y_624_; lean_object* v___y_625_; lean_object* v___y_626_; lean_object* v___y_627_; lean_object* v___y_628_; lean_object* v___y_629_; lean_object* v___y_630_; lean_object* v___y_631_; lean_object* v___y_632_; lean_object* v___y_633_; uint8_t v___y_634_; lean_object* v___y_657_; lean_object* v___y_658_; lean_object* v___y_659_; lean_object* v___y_660_; lean_object* v___y_661_; lean_object* v___y_662_; lean_object* v___y_663_; uint8_t v___y_664_; lean_object* v___y_665_; lean_object* v___y_666_; lean_object* v___y_667_; lean_object* v___y_668_; lean_object* v___y_669_; lean_object* v___y_670_; lean_object* v___y_680_; lean_object* v___y_681_; uint8_t v___y_682_; lean_object* v___y_683_; lean_object* v___y_684_; lean_object* v___y_685_; lean_object* v___y_686_; lean_object* v___y_687_; lean_object* v___y_688_; lean_object* v___y_689_; lean_object* v___y_690_; lean_object* v___y_691_; lean_object* v___y_692_; lean_object* v___y_715_; lean_object* v___y_716_; uint8_t v___y_717_; lean_object* v___y_718_; lean_object* v___y_719_; lean_object* v___y_720_; lean_object* v___y_721_; lean_object* v___y_722_; lean_object* v___y_723_; lean_object* v___y_735_; lean_object* v___y_736_; lean_object* v___y_737_; lean_object* v___y_738_; lean_object* v___y_739_; lean_object* v___y_740_; lean_object* v___y_741_; uint8_t v___y_742_; lean_object* v___y_752_; lean_object* v___y_753_; uint8_t v___y_754_; lean_object* v___y_755_; lean_object* v___y_756_; lean_object* v___y_757_; lean_object* v___y_758_; lean_object* v___y_759_; 
v_numArgs_617_ = lean_ctor_get(v_recursorInfo_560_, 3);
v___x_618_ = lean_nat_dec_lt(v_pos_567_, v_numArgs_617_);
if (v___x_618_ == 0)
{
lean_dec(v___y_607_);
lean_dec(v_minorIdx_568_);
lean_dec(v_pos_567_);
lean_dec(v_baseSubst_564_);
lean_dec_ref(v_major_562_);
goto v___jp_609_;
}
else
{
lean_object* v___x_793_; uint8_t v___x_794_; 
v___x_793_ = l_Lean_Meta_RecursorInfo_firstIndexPos(v_recursorInfo_560_);
v___x_794_ = lean_nat_dec_eq(v_pos_567_, v___x_793_);
lean_dec(v___x_793_);
if (v___x_794_ == 0)
{
lean_object* v___y_795_; uint8_t v___y_796_; 
lean_inc(v_mvarId_558_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_558_, v_a_573_, v_a_574_, v_a_575_, v_a_576_);
v___y_795_ = _res.v0;
v___y_796_ = _res.v1;
}
if (v___y_796_ == 0)
{
lean_object* v___y_798_; lean_object* v___y_799_; lean_object* v___y_800_; lean_object* v___y_801_; uint8_t v___x_813_; 
v___x_813_ = lean_nat_dec_le(v_numMinors_566_, v_minorIdx_568_);
if (v___x_813_ == 0)
{
v___y_798_ = v_a_573_;
v___y_799_ = v_a_574_;
v___y_800_ = v_a_575_;
v___y_801_ = v_a_576_;
goto v___jp_797_;
}
else
{
lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___y_817_; uint8_t v___y_818_; 
v___x_814_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__1));
lean_inc(v_mvarId_558_);
v___x_815_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_815_, 0, v_mvarId_558_);
v___x_816_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9));
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___x_814_, v___x_815_, v___x_816_, v_a_573_, v_a_574_, v_a_575_, v_a_576_);
v___y_817_ = _res.v0;
v___y_818_ = _res.v1;
}
if (v___y_818_ == 0)
{
lean_dec(v___y_817_);
v___y_798_ = v_a_573_;
v___y_799_ = v_a_574_;
v___y_800_ = v_a_575_;
v___y_801_ = v_a_576_;
goto v___jp_797_;
}
else
{
uint8_t v_tag_819_; 
lean_dec(v___y_795_);
lean_dec(v___y_607_);
lean_dec_ref(v_subgoals_572_);
lean_dec_ref(v_recursor_569_);
lean_dec(v_minorIdx_568_);
lean_dec(v_pos_567_);
lean_dec(v_baseSubst_564_);
lean_dec_ref(v_major_562_);
lean_dec(v_mvarId_558_);
v_tag_819_ = 1;
struct lean_results_1 _res = {v___y_817_, v_tag_819_};
return _res;
}
}
v___jp_797_:
{
if (lean_obj_tag(v___y_607_) == 7)
{
lean_object* v_binderName_802_; lean_object* v_binderType_803_; uint8_t v_binderInfo_804_; lean_object* v___x_805_; lean_object* v___x_806_; uint8_t v___x_807_; 
v_binderName_802_ = lean_ctor_get(v___y_607_, 0);
v_binderType_803_ = lean_ctor_get(v___y_607_, 1);
v_binderInfo_804_ = lean_ctor_get_uint8(v___y_607_, sizeof(void*)*3 + 8);
v___x_805_ = l_Lean_Expr_headBeta(v_binderType_803_);
v___x_806_ = lean_unsigned_to_nat(1u);
v___x_807_ = lean_nat_dec_eq(v_numMinors_566_, v___x_806_);
if (v___x_807_ == 0)
{
lean_object* v___x_808_; lean_object* v___x_809_; 
v___x_808_ = l_Lean_Name_eraseMacroScopes(v_binderName_802_);
v___x_809_ = l_Lean_Name_append(v___y_795_, v___x_808_);
v___y_752_ = v___x_805_;
v___y_753_ = v___y_801_;
v___y_754_ = v_binderInfo_804_;
v___y_755_ = v___y_800_;
v___y_756_ = v___y_799_;
v___y_757_ = v___y_798_;
v___y_758_ = v___x_806_;
v___y_759_ = v___x_809_;
goto v___jp_751_;
}
else
{
v___y_752_ = v___x_805_;
v___y_753_ = v___y_801_;
v___y_754_ = v_binderInfo_804_;
v___y_755_ = v___y_800_;
v___y_756_ = v___y_799_;
v___y_757_ = v___y_798_;
v___y_758_ = v___x_806_;
v___y_759_ = v___y_795_;
goto v___jp_751_;
}
}
else
{
lean_object* v___x_810_; 
lean_dec(v___y_795_);
lean_dec(v___y_607_);
lean_dec_ref(v_subgoals_572_);
lean_dec_ref(v_recursor_569_);
lean_dec(v_minorIdx_568_);
lean_dec(v_pos_567_);
lean_dec(v_baseSubst_564_);
lean_dec_ref(v_major_562_);
lean_dec(v_mvarId_558_);
v___x_810_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__15, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__15_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__15);
return l_panic___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__4(v___x_810_, v___y_798_, v___y_799_, v___y_800_, v___y_801_);
}
}
}
else
{
uint8_t v_tag_820_; 
lean_dec(v___y_607_);
lean_dec_ref(v_subgoals_572_);
lean_dec_ref(v_recursor_569_);
lean_dec(v_minorIdx_568_);
lean_dec(v_pos_567_);
lean_dec(v_baseSubst_564_);
lean_dec_ref(v_major_562_);
lean_dec(v_mvarId_558_);
v_tag_820_ = 1;
struct lean_results_1 _res = {v___y_795_, v_tag_820_};
return _res;
}
}
else
{
lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v_fst_824_; lean_object* v_snd_825_; uint8_t v___x_835_; 
v___x_821_ = lean_unsigned_to_nat(0u);
v___x_822_ = lean_array_get_size(v_indices_563_);
v___x_835_ = lean_nat_dec_lt(v___x_821_, v___x_822_);
if (v___x_835_ == 0)
{
v_fst_824_ = v_recursor_569_;
v_snd_825_ = v___y_607_;
goto v___jp_823_;
}
else
{
lean_object* v___x_836_; size_t v___x_837_; size_t v___x_838_; lean_object* v___y_839_; uint8_t v___y_840_; 
v___x_836_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_836_, 0, v_recursor_569_);
lean_ctor_set(v___x_836_, 1, v___y_607_);
v___x_837_ = ((size_t)0ULL);
v___x_838_ = lean_usize_of_nat(v___x_822_);
lean_inc(v_mvarId_558_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__5(v_mvarId_558_, v_indices_563_, v___x_837_, v___x_838_, v___x_836_, v_a_573_, v_a_574_, v_a_575_, v_a_576_);
v___y_839_ = _res.v0;
v___y_840_ = _res.v1;
}
if (v___y_840_ == 0)
{
lean_object* v_fst_841_; lean_object* v_snd_842_; 
v_fst_841_ = lean_ctor_get(v___y_839_, 0);
lean_inc(v_fst_841_);
v_snd_842_ = lean_ctor_get(v___y_839_, 1);
lean_inc(v_snd_842_);
lean_dec(v___y_839_);
v_fst_824_ = v_fst_841_;
v_snd_825_ = v_snd_842_;
goto v___jp_823_;
}
else
{
uint8_t v_tag_843_; 
lean_dec_ref(v_subgoals_572_);
lean_dec(v_minorIdx_568_);
lean_dec(v_pos_567_);
lean_dec(v_baseSubst_564_);
lean_dec_ref(v_major_562_);
lean_dec(v_mvarId_558_);
v_tag_843_ = 1;
struct lean_results_1 _res = {v___y_839_, v_tag_843_};
return _res;
}
}
v___jp_823_:
{
lean_object* v___x_826_; lean_object* v___y_827_; uint8_t v___y_828_; 
lean_inc_ref(v_major_562_);
v___x_826_ = l_Lean_Expr_app___override(v_fst_824_, v_major_562_);
lean_inc(v_mvarId_558_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTypeBody(v_mvarId_558_, v_snd_825_, v_major_562_, v_a_573_, v_a_574_, v_a_575_, v_a_576_);
v___y_827_ = _res.v0;
v___y_828_ = _res.v1;
}
if (v___y_828_ == 0)
{
lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; 
v___x_829_ = lean_unsigned_to_nat(1u);
v___x_830_ = lean_nat_add(v_pos_567_, v___x_829_);
lean_dec(v_pos_567_);
v___x_831_ = lean_nat_add(v___x_830_, v___x_822_);
lean_dec(v___x_830_);
v_pos_567_ = v___x_831_;
v_recursor_569_ = v___x_826_;
v_recursorType_570_ = v___y_827_;
v_consumedMajor_571_ = v___x_616_;
goto _start;
}
else
{
uint8_t v_tag_834_; 
lean_dec_ref(v___x_826_);
lean_dec_ref(v_subgoals_572_);
lean_dec(v_minorIdx_568_);
lean_dec(v_pos_567_);
lean_dec(v_baseSubst_564_);
lean_dec_ref(v_major_562_);
lean_dec(v_mvarId_558_);
v_tag_834_ = 1;
struct lean_results_1 _res = {v___y_827_, v_tag_834_};
return _res;
}
}
}
}
v___jp_619_:
{
lean_object* v___y_635_; uint8_t v___y_636_; 
{
struct lean_results_1 _res = l_Lean_Meta_introNCore(v___y_631_, v___y_627_, v___y_624_, v___y_634_, v___y_623_, v___y_632_, v___y_629_, v___y_630_, v___y_620_);
v___y_635_ = _res.v0;
v___y_636_ = _res.v1;
}
if (v___y_636_ == 0)
{
lean_object* v_fst_637_; lean_object* v_snd_638_; lean_object* v___x_639_; lean_object* v___y_640_; uint8_t v___y_641_; 
v_fst_637_ = lean_ctor_get(v___y_635_, 0);
lean_inc(v_fst_637_);
v_snd_638_ = lean_ctor_get(v___y_635_, 1);
lean_inc(v_snd_638_);
lean_dec(v___y_635_);
v___x_639_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_introNCore(v_snd_638_, v___y_622_, v___x_639_, v___y_623_, v___x_618_, v___y_632_, v___y_629_, v___y_630_, v___y_620_);
v___y_640_ = _res.v0;
v___y_641_ = _res.v1;
}
if (v___y_641_ == 0)
{
lean_object* v_fst_642_; lean_object* v_snd_643_; lean_object* v___x_644_; size_t v_sz_645_; size_t v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; 
v_fst_642_ = lean_ctor_get(v___y_640_, 0);
lean_inc(v_fst_642_);
v_snd_643_ = lean_ctor_get(v___y_640_, 1);
lean_inc(v_snd_643_);
lean_dec(v___y_640_);
lean_inc(v_baseSubst_564_);
lean_inc(v___y_626_);
v___x_644_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__2___redArg(v___y_628_, v_reverted_561_, v_fst_642_, v___y_626_, v___y_626_, v_baseSubst_564_);
lean_dec(v___y_626_);
lean_dec(v_fst_642_);
lean_dec(v___y_628_);
v_sz_645_ = lean_array_size(v_fst_637_);
v___x_646_ = ((size_t)0ULL);
v___x_647_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__3(v_sz_645_, v___x_646_, v_fst_637_);
v___x_648_ = lean_nat_add(v_pos_567_, v___y_633_);
lean_dec(v_pos_567_);
v___x_649_ = lean_nat_add(v_minorIdx_568_, v___y_633_);
lean_dec(v_minorIdx_568_);
v___x_650_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_650_, 0, v_snd_643_);
lean_ctor_set(v___x_650_, 1, v___x_647_);
lean_ctor_set(v___x_650_, 2, v___x_644_);
v___x_651_ = lean_array_push(v_subgoals_572_, v___x_650_);
v_pos_567_ = v___x_648_;
v_minorIdx_568_ = v___x_649_;
v_recursor_569_ = v___y_621_;
v_recursorType_570_ = v___y_625_;
v_subgoals_572_ = v___x_651_;
v_a_573_ = v___y_632_;
v_a_574_ = v___y_629_;
v_a_575_ = v___y_630_;
v_a_576_ = v___y_620_;
goto _start;
}
else
{
uint8_t v_tag_654_; 
lean_dec(v_fst_637_);
lean_dec(v___y_628_);
lean_dec(v___y_626_);
lean_dec_ref(v___y_625_);
lean_dec_ref(v___y_621_);
lean_dec_ref(v_subgoals_572_);
lean_dec(v_minorIdx_568_);
lean_dec(v_pos_567_);
lean_dec(v_baseSubst_564_);
lean_dec_ref(v_major_562_);
lean_dec(v_mvarId_558_);
v_tag_654_ = 1;
struct lean_results_1 _res = {v___y_640_, v_tag_654_};
return _res;
}
}
else
{
uint8_t v_tag_655_; 
lean_dec(v___y_628_);
lean_dec(v___y_626_);
lean_dec_ref(v___y_625_);
lean_dec(v___y_622_);
lean_dec_ref(v___y_621_);
lean_dec_ref(v_subgoals_572_);
lean_dec(v_minorIdx_568_);
lean_dec(v_pos_567_);
lean_dec(v_baseSubst_564_);
lean_dec_ref(v_major_562_);
lean_dec(v_mvarId_558_);
v_tag_655_ = 1;
struct lean_results_1 _res = {v___y_635_, v_tag_655_};
return _res;
}
}
v___jp_656_:
{
lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___y_673_; uint8_t v___y_674_; 
v___x_671_ = l_Lean_Expr_mvarId_x21(v___y_660_);
lean_dec_ref(v___y_660_);
v___x_672_ = l_Lean_Expr_fvarId_x21(v_major_562_);
{
struct lean_results_1 _res = l_Lean_MVarId_tryClear(v___x_671_, v___x_672_, v___y_667_, v___y_668_, v___y_669_, v___y_670_);
v___y_673_ = _res.v0;
v___y_674_ = _res.v1;
}
if (v___y_674_ == 0)
{
uint8_t v_explicit_675_; 
v_explicit_675_ = lean_ctor_get_uint8(v___y_657_, sizeof(void*)*1);
if (v_explicit_675_ == 0)
{
lean_object* v_varNames_676_; 
v_varNames_676_ = lean_ctor_get(v___y_657_, 0);
lean_inc(v_varNames_676_);
lean_dec_ref(v___y_657_);
v___y_620_ = v___y_670_;
v___y_621_ = v___y_659_;
v___y_622_ = v___y_663_;
v___y_623_ = v___y_664_;
v___y_624_ = v_varNames_676_;
v___y_625_ = v___y_665_;
v___y_626_ = v___y_658_;
v___y_627_ = v___y_661_;
v___y_628_ = v___y_662_;
v___y_629_ = v___y_668_;
v___y_630_ = v___y_669_;
v___y_631_ = v___y_673_;
v___y_632_ = v___y_667_;
v___y_633_ = v___y_666_;
v___y_634_ = v___x_618_;
goto v___jp_619_;
}
else
{
lean_object* v_varNames_677_; 
v_varNames_677_ = lean_ctor_get(v___y_657_, 0);
lean_inc(v_varNames_677_);
lean_dec_ref(v___y_657_);
v___y_620_ = v___y_670_;
v___y_621_ = v___y_659_;
v___y_622_ = v___y_663_;
v___y_623_ = v___y_664_;
v___y_624_ = v_varNames_677_;
v___y_625_ = v___y_665_;
v___y_626_ = v___y_658_;
v___y_627_ = v___y_661_;
v___y_628_ = v___y_662_;
v___y_629_ = v___y_668_;
v___y_630_ = v___y_669_;
v___y_631_ = v___y_673_;
v___y_632_ = v___y_667_;
v___y_633_ = v___y_666_;
v___y_634_ = v___y_664_;
goto v___jp_619_;
}
}
else
{
uint8_t v_tag_678_; 
lean_dec_ref(v___y_665_);
lean_dec(v___y_663_);
lean_dec(v___y_662_);
lean_dec(v___y_661_);
lean_dec_ref(v___y_659_);
lean_dec(v___y_658_);
lean_dec_ref(v___y_657_);
lean_dec_ref(v_subgoals_572_);
lean_dec(v_minorIdx_568_);
lean_dec(v_pos_567_);
lean_dec(v_baseSubst_564_);
lean_dec_ref(v_major_562_);
lean_dec(v_mvarId_558_);
v_tag_678_ = 1;
struct lean_results_1 _res = {v___y_673_, v_tag_678_};
return _res;
}
}
v___jp_679_:
{
lean_object* v___y_693_; uint8_t v___y_694_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_686_, v___y_683_, v___y_690_, v___y_684_, v___y_688_, v___y_680_);
v___y_693_ = _res.v0;
v___y_694_ = _res.v1;
}
if (v___y_694_ == 0)
{
lean_object* v___x_695_; lean_object* v___y_696_; uint8_t v___y_697_; 
lean_inc(v___y_693_);
v___x_695_ = l_Lean_Expr_app___override(v_recursor_569_, v___y_693_);
lean_inc(v_mvarId_558_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTypeBody(v_mvarId_558_, v___y_607_, v___y_693_, v___y_690_, v___y_684_, v___y_688_, v___y_680_);
v___y_696_ = _res.v0;
v___y_697_ = _res.v1;
}
if (v___y_697_ == 0)
{
lean_object* v_toCold_698_; lean_object* v_options_699_; uint8_t v_hasTrace_700_; 
v_toCold_698_ = lean_ctor_get(v___y_688_, 0);
v_options_699_ = lean_ctor_get(v_toCold_698_, 2);
v_hasTrace_700_ = lean_ctor_get_uint8(v_options_699_, sizeof(void*)*1);
if (v_hasTrace_700_ == 0)
{
v___y_657_ = v___y_692_;
v___y_658_ = v___y_685_;
v___y_659_ = v___x_695_;
v___y_660_ = v___y_693_;
v___y_661_ = v___y_687_;
v___y_662_ = v___y_689_;
v___y_663_ = v___y_681_;
v___y_664_ = v___y_682_;
v___y_665_ = v___y_696_;
v___y_666_ = v___y_691_;
v___y_667_ = v___y_690_;
v___y_668_ = v___y_684_;
v___y_669_ = v___y_688_;
v___y_670_ = v___y_680_;
goto v___jp_656_;
}
else
{
lean_object* v_inheritedTraceOptions_701_; lean_object* v___x_702_; lean_object* v___x_703_; uint8_t v___x_704_; 
v_inheritedTraceOptions_701_ = lean_ctor_get(v_toCold_698_, 11);
v___x_702_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__2));
v___x_703_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__5, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__5_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__5);
v___x_704_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_701_, v_options_699_, v___x_703_);
if (v___x_704_ == 0)
{
v___y_657_ = v___y_692_;
v___y_658_ = v___y_685_;
v___y_659_ = v___x_695_;
v___y_660_ = v___y_693_;
v___y_661_ = v___y_687_;
v___y_662_ = v___y_689_;
v___y_663_ = v___y_681_;
v___y_664_ = v___y_682_;
v___y_665_ = v___y_696_;
v___y_666_ = v___y_691_;
v___y_667_ = v___y_690_;
v___y_668_ = v___y_684_;
v___y_669_ = v___y_688_;
v___y_670_ = v___y_680_;
goto v___jp_656_;
}
else
{
lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___y_709_; uint8_t v___y_710_; 
v___x_705_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__11, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__11_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__11);
v___x_706_ = l_Lean_Expr_fvarId_x21(v_major_562_);
v___x_707_ = l_Lean_MessageData_ofName(v___x_706_);
v___x_708_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_708_, 0, v___x_705_);
lean_ctor_set(v___x_708_, 1, v___x_707_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1(v___x_702_, v___x_708_, v___y_690_, v___y_684_, v___y_688_, v___y_680_);
v___y_709_ = _res.v0;
v___y_710_ = _res.v1;
}
if (v___y_710_ == 0)
{
lean_dec(v___y_709_);
v___y_657_ = v___y_692_;
v___y_658_ = v___y_685_;
v___y_659_ = v___x_695_;
v___y_660_ = v___y_693_;
v___y_661_ = v___y_687_;
v___y_662_ = v___y_689_;
v___y_663_ = v___y_681_;
v___y_664_ = v___y_682_;
v___y_665_ = v___y_696_;
v___y_666_ = v___y_691_;
v___y_667_ = v___y_690_;
v___y_668_ = v___y_684_;
v___y_669_ = v___y_688_;
v___y_670_ = v___y_680_;
goto v___jp_656_;
}
else
{
uint8_t v_tag_711_; 
lean_dec(v___y_696_);
lean_dec_ref(v___x_695_);
lean_dec(v___y_693_);
lean_dec_ref(v___y_692_);
lean_dec(v___y_689_);
lean_dec(v___y_687_);
lean_dec(v___y_685_);
lean_dec(v___y_681_);
lean_dec_ref(v_subgoals_572_);
lean_dec(v_minorIdx_568_);
lean_dec(v_pos_567_);
lean_dec(v_baseSubst_564_);
lean_dec_ref(v_major_562_);
lean_dec(v_mvarId_558_);
v_tag_711_ = 1;
struct lean_results_1 _res = {v___y_709_, v_tag_711_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_712_; 
lean_dec_ref(v___x_695_);
lean_dec(v___y_693_);
lean_dec_ref(v___y_692_);
lean_dec(v___y_689_);
lean_dec(v___y_687_);
lean_dec(v___y_685_);
lean_dec(v___y_681_);
lean_dec_ref(v_subgoals_572_);
lean_dec(v_minorIdx_568_);
lean_dec(v_pos_567_);
lean_dec(v_baseSubst_564_);
lean_dec_ref(v_major_562_);
lean_dec(v_mvarId_558_);
v_tag_712_ = 1;
struct lean_results_1 _res = {v___y_696_, v_tag_712_};
return _res;
}
}
else
{
uint8_t v_tag_713_; 
lean_dec_ref(v___y_692_);
lean_dec(v___y_689_);
lean_dec(v___y_687_);
lean_dec(v___y_685_);
lean_dec(v___y_681_);
lean_dec(v___y_607_);
lean_dec_ref(v_subgoals_572_);
lean_dec_ref(v_recursor_569_);
lean_dec(v_minorIdx_568_);
lean_dec(v_pos_567_);
lean_dec(v_baseSubst_564_);
lean_dec_ref(v_major_562_);
lean_dec(v_mvarId_558_);
v_tag_713_ = 1;
struct lean_results_1 _res = {v___y_693_, v_tag_713_};
return _res;
}
}
v___jp_714_:
{
lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; uint8_t v___x_730_; 
v___x_724_ = lean_nat_sub(v___y_719_, v_initialArity_565_);
lean_dec(v___y_719_);
v___x_725_ = lean_array_get_size(v_reverted_561_);
v___x_726_ = lean_array_get_size(v_indices_563_);
v___x_727_ = lean_nat_sub(v___x_725_, v___x_726_);
v___x_728_ = lean_nat_sub(v___x_727_, v___y_718_);
lean_dec(v___x_727_);
v___x_729_ = lean_array_get_size(v_givenNames_559_);
v___x_730_ = lean_nat_dec_lt(v_minorIdx_568_, v___x_729_);
if (v___x_730_ == 0)
{
lean_object* v___x_731_; lean_object* v___x_732_; 
v___x_731_ = lean_box(0);
v___x_732_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_732_, 0, v___x_731_);
lean_ctor_set_uint8(v___x_732_, sizeof(void*)*1, v___x_730_);
v___y_680_ = v___y_723_;
v___y_681_ = v___x_728_;
v___y_682_ = v___y_717_;
v___y_683_ = v___y_715_;
v___y_684_ = v___y_721_;
v___y_685_ = v___x_725_;
v___y_686_ = v___y_716_;
v___y_687_ = v___x_724_;
v___y_688_ = v___y_722_;
v___y_689_ = v___x_726_;
v___y_690_ = v___y_720_;
v___y_691_ = v___y_718_;
v___y_692_ = v___x_732_;
goto v___jp_679_;
}
else
{
lean_object* v___x_733_; 
v___x_733_ = lean_array_fget_borrowed(v_givenNames_559_, v_minorIdx_568_);
lean_inc(v___x_733_);
v___y_680_ = v___y_723_;
v___y_681_ = v___x_728_;
v___y_682_ = v___y_717_;
v___y_683_ = v___y_715_;
v___y_684_ = v___y_721_;
v___y_685_ = v___x_725_;
v___y_686_ = v___y_716_;
v___y_687_ = v___x_724_;
v___y_688_ = v___y_722_;
v___y_689_ = v___x_726_;
v___y_690_ = v___y_720_;
v___y_691_ = v___y_718_;
v___y_692_ = v___x_733_;
goto v___jp_679_;
}
}
v___jp_734_:
{
lean_object* v___x_743_; uint8_t v___x_744_; 
lean_inc_ref(v___y_736_);
v___x_743_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTargetArity(v___y_736_);
v___x_744_ = lean_nat_dec_lt(v___x_743_, v_initialArity_565_);
if (v___x_744_ == 0)
{
v___y_715_ = v___y_735_;
v___y_716_ = v___y_736_;
v___y_717_ = v___y_742_;
v___y_718_ = v___y_741_;
v___y_719_ = v___x_743_;
v___y_720_ = v___y_740_;
v___y_721_ = v___y_739_;
v___y_722_ = v___y_738_;
v___y_723_ = v___y_737_;
goto v___jp_714_;
}
else
{
lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___y_748_; uint8_t v___y_749_; 
v___x_745_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__1));
lean_inc(v_mvarId_558_);
v___x_746_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_746_, 0, v_mvarId_558_);
v___x_747_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9));
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___x_745_, v___x_746_, v___x_747_, v___y_740_, v___y_739_, v___y_738_, v___y_737_);
v___y_748_ = _res.v0;
v___y_749_ = _res.v1;
}
if (v___y_749_ == 0)
{
lean_dec(v___y_748_);
v___y_715_ = v___y_735_;
v___y_716_ = v___y_736_;
v___y_717_ = v___y_742_;
v___y_718_ = v___y_741_;
v___y_719_ = v___x_743_;
v___y_720_ = v___y_740_;
v___y_721_ = v___y_739_;
v___y_722_ = v___y_738_;
v___y_723_ = v___y_737_;
goto v___jp_714_;
}
else
{
uint8_t v_tag_750_; 
lean_dec(v___x_743_);
lean_dec_ref(v___y_736_);
lean_dec(v___y_735_);
lean_dec(v___y_607_);
lean_dec_ref(v_subgoals_572_);
lean_dec_ref(v_recursor_569_);
lean_dec(v_minorIdx_568_);
lean_dec(v_pos_567_);
lean_dec(v_baseSubst_564_);
lean_dec_ref(v_major_562_);
lean_dec(v_mvarId_558_);
v_tag_750_ = 1;
struct lean_results_1 _res = {v___y_748_, v_tag_750_};
return _res;
}
}
}
v___jp_751_:
{
uint8_t v___x_760_; 
v___x_760_ = l_Lean_BinderInfo_isInstImplicit(v___y_754_);
if (v___x_760_ == 0)
{
v___y_735_ = v___y_759_;
v___y_736_ = v___y_752_;
v___y_737_ = v___y_753_;
v___y_738_ = v___y_755_;
v___y_739_ = v___y_756_;
v___y_740_ = v___y_757_;
v___y_741_ = v___y_758_;
v___y_742_ = v___x_760_;
goto v___jp_734_;
}
else
{
lean_object* v___x_761_; lean_object* v___x_762_; uint8_t v___x_763_; 
v___x_761_ = lean_array_get_size(v_givenNames_559_);
v___x_762_ = lean_unsigned_to_nat(0u);
v___x_763_ = lean_nat_dec_eq(v___x_761_, v___x_762_);
if (v___x_763_ == 0)
{
v___y_735_ = v___y_759_;
v___y_736_ = v___y_752_;
v___y_737_ = v___y_753_;
v___y_738_ = v___y_755_;
v___y_739_ = v___y_756_;
v___y_740_ = v___y_757_;
v___y_741_ = v___y_758_;
v___y_742_ = v___x_763_;
goto v___jp_734_;
}
else
{
lean_object* v___x_764_; lean_object* v___y_765_; uint8_t v___y_766_; 
v___x_764_ = lean_box(0);
lean_inc_ref(v___y_752_);
{
struct lean_results_1 _res = l_Lean_Meta_synthInstance_x3f(v___y_752_, v___x_764_, v___y_757_, v___y_756_, v___y_755_, v___y_753_);
v___y_765_ = _res.v0;
v___y_766_ = _res.v1;
}
if (v___y_766_ == 0)
{
if (!lean_is_scalar(v___y_765_))
{
lean_object* v_val_783_; lean_object* v___x_784_; lean_object* v___y_785_; uint8_t v___y_786_; 
lean_dec(v___y_759_);
lean_dec_ref(v___y_752_);
v_val_783_ = lean_ctor_get(v___y_765_, 0);
lean_inc_n(v_val_783_, 2);
lean_dec_ref_known(v___y_765_, 1);
v___x_784_ = l_Lean_Expr_app___override(v_recursor_569_, v_val_783_);
lean_inc(v_mvarId_558_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTypeBody(v_mvarId_558_, v___y_607_, v_val_783_, v___y_757_, v___y_756_, v___y_755_, v___y_753_);
v___y_785_ = _res.v0;
v___y_786_ = _res.v1;
}
lean_dec(v_val_783_);
if (v___y_786_ == 0)
{
lean_object* v___x_787_; lean_object* v___x_788_; 
v___x_787_ = lean_nat_add(v_pos_567_, v___y_758_);
lean_dec(v_pos_567_);
v___x_788_ = lean_nat_add(v_minorIdx_568_, v___y_758_);
lean_dec(v_minorIdx_568_);
v_pos_567_ = v___x_787_;
v_minorIdx_568_ = v___x_788_;
v_recursor_569_ = v___x_784_;
v_recursorType_570_ = v___y_785_;
v_a_573_ = v___y_757_;
v_a_574_ = v___y_756_;
v_a_575_ = v___y_755_;
v_a_576_ = v___y_753_;
goto _start;
}
else
{
uint8_t v_tag_791_; 
lean_dec_ref(v___x_784_);
lean_dec_ref(v_subgoals_572_);
lean_dec(v_minorIdx_568_);
lean_dec(v_pos_567_);
lean_dec(v_baseSubst_564_);
lean_dec_ref(v_major_562_);
lean_dec(v_mvarId_558_);
v_tag_791_ = 1;
struct lean_results_1 _res = {v___y_785_, v_tag_791_};
return _res;
}
}
else
{
lean_object* v___y_767_; uint8_t v___y_768_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_752_, v___y_759_, v___y_757_, v___y_756_, v___y_755_, v___y_753_);
v___y_767_ = _res.v0;
v___y_768_ = _res.v1;
}
if (v___y_768_ == 0)
{
lean_object* v___x_769_; lean_object* v___y_770_; uint8_t v___y_771_; 
lean_inc(v___y_767_);
v___x_769_ = l_Lean_Expr_app___override(v_recursor_569_, v___y_767_);
lean_inc(v_mvarId_558_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTypeBody(v_mvarId_558_, v___y_607_, v___y_767_, v___y_757_, v___y_756_, v___y_755_, v___y_753_);
v___y_770_ = _res.v0;
v___y_771_ = _res.v1;
}
if (v___y_771_ == 0)
{
lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; 
v___x_772_ = lean_nat_add(v_pos_567_, v___y_758_);
lean_dec(v_pos_567_);
v___x_773_ = lean_nat_add(v_minorIdx_568_, v___y_758_);
lean_dec(v_minorIdx_568_);
v___x_774_ = l_Lean_Expr_mvarId_x21(v___y_767_);
lean_dec(v___y_767_);
v___x_775_ = ((lean_object*)(l_Lean_Meta_instInhabitedInductionSubgoal_default___closed__0));
v___x_776_ = lean_box(0);
v___x_777_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_777_, 0, v___x_774_);
lean_ctor_set(v___x_777_, 1, v___x_775_);
lean_ctor_set(v___x_777_, 2, v___x_776_);
v___x_778_ = lean_array_push(v_subgoals_572_, v___x_777_);
v_pos_567_ = v___x_772_;
v_minorIdx_568_ = v___x_773_;
v_recursor_569_ = v___x_769_;
v_recursorType_570_ = v___y_770_;
v_subgoals_572_ = v___x_778_;
v_a_573_ = v___y_757_;
v_a_574_ = v___y_756_;
v_a_575_ = v___y_755_;
v_a_576_ = v___y_753_;
goto _start;
}
else
{
uint8_t v_tag_781_; 
lean_dec_ref(v___x_769_);
lean_dec(v___y_767_);
lean_dec_ref(v_subgoals_572_);
lean_dec(v_minorIdx_568_);
lean_dec(v_pos_567_);
lean_dec(v_baseSubst_564_);
lean_dec_ref(v_major_562_);
lean_dec(v_mvarId_558_);
v_tag_781_ = 1;
struct lean_results_1 _res = {v___y_770_, v_tag_781_};
return _res;
}
}
else
{
uint8_t v_tag_782_; 
lean_dec(v___y_607_);
lean_dec_ref(v_subgoals_572_);
lean_dec_ref(v_recursor_569_);
lean_dec(v_minorIdx_568_);
lean_dec(v_pos_567_);
lean_dec(v_baseSubst_564_);
lean_dec_ref(v_major_562_);
lean_dec(v_mvarId_558_);
v_tag_782_ = 1;
struct lean_results_1 _res = {v___y_767_, v_tag_782_};
return _res;
}
}
}
else
{
uint8_t v_tag_792_; 
lean_dec(v___y_759_);
lean_dec_ref(v___y_752_);
lean_dec(v___y_607_);
lean_dec_ref(v_subgoals_572_);
lean_dec_ref(v_recursor_569_);
lean_dec(v_minorIdx_568_);
lean_dec(v_pos_567_);
lean_dec(v_baseSubst_564_);
lean_dec_ref(v_major_562_);
lean_dec(v_mvarId_558_);
v_tag_792_ = 1;
struct lean_results_1 _res = {v___y_765_, v_tag_792_};
return _res;
}
}
}
}
}
v___jp_609_:
{
if (v_consumedMajor_571_ == 0)
{
lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___y_613_; uint8_t v___y_614_; 
v___x_610_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__1));
lean_inc(v_mvarId_558_);
v___x_611_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_611_, 0, v_mvarId_558_);
v___x_612_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9));
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___x_610_, v___x_611_, v___x_612_, v_a_573_, v_a_574_, v_a_575_, v_a_576_);
v___y_613_ = _res.v0;
v___y_614_ = _res.v1;
}
if (v___y_614_ == 0)
{
lean_dec(v___y_613_);
v___y_579_ = v_a_573_;
v___y_580_ = v_a_574_;
v___y_581_ = v_a_575_;
v___y_582_ = v_a_576_;
goto v___jp_578_;
}
else
{
uint8_t v_tag_615_; 
lean_dec_ref(v_subgoals_572_);
lean_dec_ref(v_recursor_569_);
lean_dec(v_mvarId_558_);
v_tag_615_ = 1;
struct lean_results_1 _res = {v___y_613_, v_tag_615_};
return _res;
}
}
else
{
v___y_579_ = v_a_573_;
v___y_580_ = v_a_574_;
v___y_581_ = v_a_575_;
v___y_582_ = v_a_576_;
goto v___jp_578_;
}
}
}
else
{
uint8_t v_tag_844_; 
lean_dec_ref(v_subgoals_572_);
lean_dec_ref(v_recursor_569_);
lean_dec(v_minorIdx_568_);
lean_dec(v_pos_567_);
lean_dec(v_baseSubst_564_);
lean_dec_ref(v_major_562_);
lean_dec(v_mvarId_558_);
v_tag_844_ = 1;
struct lean_results_1 _res = {v___y_607_, v_tag_844_};
return _res;
}
v___jp_578_:
{
lean_object* v___y_583_; uint8_t v___y_584_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0___redArg(v_mvarId_558_, v_recursor_569_, v___y_580_);
v___y_583_ = _res.v0;
v___y_584_ = _res.v1;
}
if (v___y_584_ == 0)
{
lean_object* v_toCold_585_; lean_object* v_options_586_; uint8_t v_hasTrace_587_; 
lean_dec(v___y_583_);
v_toCold_585_ = lean_ctor_get(v___y_581_, 0);
v_options_586_ = lean_ctor_get(v_toCold_585_, 2);
v_hasTrace_587_ = lean_ctor_get_uint8(v_options_586_, sizeof(void*)*1);
if (v_hasTrace_587_ == 0)
{
uint8_t v_tag_588_; 
v_tag_588_ = 0;
struct lean_results_1 _res = {v_subgoals_572_, v_tag_588_};
return _res;
}
else
{
lean_object* v_inheritedTraceOptions_589_; lean_object* v___x_590_; lean_object* v___x_591_; uint8_t v___x_592_; 
v_inheritedTraceOptions_589_ = lean_ctor_get(v_toCold_585_, 11);
v___x_590_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__2));
v___x_591_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__5, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__5_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__5);
v___x_592_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_589_, v_options_586_, v___x_591_);
if (v___x_592_ == 0)
{
uint8_t v_tag_593_; 
v_tag_593_ = 0;
struct lean_results_1 _res = {v_subgoals_572_, v_tag_593_};
return _res;
}
else
{
lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___y_602_; uint8_t v___y_603_; 
v___x_594_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__7, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__7_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__7);
v___x_595_ = lean_array_get_size(v_subgoals_572_);
v___x_596_ = l_Nat_reprFast(v___x_595_);
v___x_597_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_597_, 0, v___x_596_);
v___x_598_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_598_, 0, v___x_597_);
v___x_599_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_599_, 0, v___x_594_);
lean_ctor_set(v___x_599_, 1, v___x_598_);
v___x_600_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__9, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__9_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__9);
v___x_601_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_601_, 0, v___x_599_);
lean_ctor_set(v___x_601_, 1, v___x_600_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1(v___x_590_, v___x_601_, v___y_579_, v___y_580_, v___y_581_, v___y_582_);
v___y_602_ = _res.v0;
v___y_603_ = _res.v1;
}
if (v___y_603_ == 0)
{
uint8_t v_tag_604_; 
lean_dec(v___y_602_);
v_tag_604_ = 0;
struct lean_results_1 _res = {v_subgoals_572_, v_tag_604_};
return _res;
}
else
{
uint8_t v_tag_605_; 
lean_dec_ref(v_subgoals_572_);
v_tag_605_ = 1;
struct lean_results_1 _res = {v___y_602_, v_tag_605_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_606_; 
lean_dec_ref(v_subgoals_572_);
v_tag_606_ = 1;
struct lean_results_1 _res = {v___y_583_, v_tag_606_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___boxed(lean_object** _args){
lean_object* v_mvarId_845_ = _args[0];
lean_object* v_givenNames_846_ = _args[1];
lean_object* v_recursorInfo_847_ = _args[2];
lean_object* v_reverted_848_ = _args[3];
lean_object* v_major_849_ = _args[4];
lean_object* v_indices_850_ = _args[5];
lean_object* v_baseSubst_851_ = _args[6];
lean_object* v_initialArity_852_ = _args[7];
lean_object* v_numMinors_853_ = _args[8];
lean_object* v_pos_854_ = _args[9];
lean_object* v_minorIdx_855_ = _args[10];
lean_object* v_recursor_856_ = _args[11];
lean_object* v_recursorType_857_ = _args[12];
lean_object* v_consumedMajor_858_ = _args[13];
lean_object* v_subgoals_859_ = _args[14];
lean_object* v_a_860_ = _args[15];
lean_object* v_a_861_ = _args[16];
lean_object* v_a_862_ = _args[17];
lean_object* v_a_863_ = _args[18];
lean_object* v_a_864_ = _args[19];
_start:
{
uint8_t v_consumedMajor_boxed_865_; lean_object* v_res_866_; 
v_consumedMajor_boxed_865_ = lean_unbox(v_consumedMajor_858_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop(v_mvarId_845_, v_givenNames_846_, v_recursorInfo_847_, v_reverted_848_, v_major_849_, v_indices_850_, v_baseSubst_851_, v_initialArity_852_, v_numMinors_853_, v_pos_854_, v_minorIdx_855_, v_recursor_856_, v_recursorType_857_, v_consumedMajor_boxed_865_, v_subgoals_859_, v_a_860_, v_a_861_, v_a_862_, v_a_863_);
v_res_866_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_866_, 0, _res.v0);
}
lean_dec(v_a_863_);
lean_dec_ref(v_a_862_);
lean_dec(v_a_861_);
lean_dec_ref(v_a_860_);
lean_dec(v_numMinors_853_);
lean_dec(v_initialArity_852_);
lean_dec_ref(v_indices_850_);
lean_dec_ref(v_reverted_848_);
lean_dec_ref(v_recursorInfo_847_);
lean_dec_ref(v_givenNames_846_);
return v_res_866_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0(lean_object* v_mvarId_867_, lean_object* v_val_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_, lean_object* v___y_872_){
_start:
{
return l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0___redArg(v_mvarId_867_, v_val_868_, v___y_870_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0___boxed(lean_object* v_mvarId_876_, lean_object* v_val_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_, lean_object* v___y_882_){
_start:
{
lean_object* v_res_883_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0(v_mvarId_876_, v_val_877_, v___y_878_, v___y_879_, v___y_880_, v___y_881_);
v_res_883_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_883_, 0, _res.v0);
}
lean_dec(v___y_881_);
lean_dec_ref(v___y_880_);
lean_dec(v___y_879_);
lean_dec_ref(v___y_878_);
return v_res_883_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__2(lean_object* v___x_884_, lean_object* v_reverted_885_, lean_object* v_fst_886_, lean_object* v_n_887_, lean_object* v_j_888_, lean_object* v_a_889_, lean_object* v_a_890_){
_start:
{
lean_object* v___x_891_; 
v___x_891_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__2___redArg(v___x_884_, v_reverted_885_, v_fst_886_, v_n_887_, v_j_888_, v_a_890_);
return v___x_891_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__2___boxed(lean_object* v___x_892_, lean_object* v_reverted_893_, lean_object* v_fst_894_, lean_object* v_n_895_, lean_object* v_j_896_, lean_object* v_a_897_, lean_object* v_a_898_){
_start:
{
lean_object* v_res_899_; 
v_res_899_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__2(v___x_892_, v_reverted_893_, v_fst_894_, v_n_895_, v_j_896_, v_a_897_, v_a_898_);
lean_dec(v_n_895_);
lean_dec_ref(v_fst_894_);
lean_dec_ref(v_reverted_893_);
lean_dec(v___x_892_);
return v_res_899_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0(lean_object* v_00_u03b2_900_, lean_object* v_x_901_, lean_object* v_x_902_, lean_object* v_x_903_){
_start:
{
lean_object* v___x_904_; 
v___x_904_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0___redArg(v_x_901_, v_x_902_, v_x_903_);
return v___x_904_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_905_, lean_object* v_x_906_, size_t v_x_907_, size_t v_x_908_, lean_object* v_x_909_, lean_object* v_x_910_){
_start:
{
lean_object* v___x_911_; 
v___x_911_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg(v_x_906_, v_x_907_, v_x_908_, v_x_909_, v_x_910_);
return v___x_911_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_912_, lean_object* v_x_913_, lean_object* v_x_914_, lean_object* v_x_915_, lean_object* v_x_916_, lean_object* v_x_917_){
_start:
{
size_t v_x_8561__boxed_918_; size_t v_x_8562__boxed_919_; lean_object* v_res_920_; 
v_x_8561__boxed_918_ = lean_unbox_usize(v_x_914_);
lean_dec(v_x_914_);
v_x_8562__boxed_919_ = lean_unbox_usize(v_x_915_);
lean_dec(v_x_915_);
v_res_920_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2(v_00_u03b2_912_, v_x_913_, v_x_8561__boxed_918_, v_x_8562__boxed_919_, v_x_916_, v_x_917_);
return v_res_920_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__8(lean_object* v_00_u03b2_921_, lean_object* v_n_922_, lean_object* v_k_923_, lean_object* v_v_924_){
_start:
{
lean_object* v___x_925_; 
v___x_925_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__8___redArg(v_n_922_, v_k_923_, v_v_924_);
return v___x_925_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__9(lean_object* v_00_u03b2_926_, size_t v_depth_927_, lean_object* v_keys_928_, lean_object* v_vals_929_, lean_object* v_heq_930_, lean_object* v_i_931_, lean_object* v_entries_932_){
_start:
{
lean_object* v___x_933_; 
v___x_933_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__9___redArg(v_depth_927_, v_keys_928_, v_vals_929_, v_i_931_, v_entries_932_);
return v___x_933_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__9___boxed(lean_object* v_00_u03b2_934_, lean_object* v_depth_935_, lean_object* v_keys_936_, lean_object* v_vals_937_, lean_object* v_heq_938_, lean_object* v_i_939_, lean_object* v_entries_940_){
_start:
{
size_t v_depth_boxed_941_; lean_object* v_res_942_; 
v_depth_boxed_941_ = lean_unbox_usize(v_depth_935_);
lean_dec(v_depth_935_);
v_res_942_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__9(v_00_u03b2_934_, v_depth_boxed_941_, v_keys_936_, v_vals_937_, v_heq_938_, v_i_939_, v_entries_940_);
lean_dec_ref(v_vals_937_);
lean_dec_ref(v_keys_936_);
return v_res_942_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__8_spec__9(lean_object* v_00_u03b2_943_, lean_object* v_x_944_, lean_object* v_x_945_, lean_object* v_x_946_, lean_object* v_x_947_){
_start:
{
lean_object* v___x_948_; 
v___x_948_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__8_spec__9___redArg(v_x_944_, v_x_945_, v_x_946_, v_x_947_);
return v___x_948_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize(lean_object* v_mvarId_951_, lean_object* v_givenNames_952_, lean_object* v_recursorInfo_953_, lean_object* v_reverted_954_, lean_object* v_major_955_, lean_object* v_indices_956_, lean_object* v_baseSubst_957_, lean_object* v_recursor_958_, lean_object* v_a_959_, lean_object* v_a_960_, lean_object* v_a_961_, lean_object* v_a_962_){
_start:
{
lean_object* v___y_964_; uint8_t v___y_965_; 
lean_inc(v_mvarId_951_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_951_, v_a_959_, v_a_960_, v_a_961_, v_a_962_);
v___y_964_ = _res.v0;
v___y_965_ = _res.v1;
}
if (v___y_965_ == 0)
{
lean_object* v___x_966_; lean_object* v___x_967_; 
v___x_966_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTargetArity(v___y_964_);
lean_inc_ref(v_recursor_958_);
v___x_967_ = lean_infer_type(v_recursor_958_, v_a_959_, v_a_960_, v_a_961_, v_a_962_);
if (lean_ptr_tag(v___x_967_) == 0)
{
lean_object* v_a_968_; lean_object* v_paramsPos_969_; lean_object* v_produceMotive_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; uint8_t v___x_976_; lean_object* v___x_977_; lean_object* v___y_978_; uint8_t v___y_979_; 
v_a_968_ = lean_ctor_get(v___x_967_, 0);
lean_inc(v_a_968_);
lean_dec_ref_known(v___x_967_, 1);
v_paramsPos_969_ = lean_ctor_get(v_recursorInfo_953_, 5);
v_produceMotive_970_ = lean_ctor_get(v_recursorInfo_953_, 7);
v___x_971_ = l_List_lengthTR___redArg(v_produceMotive_970_);
v___x_972_ = l_List_lengthTR___redArg(v_paramsPos_969_);
v___x_973_ = lean_unsigned_to_nat(1u);
v___x_974_ = lean_nat_add(v___x_972_, v___x_973_);
lean_dec(v___x_972_);
v___x_975_ = lean_unsigned_to_nat(0u);
v___x_976_ = 0;
v___x_977_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop(v_mvarId_951_, v_givenNames_952_, v_recursorInfo_953_, v_reverted_954_, v_major_955_, v_indices_956_, v_baseSubst_957_, v___x_966_, v___x_971_, v___x_974_, v___x_975_, v_recursor_958_, v_a_968_, v___x_976_, v___x_977_, v_a_959_, v_a_960_, v_a_961_, v_a_962_);
v___y_978_ = _res.v0;
v___y_979_ = _res.v1;
}
lean_dec(v___x_971_);
lean_dec(v___x_966_);
struct lean_results_1 _res = {v___y_978_, v___y_979_};
return _res;
}
else
{
lean_object* v_a_980_; uint8_t v_tag_981_; 
lean_dec(v___x_966_);
lean_dec_ref(v_recursor_958_);
lean_dec(v_baseSubst_957_);
lean_dec_ref(v_major_955_);
lean_dec(v_mvarId_951_);
v_a_980_ = lean_ctor_get(v___x_967_, 0);
lean_inc(v_a_980_);
lean_dec_ref_known(v___x_967_, 1);
v_tag_981_ = 1;
struct lean_results_1 _res = {v_a_980_, v_tag_981_};
return _res;
}
}
else
{
uint8_t v_tag_982_; 
lean_dec_ref(v_recursor_958_);
lean_dec(v_baseSubst_957_);
lean_dec_ref(v_major_955_);
lean_dec(v_mvarId_951_);
v_tag_982_ = 1;
struct lean_results_1 _res = {v___y_964_, v_tag_982_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize___boxed(lean_object* v_mvarId_983_, lean_object* v_givenNames_984_, lean_object* v_recursorInfo_985_, lean_object* v_reverted_986_, lean_object* v_major_987_, lean_object* v_indices_988_, lean_object* v_baseSubst_989_, lean_object* v_recursor_990_, lean_object* v_a_991_, lean_object* v_a_992_, lean_object* v_a_993_, lean_object* v_a_994_, lean_object* v_a_995_){
_start:
{
lean_object* v_res_996_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize(v_mvarId_983_, v_givenNames_984_, v_recursorInfo_985_, v_reverted_986_, v_major_987_, v_indices_988_, v_baseSubst_989_, v_recursor_990_, v_a_991_, v_a_992_, v_a_993_, v_a_994_);
v_res_996_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_996_, 0, _res.v0);
}
lean_dec(v_a_994_);
lean_dec_ref(v_a_993_);
lean_dec(v_a_992_);
lean_dec_ref(v_a_991_);
lean_dec_ref(v_indices_988_);
lean_dec_ref(v_reverted_986_);
lean_dec_ref(v_recursorInfo_985_);
lean_dec_ref(v_givenNames_984_);
return v_res_996_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg___closed__1(void){
_start:
{
lean_object* v___x_998_; lean_object* v___x_999_; 
v___x_998_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg___closed__0));
v___x_999_ = l_Lean_stringToMessageData(v___x_998_);
return v___x_999_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg(lean_object* v_tacticName_1000_, lean_object* v_mvarId_1001_, lean_object* v_majorType_1002_, lean_object* v_a_1003_, lean_object* v_a_1004_, lean_object* v_a_1005_, lean_object* v_a_1006_){
_start:
{
lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___y_1013_; uint8_t v___y_1014_; 
v___x_1008_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1008_, 0, v_mvarId_1001_);
v___x_1009_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg___closed__1, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg___closed__1);
v___x_1010_ = l_Lean_indentExpr(v_majorType_1002_);
v___x_1011_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1011_, 0, v___x_1009_);
lean_ctor_set(v___x_1011_, 1, v___x_1010_);
v___x_1012_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1012_, 0, v___x_1011_);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v_tacticName_1000_, v___x_1008_, v___x_1012_, v_a_1003_, v_a_1004_, v_a_1005_, v_a_1006_);
v___y_1013_ = _res.v0;
v___y_1014_ = _res.v1;
}
lean_dec_ref_known(v___x_1012_, 1);
struct lean_results_1 _res = {v___y_1013_, v___y_1014_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg___boxed(lean_object* v_tacticName_1015_, lean_object* v_mvarId_1016_, lean_object* v_majorType_1017_, lean_object* v_a_1018_, lean_object* v_a_1019_, lean_object* v_a_1020_, lean_object* v_a_1021_, lean_object* v_a_1022_){
_start:
{
lean_object* v_res_1023_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg(v_tacticName_1015_, v_mvarId_1016_, v_majorType_1017_, v_a_1018_, v_a_1019_, v_a_1020_, v_a_1021_);
v_res_1023_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1023_, 0, _res.v0);
}
lean_dec(v_a_1021_);
lean_dec_ref(v_a_1020_);
lean_dec(v_a_1019_);
lean_dec_ref(v_a_1018_);
return v_res_1023_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType(lean_object* v_00_u03b1_1024_, lean_object* v_tacticName_1025_, lean_object* v_mvarId_1026_, lean_object* v_majorType_1027_, lean_object* v_a_1028_, lean_object* v_a_1029_, lean_object* v_a_1030_, lean_object* v_a_1031_){
_start:
{
return l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg(v_tacticName_1025_, v_mvarId_1026_, v_majorType_1027_, v_a_1028_, v_a_1029_, v_a_1030_, v_a_1031_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___boxed(lean_object* v_00_u03b1_1035_, lean_object* v_tacticName_1036_, lean_object* v_mvarId_1037_, lean_object* v_majorType_1038_, lean_object* v_a_1039_, lean_object* v_a_1040_, lean_object* v_a_1041_, lean_object* v_a_1042_, lean_object* v_a_1043_){
_start:
{
lean_object* v_res_1044_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType(v_00_u03b1_1035_, v_tacticName_1036_, v_mvarId_1037_, v_majorType_1038_, v_a_1039_, v_a_1040_, v_a_1041_, v_a_1042_);
v_res_1044_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1044_, 0, _res.v0);
}
lean_dec(v_a_1042_);
lean_dec_ref(v_a_1041_);
lean_dec(v_a_1040_);
lean_dec_ref(v_a_1039_);
return v_res_1044_;
}
}
LEAN_EXPORT uint8_t l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___lam__0(lean_object* v_fvarId_1045_, lean_object* v_x_1046_){
_start:
{
uint8_t v___x_1047_; 
v___x_1047_ = l_Lean_instBEqFVarId_beq(v_fvarId_1045_, v_x_1046_);
return v___x_1047_;
}
}
LEAN_EXPORT lean_object* l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___lam__0___boxed(lean_object* v_fvarId_1048_, lean_object* v_x_1049_){
_start:
{
uint8_t v_res_1050_; lean_object* v_r_1051_; 
v_res_1050_ = l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___lam__0(v_fvarId_1048_, v_x_1049_);
lean_dec(v_x_1049_);
lean_dec(v_fvarId_1048_);
v_r_1051_ = lean_box(v_res_1050_);
return v_r_1051_;
}
}
LEAN_EXPORT uint8_t l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___lam__1(lean_object* v_x_1052_){
_start:
{
uint8_t v___x_1053_; 
v___x_1053_ = 0;
return v___x_1053_;
}
}
LEAN_EXPORT lean_object* l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___lam__1___boxed(lean_object* v_x_1054_){
_start:
{
uint8_t v_res_1055_; lean_object* v_r_1056_; 
v_res_1055_ = l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___lam__1(v_x_1054_);
lean_dec(v_x_1054_);
v_r_1056_ = lean_box(v_res_1055_);
return v_r_1056_;
}
}
static lean_object* _init_l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; 
v___x_1058_ = lean_box(0);
v___x_1059_ = lean_unsigned_to_nat(16u);
v___x_1060_ = lean_mk_array(v___x_1059_, v___x_1058_);
return v___x_1060_;
}
}
static lean_object* _init_l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2(void){
_start:
{
lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; 
v___x_1061_ = lean_obj_once(&l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__1, &l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__1_once, _init_l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__1);
v___x_1062_ = lean_unsigned_to_nat(0u);
v___x_1063_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1063_, 0, v___x_1062_);
lean_ctor_set(v___x_1063_, 1, v___x_1061_);
return v___x_1063_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg(lean_object* v_localDecl_1064_, lean_object* v_fvarId_1065_, uint8_t v_generalizeNondepLet_1066_, lean_object* v___y_1067_){
_start:
{
uint8_t v_fst_1070_; lean_object* v_snd_1071_; lean_object* v___y_1090_; lean_object* v___f_1094_; lean_object* v___f_1095_; 
v___f_1094_ = lean_alloc_closure((void*)(l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1094_, 0, v_fvarId_1065_);
v___f_1095_ = ((lean_object*)(l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__0));
if (lean_ptr_tag(v_localDecl_1064_) == 0)
{
lean_object* v_type_1096_; lean_object* v___x_1097_; uint8_t v_fst_1099_; lean_object* v_mctx_1100_; lean_object* v___y_1118_; lean_object* v_mctx_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; uint8_t v___x_1126_; 
v_type_1096_ = lean_ctor_get(v_localDecl_1064_, 3);
lean_inc_ref(v_type_1096_);
lean_dec_ref_known(v_localDecl_1064_, 4);
v___x_1097_ = lean_st_ref_get(v___y_1067_);
v_mctx_1123_ = lean_ctor_get(v___x_1097_, 0);
lean_inc_ref_n(v_mctx_1123_, 2);
lean_dec(v___x_1097_);
v___x_1124_ = lean_obj_once(&l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2, &l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2_once, _init_l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2);
v___x_1125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1125_, 0, v___x_1124_);
lean_ctor_set(v___x_1125_, 1, v_mctx_1123_);
v___x_1126_ = l_Lean_Expr_hasFVar(v_type_1096_);
if (v___x_1126_ == 0)
{
uint8_t v___x_1127_; 
v___x_1127_ = l_Lean_Expr_hasMVar(v_type_1096_);
if (v___x_1127_ == 0)
{
lean_dec_ref_known(v___x_1125_, 2);
lean_dec_ref(v_type_1096_);
lean_dec_ref(v___f_1094_);
v_fst_1099_ = v___x_1127_;
v_mctx_1100_ = v_mctx_1123_;
goto v___jp_1098_;
}
else
{
lean_object* v___x_1128_; 
lean_dec_ref(v_mctx_1123_);
v___x_1128_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1094_, v___f_1095_, v_type_1096_, v___x_1125_);
v___y_1118_ = v___x_1128_;
goto v___jp_1117_;
}
}
else
{
lean_object* v___x_1129_; 
lean_dec_ref(v_mctx_1123_);
v___x_1129_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1094_, v___f_1095_, v_type_1096_, v___x_1125_);
v___y_1118_ = v___x_1129_;
goto v___jp_1117_;
}
v___jp_1098_:
{
lean_object* v___x_1101_; lean_object* v_cache_1102_; lean_object* v_zetaDeltaFVarIds_1103_; lean_object* v_postponed_1104_; lean_object* v_diag_1105_; lean_object* v___x_1107_; uint8_t v_isShared_1108_; uint8_t v_isSharedCheck_1115_; 
v___x_1101_ = lean_st_ref_take(v___y_1067_);
v_cache_1102_ = lean_ctor_get(v___x_1101_, 1);
v_zetaDeltaFVarIds_1103_ = lean_ctor_get(v___x_1101_, 2);
v_postponed_1104_ = lean_ctor_get(v___x_1101_, 3);
v_diag_1105_ = lean_ctor_get(v___x_1101_, 4);
v_isSharedCheck_1115_ = !lean_is_exclusive(v___x_1101_);
if (v_isSharedCheck_1115_ == 0)
{
lean_object* v_unused_1116_; 
v_unused_1116_ = lean_ctor_get(v___x_1101_, 0);
lean_dec(v_unused_1116_);
v___x_1107_ = v___x_1101_;
v_isShared_1108_ = v_isSharedCheck_1115_;
goto v_resetjp_1106_;
}
else
{
lean_inc(v_diag_1105_);
lean_inc(v_postponed_1104_);
lean_inc(v_zetaDeltaFVarIds_1103_);
lean_inc(v_cache_1102_);
lean_dec(v___x_1101_);
v___x_1107_ = lean_box(0);
v_isShared_1108_ = v_isSharedCheck_1115_;
goto v_resetjp_1106_;
}
v_resetjp_1106_:
{
lean_object* v___x_1110_; 
if (v_isShared_1108_ == 0)
{
lean_ctor_set(v___x_1107_, 0, v_mctx_1100_);
v___x_1110_ = v___x_1107_;
goto v_reusejp_1109_;
}
else
{
lean_object* v_reuseFailAlloc_1114_; 
v_reuseFailAlloc_1114_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1114_, 0, v_mctx_1100_);
lean_ctor_set(v_reuseFailAlloc_1114_, 1, v_cache_1102_);
lean_ctor_set(v_reuseFailAlloc_1114_, 2, v_zetaDeltaFVarIds_1103_);
lean_ctor_set(v_reuseFailAlloc_1114_, 3, v_postponed_1104_);
lean_ctor_set(v_reuseFailAlloc_1114_, 4, v_diag_1105_);
v___x_1110_ = v_reuseFailAlloc_1114_;
goto v_reusejp_1109_;
}
v_reusejp_1109_:
{
lean_object* v___x_1111_; uint8_t v_tag_1112_; lean_object* v___x_1113_; 
v___x_1111_ = lean_st_ref_put(v___y_1067_, v___x_1110_);
v_tag_1112_ = 0;
v___x_1113_ = lean_box(v_fst_1099_);
struct lean_results_1 _res = {v___x_1113_, v_tag_1112_};
return _res;
}
}
}
v___jp_1117_:
{
lean_object* v_snd_1119_; lean_object* v_fst_1120_; lean_object* v_mctx_1121_; uint8_t v___x_1122_; 
v_snd_1119_ = lean_ctor_get(v___y_1118_, 1);
lean_inc(v_snd_1119_);
v_fst_1120_ = lean_ctor_get(v___y_1118_, 0);
lean_inc(v_fst_1120_);
lean_dec_ref(v___y_1118_);
v_mctx_1121_ = lean_ctor_get(v_snd_1119_, 1);
lean_inc_ref(v_mctx_1121_);
lean_dec(v_snd_1119_);
v___x_1122_ = lean_unbox(v_fst_1120_);
lean_dec(v_fst_1120_);
v_fst_1099_ = v___x_1122_;
v_mctx_1100_ = v_mctx_1121_;
goto v___jp_1098_;
}
}
else
{
lean_object* v_type_1130_; lean_object* v_value_1131_; uint8_t v_nondep_1132_; lean_object* v_snd_1134_; lean_object* v___y_1140_; 
v_type_1130_ = lean_ctor_get(v_localDecl_1064_, 3);
lean_inc_ref(v_type_1130_);
v_value_1131_ = lean_ctor_get(v_localDecl_1064_, 4);
lean_inc_ref(v_value_1131_);
v_nondep_1132_ = lean_ctor_get_uint8(v_localDecl_1064_, sizeof(void*)*5);
lean_dec_ref_known(v_localDecl_1064_, 5);
if (v_generalizeNondepLet_1066_ == 0)
{
goto v___jp_1146_;
}
else
{
if (v_nondep_1132_ == 0)
{
goto v___jp_1146_;
}
else
{
lean_object* v___x_1155_; uint8_t v_fst_1157_; lean_object* v_mctx_1158_; lean_object* v___y_1176_; lean_object* v_mctx_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; uint8_t v___x_1184_; 
lean_dec_ref(v_value_1131_);
v___x_1155_ = lean_st_ref_get(v___y_1067_);
v_mctx_1181_ = lean_ctor_get(v___x_1155_, 0);
lean_inc_ref_n(v_mctx_1181_, 2);
lean_dec(v___x_1155_);
v___x_1182_ = lean_obj_once(&l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2, &l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2_once, _init_l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2);
v___x_1183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1183_, 0, v___x_1182_);
lean_ctor_set(v___x_1183_, 1, v_mctx_1181_);
v___x_1184_ = l_Lean_Expr_hasFVar(v_type_1130_);
if (v___x_1184_ == 0)
{
uint8_t v___x_1185_; 
v___x_1185_ = l_Lean_Expr_hasMVar(v_type_1130_);
if (v___x_1185_ == 0)
{
lean_dec_ref_known(v___x_1183_, 2);
lean_dec_ref(v_type_1130_);
lean_dec_ref(v___f_1094_);
v_fst_1157_ = v___x_1185_;
v_mctx_1158_ = v_mctx_1181_;
goto v___jp_1156_;
}
else
{
lean_object* v___x_1186_; 
lean_dec_ref(v_mctx_1181_);
v___x_1186_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1094_, v___f_1095_, v_type_1130_, v___x_1183_);
v___y_1176_ = v___x_1186_;
goto v___jp_1175_;
}
}
else
{
lean_object* v___x_1187_; 
lean_dec_ref(v_mctx_1181_);
v___x_1187_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1094_, v___f_1095_, v_type_1130_, v___x_1183_);
v___y_1176_ = v___x_1187_;
goto v___jp_1175_;
}
v___jp_1156_:
{
lean_object* v___x_1159_; lean_object* v_cache_1160_; lean_object* v_zetaDeltaFVarIds_1161_; lean_object* v_postponed_1162_; lean_object* v_diag_1163_; lean_object* v___x_1165_; uint8_t v_isShared_1166_; uint8_t v_isSharedCheck_1173_; 
v___x_1159_ = lean_st_ref_take(v___y_1067_);
v_cache_1160_ = lean_ctor_get(v___x_1159_, 1);
v_zetaDeltaFVarIds_1161_ = lean_ctor_get(v___x_1159_, 2);
v_postponed_1162_ = lean_ctor_get(v___x_1159_, 3);
v_diag_1163_ = lean_ctor_get(v___x_1159_, 4);
v_isSharedCheck_1173_ = !lean_is_exclusive(v___x_1159_);
if (v_isSharedCheck_1173_ == 0)
{
lean_object* v_unused_1174_; 
v_unused_1174_ = lean_ctor_get(v___x_1159_, 0);
lean_dec(v_unused_1174_);
v___x_1165_ = v___x_1159_;
v_isShared_1166_ = v_isSharedCheck_1173_;
goto v_resetjp_1164_;
}
else
{
lean_inc(v_diag_1163_);
lean_inc(v_postponed_1162_);
lean_inc(v_zetaDeltaFVarIds_1161_);
lean_inc(v_cache_1160_);
lean_dec(v___x_1159_);
v___x_1165_ = lean_box(0);
v_isShared_1166_ = v_isSharedCheck_1173_;
goto v_resetjp_1164_;
}
v_resetjp_1164_:
{
lean_object* v___x_1168_; 
if (v_isShared_1166_ == 0)
{
lean_ctor_set(v___x_1165_, 0, v_mctx_1158_);
v___x_1168_ = v___x_1165_;
goto v_reusejp_1167_;
}
else
{
lean_object* v_reuseFailAlloc_1172_; 
v_reuseFailAlloc_1172_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1172_, 0, v_mctx_1158_);
lean_ctor_set(v_reuseFailAlloc_1172_, 1, v_cache_1160_);
lean_ctor_set(v_reuseFailAlloc_1172_, 2, v_zetaDeltaFVarIds_1161_);
lean_ctor_set(v_reuseFailAlloc_1172_, 3, v_postponed_1162_);
lean_ctor_set(v_reuseFailAlloc_1172_, 4, v_diag_1163_);
v___x_1168_ = v_reuseFailAlloc_1172_;
goto v_reusejp_1167_;
}
v_reusejp_1167_:
{
lean_object* v___x_1169_; uint8_t v_tag_1170_; lean_object* v___x_1171_; 
v___x_1169_ = lean_st_ref_put(v___y_1067_, v___x_1168_);
v_tag_1170_ = 0;
v___x_1171_ = lean_box(v_fst_1157_);
struct lean_results_1 _res = {v___x_1171_, v_tag_1170_};
return _res;
}
}
}
v___jp_1175_:
{
lean_object* v_snd_1177_; lean_object* v_fst_1178_; lean_object* v_mctx_1179_; uint8_t v___x_1180_; 
v_snd_1177_ = lean_ctor_get(v___y_1176_, 1);
lean_inc(v_snd_1177_);
v_fst_1178_ = lean_ctor_get(v___y_1176_, 0);
lean_inc(v_fst_1178_);
lean_dec_ref(v___y_1176_);
v_mctx_1179_ = lean_ctor_get(v_snd_1177_, 1);
lean_inc_ref(v_mctx_1179_);
lean_dec(v_snd_1177_);
v___x_1180_ = lean_unbox(v_fst_1178_);
lean_dec(v_fst_1178_);
v_fst_1157_ = v___x_1180_;
v_mctx_1158_ = v_mctx_1179_;
goto v___jp_1156_;
}
}
}
v___jp_1133_:
{
uint8_t v___x_1135_; 
v___x_1135_ = l_Lean_Expr_hasFVar(v_value_1131_);
if (v___x_1135_ == 0)
{
uint8_t v___x_1136_; 
v___x_1136_ = l_Lean_Expr_hasMVar(v_value_1131_);
if (v___x_1136_ == 0)
{
lean_dec_ref(v_value_1131_);
lean_dec_ref(v___f_1094_);
v_fst_1070_ = v___x_1136_;
v_snd_1071_ = v_snd_1134_;
goto v___jp_1069_;
}
else
{
lean_object* v___x_1137_; 
v___x_1137_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1094_, v___f_1095_, v_value_1131_, v_snd_1134_);
v___y_1090_ = v___x_1137_;
goto v___jp_1089_;
}
}
else
{
lean_object* v___x_1138_; 
v___x_1138_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1094_, v___f_1095_, v_value_1131_, v_snd_1134_);
v___y_1090_ = v___x_1138_;
goto v___jp_1089_;
}
}
v___jp_1139_:
{
lean_object* v_fst_1141_; uint8_t v___x_1142_; 
v_fst_1141_ = lean_ctor_get(v___y_1140_, 0);
v___x_1142_ = lean_unbox(v_fst_1141_);
if (v___x_1142_ == 0)
{
lean_object* v_snd_1143_; 
v_snd_1143_ = lean_ctor_get(v___y_1140_, 1);
lean_inc(v_snd_1143_);
lean_dec_ref(v___y_1140_);
v_snd_1134_ = v_snd_1143_;
goto v___jp_1133_;
}
else
{
lean_object* v_snd_1144_; uint8_t v___x_1145_; 
lean_inc(v_fst_1141_);
lean_dec_ref(v_value_1131_);
lean_dec_ref(v___f_1094_);
v_snd_1144_ = lean_ctor_get(v___y_1140_, 1);
lean_inc(v_snd_1144_);
lean_dec_ref(v___y_1140_);
v___x_1145_ = lean_unbox(v_fst_1141_);
lean_dec(v_fst_1141_);
v_fst_1070_ = v___x_1145_;
v_snd_1071_ = v_snd_1144_;
goto v___jp_1069_;
}
}
v___jp_1146_:
{
lean_object* v___x_1147_; lean_object* v_mctx_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; uint8_t v___x_1151_; 
v___x_1147_ = lean_st_ref_get(v___y_1067_);
v_mctx_1148_ = lean_ctor_get(v___x_1147_, 0);
lean_inc_ref(v_mctx_1148_);
lean_dec(v___x_1147_);
v___x_1149_ = lean_obj_once(&l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2, &l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2_once, _init_l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2);
v___x_1150_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1150_, 0, v___x_1149_);
lean_ctor_set(v___x_1150_, 1, v_mctx_1148_);
v___x_1151_ = l_Lean_Expr_hasFVar(v_type_1130_);
if (v___x_1151_ == 0)
{
uint8_t v___x_1152_; 
v___x_1152_ = l_Lean_Expr_hasMVar(v_type_1130_);
if (v___x_1152_ == 0)
{
lean_dec_ref(v_type_1130_);
v_snd_1134_ = v___x_1150_;
goto v___jp_1133_;
}
else
{
lean_object* v___x_1153_; 
lean_inc_ref(v___f_1094_);
v___x_1153_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1094_, v___f_1095_, v_type_1130_, v___x_1150_);
v___y_1140_ = v___x_1153_;
goto v___jp_1139_;
}
}
else
{
lean_object* v___x_1154_; 
lean_inc_ref(v___f_1094_);
v___x_1154_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1094_, v___f_1095_, v_type_1130_, v___x_1150_);
v___y_1140_ = v___x_1154_;
goto v___jp_1139_;
}
}
}
v___jp_1069_:
{
lean_object* v_mctx_1072_; lean_object* v___x_1073_; lean_object* v_cache_1074_; lean_object* v_zetaDeltaFVarIds_1075_; lean_object* v_postponed_1076_; lean_object* v_diag_1077_; lean_object* v___x_1079_; uint8_t v_isShared_1080_; uint8_t v_isSharedCheck_1087_; 
v_mctx_1072_ = lean_ctor_get(v_snd_1071_, 1);
lean_inc_ref(v_mctx_1072_);
lean_dec_ref(v_snd_1071_);
v___x_1073_ = lean_st_ref_take(v___y_1067_);
v_cache_1074_ = lean_ctor_get(v___x_1073_, 1);
v_zetaDeltaFVarIds_1075_ = lean_ctor_get(v___x_1073_, 2);
v_postponed_1076_ = lean_ctor_get(v___x_1073_, 3);
v_diag_1077_ = lean_ctor_get(v___x_1073_, 4);
v_isSharedCheck_1087_ = !lean_is_exclusive(v___x_1073_);
if (v_isSharedCheck_1087_ == 0)
{
lean_object* v_unused_1088_; 
v_unused_1088_ = lean_ctor_get(v___x_1073_, 0);
lean_dec(v_unused_1088_);
v___x_1079_ = v___x_1073_;
v_isShared_1080_ = v_isSharedCheck_1087_;
goto v_resetjp_1078_;
}
else
{
lean_inc(v_diag_1077_);
lean_inc(v_postponed_1076_);
lean_inc(v_zetaDeltaFVarIds_1075_);
lean_inc(v_cache_1074_);
lean_dec(v___x_1073_);
v___x_1079_ = lean_box(0);
v_isShared_1080_ = v_isSharedCheck_1087_;
goto v_resetjp_1078_;
}
v_resetjp_1078_:
{
lean_object* v___x_1082_; 
if (v_isShared_1080_ == 0)
{
lean_ctor_set(v___x_1079_, 0, v_mctx_1072_);
v___x_1082_ = v___x_1079_;
goto v_reusejp_1081_;
}
else
{
lean_object* v_reuseFailAlloc_1086_; 
v_reuseFailAlloc_1086_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1086_, 0, v_mctx_1072_);
lean_ctor_set(v_reuseFailAlloc_1086_, 1, v_cache_1074_);
lean_ctor_set(v_reuseFailAlloc_1086_, 2, v_zetaDeltaFVarIds_1075_);
lean_ctor_set(v_reuseFailAlloc_1086_, 3, v_postponed_1076_);
lean_ctor_set(v_reuseFailAlloc_1086_, 4, v_diag_1077_);
v___x_1082_ = v_reuseFailAlloc_1086_;
goto v_reusejp_1081_;
}
v_reusejp_1081_:
{
lean_object* v___x_1083_; uint8_t v_tag_1084_; lean_object* v___x_1085_; 
v___x_1083_ = lean_st_ref_put(v___y_1067_, v___x_1082_);
v_tag_1084_ = 0;
v___x_1085_ = lean_box(v_fst_1070_);
struct lean_results_1 _res = {v___x_1085_, v_tag_1084_};
return _res;
}
}
}
v___jp_1089_:
{
lean_object* v_fst_1091_; lean_object* v_snd_1092_; uint8_t v___x_1093_; 
v_fst_1091_ = lean_ctor_get(v___y_1090_, 0);
lean_inc(v_fst_1091_);
v_snd_1092_ = lean_ctor_get(v___y_1090_, 1);
lean_inc(v_snd_1092_);
lean_dec_ref(v___y_1090_);
v___x_1093_ = lean_unbox(v_fst_1091_);
lean_dec(v_fst_1091_);
v_fst_1070_ = v___x_1093_;
v_snd_1071_ = v_snd_1092_;
goto v___jp_1069_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___boxed(lean_object* v_localDecl_1188_, lean_object* v_fvarId_1189_, lean_object* v_generalizeNondepLet_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_){
_start:
{
uint8_t v_generalizeNondepLet_boxed_1193_; lean_object* v_res_1194_; 
v_generalizeNondepLet_boxed_1193_ = lean_unbox(v_generalizeNondepLet_1190_);
{
struct lean_results_1 _res = l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg(v_localDecl_1188_, v_fvarId_1189_, v_generalizeNondepLet_boxed_1193_, v___y_1191_);
v_res_1194_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1194_, 0, _res.v0);
}
lean_dec(v___y_1191_);
return v_res_1194_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1(lean_object* v_localDecl_1195_, lean_object* v_fvarId_1196_, uint8_t v_generalizeNondepLet_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_){
_start:
{
return l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg(v_localDecl_1195_, v_fvarId_1196_, v_generalizeNondepLet_1197_, v___y_1199_);
}
}
LEAN_EXPORT lean_object* l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___boxed(lean_object* v_localDecl_1205_, lean_object* v_fvarId_1206_, lean_object* v_generalizeNondepLet_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_){
_start:
{
uint8_t v_generalizeNondepLet_boxed_1213_; lean_object* v_res_1214_; 
v_generalizeNondepLet_boxed_1213_ = lean_unbox(v_generalizeNondepLet_1207_);
{
struct lean_results_1 _res = l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1(v_localDecl_1205_, v_fvarId_1206_, v_generalizeNondepLet_boxed_1213_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_);
v_res_1214_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1214_, 0, _res.v0);
}
lean_dec(v___y_1211_);
lean_dec_ref(v___y_1210_);
lean_dec(v___y_1209_);
lean_dec_ref(v___y_1208_);
return v_res_1214_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2___redArg(lean_object* v_e_1215_, lean_object* v_fvarId_1216_, lean_object* v___y_1217_){
_start:
{
lean_object* v___f_1219_; lean_object* v___f_1220_; lean_object* v___x_1221_; uint8_t v_fst_1223_; lean_object* v_mctx_1224_; lean_object* v___y_1242_; lean_object* v_mctx_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; uint8_t v___x_1250_; 
v___f_1219_ = ((lean_object*)(l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__0));
v___f_1220_ = lean_alloc_closure((void*)(l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1220_, 0, v_fvarId_1216_);
v___x_1221_ = lean_st_ref_get(v___y_1217_);
v_mctx_1247_ = lean_ctor_get(v___x_1221_, 0);
lean_inc_ref_n(v_mctx_1247_, 2);
lean_dec(v___x_1221_);
v___x_1248_ = lean_obj_once(&l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2, &l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2_once, _init_l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2);
v___x_1249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1249_, 0, v___x_1248_);
lean_ctor_set(v___x_1249_, 1, v_mctx_1247_);
v___x_1250_ = l_Lean_Expr_hasFVar(v_e_1215_);
if (v___x_1250_ == 0)
{
uint8_t v___x_1251_; 
v___x_1251_ = l_Lean_Expr_hasMVar(v_e_1215_);
if (v___x_1251_ == 0)
{
lean_dec_ref_known(v___x_1249_, 2);
lean_dec_ref(v___f_1220_);
lean_dec_ref(v_e_1215_);
v_fst_1223_ = v___x_1251_;
v_mctx_1224_ = v_mctx_1247_;
goto v___jp_1222_;
}
else
{
lean_object* v___x_1252_; 
lean_dec_ref(v_mctx_1247_);
v___x_1252_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1220_, v___f_1219_, v_e_1215_, v___x_1249_);
v___y_1242_ = v___x_1252_;
goto v___jp_1241_;
}
}
else
{
lean_object* v___x_1253_; 
lean_dec_ref(v_mctx_1247_);
v___x_1253_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1220_, v___f_1219_, v_e_1215_, v___x_1249_);
v___y_1242_ = v___x_1253_;
goto v___jp_1241_;
}
v___jp_1222_:
{
lean_object* v___x_1225_; lean_object* v_cache_1226_; lean_object* v_zetaDeltaFVarIds_1227_; lean_object* v_postponed_1228_; lean_object* v_diag_1229_; lean_object* v___x_1231_; uint8_t v_isShared_1232_; uint8_t v_isSharedCheck_1239_; 
v___x_1225_ = lean_st_ref_take(v___y_1217_);
v_cache_1226_ = lean_ctor_get(v___x_1225_, 1);
v_zetaDeltaFVarIds_1227_ = lean_ctor_get(v___x_1225_, 2);
v_postponed_1228_ = lean_ctor_get(v___x_1225_, 3);
v_diag_1229_ = lean_ctor_get(v___x_1225_, 4);
v_isSharedCheck_1239_ = !lean_is_exclusive(v___x_1225_);
if (v_isSharedCheck_1239_ == 0)
{
lean_object* v_unused_1240_; 
v_unused_1240_ = lean_ctor_get(v___x_1225_, 0);
lean_dec(v_unused_1240_);
v___x_1231_ = v___x_1225_;
v_isShared_1232_ = v_isSharedCheck_1239_;
goto v_resetjp_1230_;
}
else
{
lean_inc(v_diag_1229_);
lean_inc(v_postponed_1228_);
lean_inc(v_zetaDeltaFVarIds_1227_);
lean_inc(v_cache_1226_);
lean_dec(v___x_1225_);
v___x_1231_ = lean_box(0);
v_isShared_1232_ = v_isSharedCheck_1239_;
goto v_resetjp_1230_;
}
v_resetjp_1230_:
{
lean_object* v___x_1234_; 
if (v_isShared_1232_ == 0)
{
lean_ctor_set(v___x_1231_, 0, v_mctx_1224_);
v___x_1234_ = v___x_1231_;
goto v_reusejp_1233_;
}
else
{
lean_object* v_reuseFailAlloc_1238_; 
v_reuseFailAlloc_1238_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1238_, 0, v_mctx_1224_);
lean_ctor_set(v_reuseFailAlloc_1238_, 1, v_cache_1226_);
lean_ctor_set(v_reuseFailAlloc_1238_, 2, v_zetaDeltaFVarIds_1227_);
lean_ctor_set(v_reuseFailAlloc_1238_, 3, v_postponed_1228_);
lean_ctor_set(v_reuseFailAlloc_1238_, 4, v_diag_1229_);
v___x_1234_ = v_reuseFailAlloc_1238_;
goto v_reusejp_1233_;
}
v_reusejp_1233_:
{
lean_object* v___x_1235_; uint8_t v_tag_1236_; lean_object* v___x_1237_; 
v___x_1235_ = lean_st_ref_put(v___y_1217_, v___x_1234_);
v_tag_1236_ = 0;
v___x_1237_ = lean_box(v_fst_1223_);
struct lean_results_1 _res = {v___x_1237_, v_tag_1236_};
return _res;
}
}
}
v___jp_1241_:
{
lean_object* v_snd_1243_; lean_object* v_fst_1244_; lean_object* v_mctx_1245_; uint8_t v___x_1246_; 
v_snd_1243_ = lean_ctor_get(v___y_1242_, 1);
lean_inc(v_snd_1243_);
v_fst_1244_ = lean_ctor_get(v___y_1242_, 0);
lean_inc(v_fst_1244_);
lean_dec_ref(v___y_1242_);
v_mctx_1245_ = lean_ctor_get(v_snd_1243_, 1);
lean_inc_ref(v_mctx_1245_);
lean_dec(v_snd_1243_);
v___x_1246_ = lean_unbox(v_fst_1244_);
lean_dec(v_fst_1244_);
v_fst_1223_ = v___x_1246_;
v_mctx_1224_ = v_mctx_1245_;
goto v___jp_1222_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2___redArg___boxed(lean_object* v_e_1254_, lean_object* v_fvarId_1255_, lean_object* v___y_1256_, lean_object* v___y_1257_){
_start:
{
lean_object* v_res_1258_; 
{
struct lean_results_1 _res = l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2___redArg(v_e_1254_, v_fvarId_1255_, v___y_1256_);
v_res_1258_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1258_, 0, _res.v0);
}
lean_dec(v___y_1256_);
return v_res_1258_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2(lean_object* v_e_1259_, lean_object* v_fvarId_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_){
_start:
{
return l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2___redArg(v_e_1259_, v_fvarId_1260_, v___y_1262_);
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2___boxed(lean_object* v_e_1268_, lean_object* v_fvarId_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_){
_start:
{
lean_object* v_res_1275_; 
{
struct lean_results_1 _res = l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2(v_e_1268_, v_fvarId_1269_, v___y_1270_, v___y_1271_, v___y_1272_, v___y_1273_);
v_res_1275_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1275_, 0, _res.v0);
}
lean_dec(v___y_1273_);
lean_dec_ref(v___y_1272_);
lean_dec(v___y_1271_);
lean_dec_ref(v___y_1270_);
return v_res_1275_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Meta_getMajorTypeIndices_spec__0(lean_object* v_a_1276_, lean_object* v_x_1277_){
_start:
{
if (!lean_is_scalar(v_x_1277_))
{
lean_object* v_head_1279_; lean_object* v_tail_1280_; uint8_t v___x_1281_; 
v_head_1279_ = lean_ctor_get(v_x_1277_, 0);
v_tail_1280_ = lean_ctor_get(v_x_1277_, 1);
v___x_1281_ = lean_nat_dec_eq(v_a_1276_, v_head_1279_);
if (v___x_1281_ == 0)
{
v_x_1277_ = v_tail_1280_;
goto _start;
}
else
{
return v___x_1281_;
}
}
else
{
uint8_t v___x_1278_; 
v___x_1278_ = 0;
return v___x_1278_;
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Meta_getMajorTypeIndices_spec__0___boxed(lean_object* v_a_1283_, lean_object* v_x_1284_){
_start:
{
uint8_t v_res_1285_; lean_object* v_r_1286_; 
v_res_1285_ = l_List_elem___at___00Lean_Meta_getMajorTypeIndices_spec__0(v_a_1283_, v_x_1284_);
lean_dec(v_x_1284_);
lean_dec(v_a_1283_);
v_r_1286_ = lean_box(v_res_1285_);
return v_r_1286_;
}
}
static lean_object* _init_l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_1288_; lean_object* v___x_1289_; 
v___x_1288_ = ((lean_object*)(l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__0));
v___x_1289_ = l_Lean_stringToMessageData(v___x_1288_);
return v___x_1289_;
}
}
static lean_object* _init_l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__3(void){
_start:
{
lean_object* v___x_1291_; lean_object* v___x_1292_; 
v___x_1291_ = ((lean_object*)(l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__2));
v___x_1292_ = l_Lean_stringToMessageData(v___x_1291_);
return v___x_1292_;
}
}
static lean_object* _init_l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__5(void){
_start:
{
lean_object* v___x_1294_; lean_object* v___x_1295_; 
v___x_1294_ = ((lean_object*)(l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__4));
v___x_1295_ = l_Lean_stringToMessageData(v___x_1294_);
return v___x_1295_;
}
}
static lean_object* _init_l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__7(void){
_start:
{
lean_object* v___x_1297_; lean_object* v___x_1298_; 
v___x_1297_ = ((lean_object*)(l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__6));
v___x_1298_ = l_Lean_stringToMessageData(v___x_1297_);
return v___x_1298_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg(lean_object* v___y_1299_, lean_object* v_idxPos_1300_, lean_object* v_recursorInfo_1301_, lean_object* v_idx_1302_, lean_object* v_mvarId_1303_, lean_object* v_tacticName_1304_, lean_object* v_majorType_1305_, lean_object* v_n_1306_, lean_object* v_i_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_){
_start:
{
lean_object* v_zero_1313_; uint8_t v_isZero_1314_; 
v_zero_1313_ = lean_unsigned_to_nat(0u);
v_isZero_1314_ = lean_nat_dec_eq(v_i_1307_, v_zero_1313_);
if (v_isZero_1314_ == 1)
{
lean_object* v___x_1315_; uint8_t v_tag_1316_; 
lean_dec(v_i_1307_);
lean_dec_ref(v_majorType_1305_);
lean_dec(v_tacticName_1304_);
lean_dec(v_mvarId_1303_);
lean_dec_ref(v_idx_1302_);
v___x_1315_ = lean_box(0);
v_tag_1316_ = 0;
struct lean_results_1 _res = {v___x_1315_, v_tag_1316_};
return _res;
}
else
{
lean_object* v_one_1317_; lean_object* v_n_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v_arg_1321_; lean_object* v___y_1323_; lean_object* v___y_1324_; lean_object* v___y_1325_; lean_object* v___y_1326_; lean_object* v___y_1364_; lean_object* v___y_1365_; lean_object* v___y_1366_; lean_object* v___y_1367_; uint8_t v___x_1384_; 
v_one_1317_ = lean_unsigned_to_nat(1u);
v_n_1318_ = lean_nat_sub(v_i_1307_, v_one_1317_);
lean_dec(v_i_1307_);
v___x_1319_ = lean_nat_sub(v_n_1306_, v_n_1318_);
v___x_1320_ = lean_nat_sub(v___x_1319_, v_one_1317_);
lean_dec(v___x_1319_);
v_arg_1321_ = lean_array_fget_borrowed(v___y_1299_, v___x_1320_);
v___x_1384_ = lean_nat_dec_eq(v___x_1320_, v_idxPos_1300_);
if (v___x_1384_ == 0)
{
uint8_t v___x_1385_; 
v___x_1385_ = lean_expr_eqv(v_arg_1321_, v_idx_1302_);
if (v___x_1385_ == 0)
{
v___y_1364_ = v___y_1308_;
v___y_1365_ = v___y_1309_;
v___y_1366_ = v___y_1310_;
v___y_1367_ = v___y_1311_;
goto v___jp_1363_;
}
else
{
lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___y_1395_; uint8_t v___y_1396_; 
lean_inc(v_mvarId_1303_);
v___x_1386_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1386_, 0, v_mvarId_1303_);
v___x_1387_ = lean_obj_once(&l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1, &l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1_once, _init_l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1);
lean_inc_ref(v_idx_1302_);
v___x_1388_ = l_Lean_MessageData_ofExpr(v_idx_1302_);
v___x_1389_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1389_, 0, v___x_1387_);
lean_ctor_set(v___x_1389_, 1, v___x_1388_);
v___x_1390_ = lean_obj_once(&l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__7, &l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__7_once, _init_l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__7);
v___x_1391_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1391_, 0, v___x_1389_);
lean_ctor_set(v___x_1391_, 1, v___x_1390_);
lean_inc_ref(v_majorType_1305_);
v___x_1392_ = l_Lean_indentExpr(v_majorType_1305_);
v___x_1393_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1393_, 0, v___x_1391_);
lean_ctor_set(v___x_1393_, 1, v___x_1392_);
v___x_1394_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1394_, 0, v___x_1393_);
lean_inc(v_tacticName_1304_);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v_tacticName_1304_, v___x_1386_, v___x_1394_, v___y_1308_, v___y_1309_, v___y_1310_, v___y_1311_);
v___y_1395_ = _res.v0;
v___y_1396_ = _res.v1;
}
lean_dec_ref_known(v___x_1394_, 1);
if (v___y_1396_ == 0)
{
lean_dec(v___y_1395_);
v___y_1364_ = v___y_1308_;
v___y_1365_ = v___y_1309_;
v___y_1366_ = v___y_1310_;
v___y_1367_ = v___y_1311_;
goto v___jp_1363_;
}
else
{
lean_dec(v___x_1320_);
lean_dec(v_n_1318_);
lean_dec_ref(v_majorType_1305_);
lean_dec(v_tacticName_1304_);
lean_dec(v_mvarId_1303_);
lean_dec_ref(v_idx_1302_);
struct lean_results_1 _res = {v___y_1395_, v___y_1396_};
return _res;
}
}
}
else
{
v___y_1364_ = v___y_1308_;
v___y_1365_ = v___y_1309_;
v___y_1366_ = v___y_1310_;
v___y_1367_ = v___y_1311_;
goto v___jp_1363_;
}
v___jp_1322_:
{
uint8_t v___x_1327_; 
v___x_1327_ = lean_nat_dec_lt(v_idxPos_1300_, v___x_1320_);
if (v___x_1327_ == 0)
{
lean_dec(v___x_1320_);
v_i_1307_ = v_n_1318_;
goto _start;
}
else
{
lean_object* v_indicesPos_1330_; uint8_t v___x_1331_; 
v_indicesPos_1330_ = lean_ctor_get(v_recursorInfo_1301_, 6);
v___x_1331_ = l_List_elem___at___00Lean_Meta_getMajorTypeIndices_spec__0(v___x_1320_, v_indicesPos_1330_);
if (v___x_1331_ == 0)
{
lean_dec(v___x_1320_);
v_i_1307_ = v_n_1318_;
goto _start;
}
else
{
uint8_t v___x_1334_; 
v___x_1334_ = l_Lean_Expr_isFVar(v_arg_1321_);
if (v___x_1334_ == 0)
{
lean_dec(v___x_1320_);
v_i_1307_ = v_n_1318_;
goto _start;
}
else
{
lean_object* v___x_1337_; lean_object* v___y_1338_; uint8_t v___y_1339_; 
v___x_1337_ = l_Lean_Expr_fvarId_x21(v_idx_1302_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v___x_1337_, v___y_1323_, v___y_1325_, v___y_1326_);
v___y_1338_ = _res.v0;
v___y_1339_ = _res.v1;
}
if (v___y_1339_ == 0)
{
lean_object* v___x_1340_; lean_object* v___y_1341_; uint8_t v___y_1342_; uint8_t v___x_1343_; 
v___x_1340_ = l_Lean_Expr_fvarId_x21(v_arg_1321_);
{
struct lean_results_1 _res = l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg(v___y_1338_, v___x_1340_, v___x_1331_, v___y_1324_);
v___y_1341_ = _res.v0;
v___y_1342_ = _res.v1;
}
v___x_1343_ = lean_unbox(v___y_1341_);
lean_dec(v___y_1341_);
if (v___x_1343_ == 0)
{
lean_dec(v___x_1320_);
v_i_1307_ = v_n_1318_;
goto _start;
}
else
{
lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___y_1358_; uint8_t v___y_1359_; 
lean_inc(v_mvarId_1303_);
v___x_1346_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1346_, 0, v_mvarId_1303_);
v___x_1347_ = lean_obj_once(&l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1, &l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1_once, _init_l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1);
lean_inc_ref(v_idx_1302_);
v___x_1348_ = l_Lean_MessageData_ofExpr(v_idx_1302_);
v___x_1349_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1349_, 0, v___x_1347_);
lean_ctor_set(v___x_1349_, 1, v___x_1348_);
v___x_1350_ = lean_obj_once(&l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__3, &l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__3_once, _init_l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__3);
v___x_1351_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1351_, 0, v___x_1349_);
lean_ctor_set(v___x_1351_, 1, v___x_1350_);
v___x_1352_ = lean_nat_add(v___x_1320_, v_one_1317_);
lean_dec(v___x_1320_);
v___x_1353_ = l_Nat_reprFast(v___x_1352_);
lean_dec(v___x_1352_);
v___x_1354_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1354_, 0, v___x_1353_);
v___x_1355_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1355_, 0, v___x_1354_);
v___x_1356_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1356_, 0, v___x_1351_);
lean_ctor_set(v___x_1356_, 1, v___x_1355_);
v___x_1357_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1357_, 0, v___x_1356_);
lean_inc(v_tacticName_1304_);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v_tacticName_1304_, v___x_1346_, v___x_1357_, v___y_1323_, v___y_1324_, v___y_1325_, v___y_1326_);
v___y_1358_ = _res.v0;
v___y_1359_ = _res.v1;
}
lean_dec_ref_known(v___x_1357_, 1);
if (v___y_1359_ == 0)
{
lean_dec(v___y_1358_);
v_i_1307_ = v_n_1318_;
goto _start;
}
else
{
lean_dec(v_n_1318_);
lean_dec_ref(v_majorType_1305_);
lean_dec(v_tacticName_1304_);
lean_dec(v_mvarId_1303_);
lean_dec_ref(v_idx_1302_);
struct lean_results_1 _res = {v___y_1358_, v___y_1359_};
return _res;
}
}
}
else
{
uint8_t v_tag_1362_; 
lean_dec(v___x_1320_);
lean_dec(v_n_1318_);
lean_dec_ref(v_majorType_1305_);
lean_dec(v_tacticName_1304_);
lean_dec(v_mvarId_1303_);
lean_dec_ref(v_idx_1302_);
v_tag_1362_ = 1;
struct lean_results_1 _res = {v___y_1338_, v_tag_1362_};
return _res;
}
}
}
}
}
v___jp_1363_:
{
uint8_t v___x_1368_; 
v___x_1368_ = lean_nat_dec_lt(v___x_1320_, v_idxPos_1300_);
if (v___x_1368_ == 0)
{
v___y_1323_ = v___y_1364_;
v___y_1324_ = v___y_1365_;
v___y_1325_ = v___y_1366_;
v___y_1326_ = v___y_1367_;
goto v___jp_1322_;
}
else
{
lean_object* v___x_1369_; lean_object* v___y_1370_; uint8_t v___y_1371_; uint8_t v___x_1372_; 
v___x_1369_ = l_Lean_Expr_fvarId_x21(v_idx_1302_);
lean_inc(v_arg_1321_);
{
struct lean_results_1 _res = l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2___redArg(v_arg_1321_, v___x_1369_, v___y_1365_);
v___y_1370_ = _res.v0;
v___y_1371_ = _res.v1;
}
v___x_1372_ = lean_unbox(v___y_1370_);
lean_dec(v___y_1370_);
if (v___x_1372_ == 0)
{
v___y_1323_ = v___y_1364_;
v___y_1324_ = v___y_1365_;
v___y_1325_ = v___y_1366_;
v___y_1326_ = v___y_1367_;
goto v___jp_1322_;
}
else
{
lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; lean_object* v___x_1381_; lean_object* v___y_1382_; uint8_t v___y_1383_; 
lean_inc(v_mvarId_1303_);
v___x_1373_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1373_, 0, v_mvarId_1303_);
v___x_1374_ = lean_obj_once(&l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1, &l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1_once, _init_l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1);
lean_inc_ref(v_idx_1302_);
v___x_1375_ = l_Lean_MessageData_ofExpr(v_idx_1302_);
v___x_1376_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1376_, 0, v___x_1374_);
lean_ctor_set(v___x_1376_, 1, v___x_1375_);
v___x_1377_ = lean_obj_once(&l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__5, &l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__5_once, _init_l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__5);
v___x_1378_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1378_, 0, v___x_1376_);
lean_ctor_set(v___x_1378_, 1, v___x_1377_);
lean_inc_ref(v_majorType_1305_);
v___x_1379_ = l_Lean_indentExpr(v_majorType_1305_);
v___x_1380_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1380_, 0, v___x_1378_);
lean_ctor_set(v___x_1380_, 1, v___x_1379_);
v___x_1381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1381_, 0, v___x_1380_);
lean_inc(v_tacticName_1304_);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v_tacticName_1304_, v___x_1373_, v___x_1381_, v___y_1364_, v___y_1365_, v___y_1366_, v___y_1367_);
v___y_1382_ = _res.v0;
v___y_1383_ = _res.v1;
}
lean_dec_ref_known(v___x_1381_, 1);
if (v___y_1383_ == 0)
{
lean_dec(v___y_1382_);
v___y_1323_ = v___y_1364_;
v___y_1324_ = v___y_1365_;
v___y_1325_ = v___y_1366_;
v___y_1326_ = v___y_1367_;
goto v___jp_1322_;
}
else
{
lean_dec(v___x_1320_);
lean_dec(v_n_1318_);
lean_dec_ref(v_majorType_1305_);
lean_dec(v_tacticName_1304_);
lean_dec(v_mvarId_1303_);
lean_dec_ref(v_idx_1302_);
struct lean_results_1 _res = {v___y_1382_, v___y_1383_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___boxed(lean_object* v___y_1397_, lean_object* v_idxPos_1398_, lean_object* v_recursorInfo_1399_, lean_object* v_idx_1400_, lean_object* v_mvarId_1401_, lean_object* v_tacticName_1402_, lean_object* v_majorType_1403_, lean_object* v_n_1404_, lean_object* v_i_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_, lean_object* v___y_1410_){
_start:
{
lean_object* v_res_1411_; 
{
struct lean_results_1 _res = l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg(v___y_1397_, v_idxPos_1398_, v_recursorInfo_1399_, v_idx_1400_, v_mvarId_1401_, v_tacticName_1402_, v_majorType_1403_, v_n_1404_, v_i_1405_, v___y_1406_, v___y_1407_, v___y_1408_, v___y_1409_);
v_res_1411_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1411_, 0, _res.v0);
}
lean_dec(v___y_1409_);
lean_dec_ref(v___y_1408_);
lean_dec(v___y_1407_);
lean_dec_ref(v___y_1406_);
lean_dec(v_n_1404_);
lean_dec_ref(v_recursorInfo_1399_);
lean_dec(v_idxPos_1398_);
lean_dec_ref(v___y_1397_);
return v_res_1411_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__1(void){
_start:
{
lean_object* v___x_1413_; lean_object* v___x_1414_; 
v___x_1413_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__0));
v___x_1414_ = l_Lean_stringToMessageData(v___x_1413_);
return v___x_1414_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__3(void){
_start:
{
lean_object* v___x_1416_; lean_object* v___x_1417_; 
v___x_1416_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__2));
v___x_1417_ = l_Lean_stringToMessageData(v___x_1416_);
return v___x_1417_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__5(void){
_start:
{
lean_object* v___x_1419_; lean_object* v___x_1420_; 
v___x_1419_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__4));
v___x_1420_ = l_Lean_stringToMessageData(v___x_1419_);
return v___x_1420_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4(lean_object* v___y_1421_, lean_object* v_recursorInfo_1422_, lean_object* v_mvarId_1423_, lean_object* v_tacticName_1424_, lean_object* v_majorType_1425_, size_t v_sz_1426_, size_t v_i_1427_, lean_object* v_bs_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_){
_start:
{
uint8_t v___x_1434_; 
v___x_1434_ = lean_usize_dec_lt(v_i_1427_, v_sz_1426_);
if (v___x_1434_ == 0)
{
uint8_t v_tag_1435_; 
lean_dec_ref(v_majorType_1425_);
lean_dec(v_tacticName_1424_);
lean_dec(v_mvarId_1423_);
v_tag_1435_ = 0;
struct lean_results_1 _res = {v_bs_1428_, v_tag_1435_};
return _res;
}
else
{
lean_object* v_v_1436_; lean_object* v___x_1437_; lean_object* v_bs_x27_1438_; lean_object* v_a_1440_; lean_object* v___x_1446_; uint8_t v___x_1447_; 
v_v_1436_ = lean_array_uget(v_bs_1428_, v_i_1427_);
v___x_1437_ = lean_unsigned_to_nat(0u);
v_bs_x27_1438_ = lean_array_uset(v_bs_1428_, v_i_1427_, v___x_1437_);
v___x_1446_ = lean_array_get_size(v___y_1421_);
v___x_1447_ = lean_nat_dec_le(v___x_1446_, v_v_1436_);
if (v___x_1447_ == 0)
{
lean_object* v_idx_1448_; lean_object* v___y_1450_; lean_object* v___y_1451_; lean_object* v___y_1452_; lean_object* v___y_1453_; uint8_t v___x_1457_; 
v_idx_1448_ = lean_array_fget_borrowed(v___y_1421_, v_v_1436_);
v___x_1457_ = l_Lean_Expr_isFVar(v_idx_1448_);
if (v___x_1457_ == 0)
{
lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___y_1467_; uint8_t v___y_1468_; 
lean_inc(v_mvarId_1423_);
v___x_1458_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1458_, 0, v_mvarId_1423_);
v___x_1459_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__1);
lean_inc(v_idx_1448_);
v___x_1460_ = l_Lean_MessageData_ofExpr(v_idx_1448_);
v___x_1461_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1461_, 0, v___x_1459_);
lean_ctor_set(v___x_1461_, 1, v___x_1460_);
v___x_1462_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__3, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__3);
v___x_1463_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1463_, 0, v___x_1461_);
lean_ctor_set(v___x_1463_, 1, v___x_1462_);
lean_inc_ref(v_majorType_1425_);
v___x_1464_ = l_Lean_indentExpr(v_majorType_1425_);
v___x_1465_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1465_, 0, v___x_1463_);
lean_ctor_set(v___x_1465_, 1, v___x_1464_);
v___x_1466_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1466_, 0, v___x_1465_);
lean_inc(v_tacticName_1424_);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v_tacticName_1424_, v___x_1458_, v___x_1466_, v___y_1429_, v___y_1430_, v___y_1431_, v___y_1432_);
v___y_1467_ = _res.v0;
v___y_1468_ = _res.v1;
}
lean_dec_ref_known(v___x_1466_, 1);
if (v___y_1468_ == 0)
{
lean_dec(v___y_1467_);
v___y_1450_ = v___y_1429_;
v___y_1451_ = v___y_1430_;
v___y_1452_ = v___y_1431_;
v___y_1453_ = v___y_1432_;
goto v___jp_1449_;
}
else
{
uint8_t v_tag_1469_; 
lean_dec_ref(v_bs_x27_1438_);
lean_dec(v_v_1436_);
lean_dec_ref(v_majorType_1425_);
lean_dec(v_tacticName_1424_);
lean_dec(v_mvarId_1423_);
v_tag_1469_ = 1;
struct lean_results_1 _res = {v___y_1467_, v_tag_1469_};
return _res;
}
}
else
{
v___y_1450_ = v___y_1429_;
v___y_1451_ = v___y_1430_;
v___y_1452_ = v___y_1431_;
v___y_1453_ = v___y_1432_;
goto v___jp_1449_;
}
v___jp_1449_:
{
lean_object* v___y_1454_; uint8_t v___y_1455_; 
lean_inc_ref(v_majorType_1425_);
lean_inc(v_tacticName_1424_);
lean_inc(v_mvarId_1423_);
lean_inc(v_idx_1448_);
{
struct lean_results_1 _res = l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg(v___y_1421_, v_v_1436_, v_recursorInfo_1422_, v_idx_1448_, v_mvarId_1423_, v_tacticName_1424_, v_majorType_1425_, v___x_1446_, v___x_1446_, v___y_1450_, v___y_1451_, v___y_1452_, v___y_1453_);
v___y_1454_ = _res.v0;
v___y_1455_ = _res.v1;
}
lean_dec(v_v_1436_);
if (v___y_1455_ == 0)
{
lean_dec(v___y_1454_);
lean_inc(v_idx_1448_);
v_a_1440_ = v_idx_1448_;
goto v___jp_1439_;
}
else
{
uint8_t v_tag_1456_; 
lean_dec_ref(v_bs_x27_1438_);
lean_dec_ref(v_majorType_1425_);
lean_dec(v_tacticName_1424_);
lean_dec(v_mvarId_1423_);
v_tag_1456_ = 1;
struct lean_results_1 _res = {v___y_1454_, v_tag_1456_};
return _res;
}
}
}
else
{
lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___y_1475_; uint8_t v___y_1476_; 
lean_dec(v_v_1436_);
lean_inc(v_mvarId_1423_);
v___x_1470_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1470_, 0, v_mvarId_1423_);
v___x_1471_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__5, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__5);
lean_inc_ref(v_majorType_1425_);
v___x_1472_ = l_Lean_indentExpr(v_majorType_1425_);
v___x_1473_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1473_, 0, v___x_1471_);
lean_ctor_set(v___x_1473_, 1, v___x_1472_);
v___x_1474_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1474_, 0, v___x_1473_);
lean_inc(v_tacticName_1424_);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v_tacticName_1424_, v___x_1470_, v___x_1474_, v___y_1429_, v___y_1430_, v___y_1431_, v___y_1432_);
v___y_1475_ = _res.v0;
v___y_1476_ = _res.v1;
}
lean_dec_ref_known(v___x_1474_, 1);
if (v___y_1476_ == 0)
{
v_a_1440_ = v___y_1475_;
goto v___jp_1439_;
}
else
{
uint8_t v_tag_1477_; 
lean_dec_ref(v_bs_x27_1438_);
lean_dec_ref(v_majorType_1425_);
lean_dec(v_tacticName_1424_);
lean_dec(v_mvarId_1423_);
v_tag_1477_ = 1;
struct lean_results_1 _res = {v___y_1475_, v_tag_1477_};
return _res;
}
}
v___jp_1439_:
{
size_t v___x_1441_; size_t v___x_1442_; lean_object* v___x_1443_; 
v___x_1441_ = ((size_t)1ULL);
v___x_1442_ = lean_usize_add(v_i_1427_, v___x_1441_);
v___x_1443_ = lean_array_uset(v_bs_x27_1438_, v_i_1427_, v_a_1440_);
v_i_1427_ = v___x_1442_;
v_bs_1428_ = v___x_1443_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___boxed(lean_object* v___y_1478_, lean_object* v_recursorInfo_1479_, lean_object* v_mvarId_1480_, lean_object* v_tacticName_1481_, lean_object* v_majorType_1482_, lean_object* v_sz_1483_, lean_object* v_i_1484_, lean_object* v_bs_1485_, lean_object* v___y_1486_, lean_object* v___y_1487_, lean_object* v___y_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_){
_start:
{
size_t v_sz_boxed_1491_; size_t v_i_boxed_1492_; lean_object* v_res_1493_; 
v_sz_boxed_1491_ = lean_unbox_usize(v_sz_1483_);
lean_dec(v_sz_1483_);
v_i_boxed_1492_ = lean_unbox_usize(v_i_1484_);
lean_dec(v_i_1484_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4(v___y_1478_, v_recursorInfo_1479_, v_mvarId_1480_, v_tacticName_1481_, v_majorType_1482_, v_sz_boxed_1491_, v_i_boxed_1492_, v_bs_1485_, v___y_1486_, v___y_1487_, v___y_1488_, v___y_1489_);
v_res_1493_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1493_, 0, _res.v0);
}
lean_dec(v___y_1489_);
lean_dec_ref(v___y_1488_);
lean_dec(v___y_1487_);
lean_dec_ref(v___y_1486_);
lean_dec_ref(v_recursorInfo_1479_);
lean_dec_ref(v___y_1478_);
return v_res_1493_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMajorTypeIndices(lean_object* v_mvarId_1494_, lean_object* v_tacticName_1495_, lean_object* v_recursorInfo_1496_, lean_object* v_majorType_1497_, lean_object* v_a_1498_, lean_object* v_a_1499_, lean_object* v_a_1500_, lean_object* v_a_1501_){
_start:
{
lean_object* v___y_1504_; uint8_t v___x_1511_; 
v___x_1511_ = l_Lean_Expr_isApp(v_majorType_1497_);
if (v___x_1511_ == 0)
{
lean_object* v___x_1512_; 
v___x_1512_ = ((lean_object*)(l_Lean_Meta_instInhabitedInductionSubgoal_default___closed__0));
v___y_1504_ = v___x_1512_;
goto v___jp_1503_;
}
else
{
lean_object* v___x_1513_; lean_object* v___x_1514_; 
v___x_1513_ = l_Lean_Expr_getAppNumArgs(v_majorType_1497_);
v___x_1514_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1513_, v_majorType_1497_);
lean_dec(v___x_1513_);
v___y_1504_ = v___x_1514_;
goto v___jp_1503_;
}
v___jp_1503_:
{
lean_object* v_indicesPos_1505_; lean_object* v___x_1506_; size_t v_sz_1507_; size_t v___x_1508_; lean_object* v___y_1509_; uint8_t v___y_1510_; 
v_indicesPos_1505_ = lean_ctor_get(v_recursorInfo_1496_, 6);
lean_inc(v_indicesPos_1505_);
v___x_1506_ = lean_array_mk(v_indicesPos_1505_);
v_sz_1507_ = lean_array_size(v___x_1506_);
v___x_1508_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4(v___y_1504_, v_recursorInfo_1496_, v_mvarId_1494_, v_tacticName_1495_, v_majorType_1497_, v_sz_1507_, v___x_1508_, v___x_1506_, v_a_1498_, v_a_1499_, v_a_1500_, v_a_1501_);
v___y_1509_ = _res.v0;
v___y_1510_ = _res.v1;
}
lean_dec_ref(v_recursorInfo_1496_);
lean_dec_ref(v___y_1504_);
struct lean_results_1 _res = {v___y_1509_, v___y_1510_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMajorTypeIndices___boxed(lean_object* v_mvarId_1515_, lean_object* v_tacticName_1516_, lean_object* v_recursorInfo_1517_, lean_object* v_majorType_1518_, lean_object* v_a_1519_, lean_object* v_a_1520_, lean_object* v_a_1521_, lean_object* v_a_1522_, lean_object* v_a_1523_){
_start:
{
lean_object* v_res_1524_; 
{
struct lean_results_1 _res = l_Lean_Meta_getMajorTypeIndices(v_mvarId_1515_, v_tacticName_1516_, v_recursorInfo_1517_, v_majorType_1518_, v_a_1519_, v_a_1520_, v_a_1521_, v_a_1522_);
v_res_1524_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1524_, 0, _res.v0);
}
lean_dec(v_a_1522_);
lean_dec_ref(v_a_1521_);
lean_dec(v_a_1520_);
lean_dec_ref(v_a_1519_);
return v_res_1524_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3(lean_object* v___y_1525_, lean_object* v_idxPos_1526_, lean_object* v_recursorInfo_1527_, lean_object* v_idx_1528_, lean_object* v_mvarId_1529_, lean_object* v_tacticName_1530_, lean_object* v_majorType_1531_, lean_object* v_n_1532_, lean_object* v_i_1533_, lean_object* v_a_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_){
_start:
{
return l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg(v___y_1525_, v_idxPos_1526_, v_recursorInfo_1527_, v_idx_1528_, v_mvarId_1529_, v_tacticName_1530_, v_majorType_1531_, v_n_1532_, v_i_1533_, v___y_1535_, v___y_1536_, v___y_1537_, v___y_1538_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___boxed(lean_object* v___y_1542_, lean_object* v_idxPos_1543_, lean_object* v_recursorInfo_1544_, lean_object* v_idx_1545_, lean_object* v_mvarId_1546_, lean_object* v_tacticName_1547_, lean_object* v_majorType_1548_, lean_object* v_n_1549_, lean_object* v_i_1550_, lean_object* v_a_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_){
_start:
{
lean_object* v_res_1557_; 
{
struct lean_results_1 _res = l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3(v___y_1542_, v_idxPos_1543_, v_recursorInfo_1544_, v_idx_1545_, v_mvarId_1546_, v_tacticName_1547_, v_majorType_1548_, v_n_1549_, v_i_1550_, v_a_1551_, v___y_1552_, v___y_1553_, v___y_1554_, v___y_1555_);
v_res_1557_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1557_, 0, _res.v0);
}
lean_dec(v___y_1555_);
lean_dec_ref(v___y_1554_);
lean_dec(v___y_1553_);
lean_dec_ref(v___y_1552_);
lean_dec(v_n_1549_);
lean_dec_ref(v_recursorInfo_1544_);
lean_dec(v_idxPos_1543_);
lean_dec_ref(v___y_1542_);
return v_res_1557_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1___redArg(lean_object* v_name_1558_, lean_object* v_msg_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_){
_start:
{
lean_object* v_ref_1565_; lean_object* v_msg_1566_; lean_object* v___y_1567_; uint8_t v___y_1568_; lean_object* v___x_1569_; uint8_t v_tag_1570_; 
v_ref_1565_ = lean_ctor_get(v___y_1562_, 2);
v_msg_1566_ = l_Lean_MessageData_tagWithErrorName(v_msg_1559_, v_name_1558_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1_spec__2(v_msg_1566_, v___y_1560_, v___y_1561_, v___y_1562_, v___y_1563_);
v___y_1567_ = _res.v0;
v___y_1568_ = _res.v1;
}
lean_inc(v_ref_1565_);
v___x_1569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1569_, 0, v_ref_1565_);
lean_ctor_set(v___x_1569_, 1, v___y_1567_);
v_tag_1570_ = 1;
struct lean_results_1 _res = {v___x_1569_, v_tag_1570_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1___redArg___boxed(lean_object* v_name_1571_, lean_object* v_msg_1572_, lean_object* v___y_1573_, lean_object* v___y_1574_, lean_object* v___y_1575_, lean_object* v___y_1576_, lean_object* v___y_1577_){
_start:
{
lean_object* v_res_1578_; 
{
struct lean_results_1 _res = l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1___redArg(v_name_1571_, v_msg_1572_, v___y_1573_, v___y_1574_, v___y_1575_, v___y_1576_);
v_res_1578_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1578_, 0, _res.v0);
}
lean_dec(v___y_1576_);
lean_dec_ref(v___y_1575_);
lean_dec(v___y_1574_);
lean_dec_ref(v___y_1573_);
return v_res_1578_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00Lean_Meta_mkRecursorAppPrefix_spec__0(lean_object* v_a_1579_, lean_object* v___x_1580_, lean_object* v_mvarId_1581_, lean_object* v_tacticName_1582_, lean_object* v_x_1583_, lean_object* v_x_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_){
_start:
{
if (!lean_is_scalar(v_x_1584_))
{
lean_object* v_head_1591_; 
v_head_1591_ = lean_ctor_get(v_x_1584_, 0);
lean_inc(v_head_1591_);
if (!lean_is_scalar(v_head_1591_))
{
lean_object* v_tail_1607_; lean_object* v_fst_1608_; lean_object* v_snd_1609_; lean_object* v___x_1611_; uint8_t v_isShared_1612_; uint8_t v_isSharedCheck_1635_; 
v_tail_1607_ = lean_ctor_get(v_x_1584_, 1);
lean_inc(v_tail_1607_);
lean_dec_ref_known(v_x_1584_, 2);
v_fst_1608_ = lean_ctor_get(v_x_1583_, 0);
v_snd_1609_ = lean_ctor_get(v_x_1583_, 1);
v_isSharedCheck_1635_ = !lean_is_exclusive(v_x_1583_);
if (v_isSharedCheck_1635_ == 0)
{
v___x_1611_ = v_x_1583_;
v_isShared_1612_ = v_isSharedCheck_1635_;
goto v_resetjp_1610_;
}
else
{
lean_inc(v_snd_1609_);
lean_inc(v_fst_1608_);
lean_dec(v_x_1583_);
v___x_1611_ = lean_box(0);
v_isShared_1612_ = v_isSharedCheck_1635_;
goto v_resetjp_1610_;
}
v_resetjp_1610_:
{
lean_object* v_idx_1613_; lean_object* v___x_1615_; uint8_t v_isShared_1616_; uint8_t v_isSharedCheck_1634_; 
v_idx_1613_ = lean_ctor_get(v_head_1591_, 0);
v_isSharedCheck_1634_ = !lean_is_exclusive(v_head_1591_);
if (v_isSharedCheck_1634_ == 0)
{
v___x_1615_ = v_head_1591_;
v_isShared_1616_ = v_isSharedCheck_1634_;
goto v_resetjp_1614_;
}
else
{
lean_inc(v_idx_1613_);
lean_dec(v_head_1591_);
v___x_1615_ = lean_box(0);
v_isShared_1616_ = v_isSharedCheck_1634_;
goto v_resetjp_1614_;
}
v_resetjp_1614_:
{
lean_object* v___x_1617_; uint8_t v___x_1618_; 
v___x_1617_ = lean_array_get_size(v___x_1580_);
v___x_1618_ = lean_nat_dec_le(v___x_1617_, v_idx_1613_);
if (v___x_1618_ == 0)
{
lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1622_; 
lean_del_object(v___x_1615_);
v___x_1619_ = lean_array_fget_borrowed(v___x_1580_, v_idx_1613_);
lean_dec(v_idx_1613_);
lean_inc(v___x_1619_);
v___x_1620_ = lean_array_push(v_fst_1608_, v___x_1619_);
if (v_isShared_1612_ == 0)
{
lean_ctor_set(v___x_1611_, 0, v___x_1620_);
v___x_1622_ = v___x_1611_;
goto v_reusejp_1621_;
}
else
{
lean_object* v_reuseFailAlloc_1625_; 
v_reuseFailAlloc_1625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1625_, 0, v___x_1620_);
lean_ctor_set(v_reuseFailAlloc_1625_, 1, v_snd_1609_);
v___x_1622_ = v_reuseFailAlloc_1625_;
goto v_reusejp_1621_;
}
v_reusejp_1621_:
{
v_x_1583_ = v___x_1622_;
v_x_1584_ = v_tail_1607_;
goto _start;
}
}
else
{
lean_object* v___x_1627_; 
lean_dec(v_idx_1613_);
lean_del_object(v___x_1611_);
lean_dec(v_snd_1609_);
lean_dec(v_fst_1608_);
lean_inc(v_mvarId_1581_);
if (v_isShared_1616_ == 0)
{
lean_ctor_set(v___x_1615_, 0, v_mvarId_1581_);
v___x_1627_ = v___x_1615_;
goto v_reusejp_1626_;
}
else
{
lean_object* v_reuseFailAlloc_1633_; 
v_reuseFailAlloc_1633_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1633_, 0, v_mvarId_1581_);
v___x_1627_ = v_reuseFailAlloc_1633_;
goto v_reusejp_1626_;
}
v_reusejp_1626_:
{
lean_object* v___x_1628_; lean_object* v___y_1629_; uint8_t v___y_1630_; 
v___x_1628_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9));
lean_inc(v_tacticName_1582_);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v_tacticName_1582_, v___x_1627_, v___x_1628_, v___y_1585_, v___y_1586_, v___y_1587_, v___y_1588_);
v___y_1629_ = _res.v0;
v___y_1630_ = _res.v1;
}
if (v___y_1630_ == 0)
{
v_x_1583_ = v___y_1629_;
v_x_1584_ = v_tail_1607_;
goto _start;
}
else
{
lean_dec(v_tail_1607_);
lean_dec(v_tacticName_1582_);
lean_dec(v_mvarId_1581_);
lean_dec(v_a_1579_);
struct lean_results_1 _res = {v___y_1629_, v___y_1630_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v_tail_1592_; lean_object* v_fst_1593_; lean_object* v___x_1595_; uint8_t v_isShared_1596_; uint8_t v_isSharedCheck_1605_; 
v_tail_1592_ = lean_ctor_get(v_x_1584_, 1);
lean_inc(v_tail_1592_);
lean_dec_ref_known(v_x_1584_, 2);
v_fst_1593_ = lean_ctor_get(v_x_1583_, 0);
v_isSharedCheck_1605_ = !lean_is_exclusive(v_x_1583_);
if (v_isSharedCheck_1605_ == 0)
{
lean_object* v_unused_1606_; 
v_unused_1606_ = lean_ctor_get(v_x_1583_, 1);
lean_dec(v_unused_1606_);
v___x_1595_ = v_x_1583_;
v_isShared_1596_ = v_isSharedCheck_1605_;
goto v_resetjp_1594_;
}
else
{
lean_inc(v_fst_1593_);
lean_dec(v_x_1583_);
v___x_1595_ = lean_box(0);
v_isShared_1596_ = v_isSharedCheck_1605_;
goto v_resetjp_1594_;
}
v_resetjp_1594_:
{
lean_object* v___x_1597_; uint8_t v___x_1598_; lean_object* v___x_1599_; lean_object* v___x_1601_; 
lean_inc(v_a_1579_);
v___x_1597_ = lean_array_push(v_fst_1593_, v_a_1579_);
v___x_1598_ = 1;
v___x_1599_ = lean_box(v___x_1598_);
if (v_isShared_1596_ == 0)
{
lean_ctor_set(v___x_1595_, 1, v___x_1599_);
lean_ctor_set(v___x_1595_, 0, v___x_1597_);
v___x_1601_ = v___x_1595_;
goto v_reusejp_1600_;
}
else
{
lean_object* v_reuseFailAlloc_1604_; 
v_reuseFailAlloc_1604_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1604_, 0, v___x_1597_);
lean_ctor_set(v_reuseFailAlloc_1604_, 1, v___x_1599_);
v___x_1601_ = v_reuseFailAlloc_1604_;
goto v_reusejp_1600_;
}
v_reusejp_1600_:
{
v_x_1583_ = v___x_1601_;
v_x_1584_ = v_tail_1592_;
goto _start;
}
}
}
}
else
{
uint8_t v_tag_1590_; 
lean_dec(v_tacticName_1582_);
lean_dec(v_mvarId_1581_);
lean_dec(v_a_1579_);
v_tag_1590_ = 0;
struct lean_results_1 _res = {v_x_1583_, v_tag_1590_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Meta_mkRecursorAppPrefix_spec__0___boxed(lean_object* v_a_1636_, lean_object* v___x_1637_, lean_object* v_mvarId_1638_, lean_object* v_tacticName_1639_, lean_object* v_x_1640_, lean_object* v_x_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_){
_start:
{
lean_object* v_res_1647_; 
{
struct lean_results_1 _res = l_List_foldlM___at___00Lean_Meta_mkRecursorAppPrefix_spec__0(v_a_1636_, v___x_1637_, v_mvarId_1638_, v_tacticName_1639_, v_x_1640_, v_x_1641_, v___y_1642_, v___y_1643_, v___y_1644_, v___y_1645_);
v_res_1647_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1647_, 0, _res.v0);
}
lean_dec(v___y_1645_);
lean_dec_ref(v___y_1644_);
lean_dec(v___y_1643_);
lean_dec_ref(v___y_1642_);
lean_dec_ref(v___x_1637_);
return v_res_1647_;
}
}
static lean_object* _init_l_Lean_Meta_mkRecursorAppPrefix___closed__8(void){
_start:
{
lean_object* v___x_1663_; lean_object* v___x_1664_; 
v___x_1663_ = ((lean_object*)(l_Lean_Meta_mkRecursorAppPrefix___closed__7));
v___x_1664_ = l_Lean_stringToMessageData(v___x_1663_);
return v___x_1664_;
}
}
static lean_object* _init_l_Lean_Meta_mkRecursorAppPrefix___closed__10(void){
_start:
{
lean_object* v___x_1666_; lean_object* v___x_1667_; 
v___x_1666_ = ((lean_object*)(l_Lean_Meta_mkRecursorAppPrefix___closed__9));
v___x_1667_ = l_Lean_stringToMessageData(v___x_1666_);
return v___x_1667_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkRecursorAppPrefix(lean_object* v_mvarId_1675_, lean_object* v_tacticName_1676_, lean_object* v_majorFVarId_1677_, lean_object* v_recursorInfo_1678_, lean_object* v_indices_1679_, lean_object* v_a_1680_, lean_object* v_a_1681_, lean_object* v_a_1682_, lean_object* v_a_1683_){
_start:
{
lean_object* v___y_1686_; uint8_t v___y_1687_; lean_object* v_motive_1688_; lean_object* v___y_1689_; lean_object* v___y_1690_; lean_object* v___y_1691_; lean_object* v___y_1692_; lean_object* v_major_1699_; lean_object* v___y_1700_; uint8_t v___y_1701_; 
lean_inc(v_majorFVarId_1677_);
v_major_1699_ = l_Lean_mkFVar(v_majorFVarId_1677_);
lean_inc(v_mvarId_1675_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_1675_, v_a_1680_, v_a_1681_, v_a_1682_, v_a_1683_);
v___y_1700_ = _res.v0;
v___y_1701_ = _res.v1;
}
if (v___y_1701_ == 0)
{
lean_object* v___y_1703_; lean_object* v___y_1704_; lean_object* v___y_1705_; lean_object* v___y_1706_; uint8_t v___y_1707_; uint8_t v___y_1708_; lean_object* v___y_1709_; lean_object* v___y_1710_; lean_object* v___y_1711_; lean_object* v___y_1712_; lean_object* v___y_1727_; uint8_t v___y_1728_; 
lean_inc(v___y_1700_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___y_1700_, v_a_1680_, v_a_1681_, v_a_1682_, v_a_1683_);
v___y_1727_ = _res.v0;
v___y_1728_ = _res.v1;
}
if (v___y_1728_ == 0)
{
lean_object* v___y_1729_; uint8_t v___y_1730_; 
{
struct lean_results_1 _res = l_Lean_Meta_normalizeLevel(v___y_1727_, v_a_1680_, v_a_1681_, v_a_1682_, v_a_1683_);
v___y_1729_ = _res.v0;
v___y_1730_ = _res.v1;
}
if (v___y_1730_ == 0)
{
lean_object* v_majorTypeFn_1732_; lean_object* v_majorTypeArgs_1733_; lean_object* v___y_1734_; lean_object* v___y_1735_; lean_object* v___y_1736_; lean_object* v___y_1737_; lean_object* v___y_1777_; uint8_t v___y_1778_; 
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_majorFVarId_1677_, v_a_1680_, v_a_1682_, v_a_1683_);
v___y_1777_ = _res.v0;
v___y_1778_ = _res.v1;
}
if (v___y_1778_ == 0)
{
lean_object* v_typeName_1779_; lean_object* v___x_1780_; lean_object* v___y_1781_; uint8_t v___y_1782_; 
v_typeName_1779_ = lean_ctor_get(v_recursorInfo_1678_, 1);
v___x_1780_ = l_Lean_LocalDecl_type(v___y_1777_);
lean_dec(v___y_1777_);
lean_inc_ref(v___x_1780_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfUntil(v___x_1780_, v_typeName_1779_, v_a_1680_, v_a_1681_, v_a_1682_, v_a_1683_);
v___y_1781_ = _res.v0;
v___y_1782_ = _res.v1;
}
if (v___y_1782_ == 0)
{
if (lean_obj_tag(v___y_1781_) == 1)
{
lean_object* v_val_1783_; lean_object* v___x_1784_; uint8_t v___x_1785_; 
lean_dec_ref(v___x_1780_);
v_val_1783_ = lean_ctor_get(v___y_1781_, 0);
lean_inc(v_val_1783_);
lean_dec_ref_known(v___y_1781_, 1);
v___x_1784_ = l_Lean_Expr_getAppFn(v_val_1783_);
v___x_1785_ = l_Lean_Expr_isApp(v_val_1783_);
if (v___x_1785_ == 0)
{
lean_object* v___x_1786_; 
lean_dec(v_val_1783_);
v___x_1786_ = ((lean_object*)(l_Lean_Meta_instInhabitedInductionSubgoal_default___closed__0));
v_majorTypeFn_1732_ = v___x_1784_;
v_majorTypeArgs_1733_ = v___x_1786_;
v___y_1734_ = v_a_1680_;
v___y_1735_ = v_a_1681_;
v___y_1736_ = v_a_1682_;
v___y_1737_ = v_a_1683_;
goto v___jp_1731_;
}
else
{
lean_object* v___x_1787_; lean_object* v___x_1788_; 
v___x_1787_ = l_Lean_Expr_getAppNumArgs(v_val_1783_);
v___x_1788_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1787_, v_val_1783_);
lean_dec(v_val_1783_);
lean_dec(v___x_1787_);
v_majorTypeFn_1732_ = v___x_1784_;
v_majorTypeArgs_1733_ = v___x_1788_;
v___y_1734_ = v_a_1680_;
v___y_1735_ = v_a_1681_;
v___y_1736_ = v_a_1682_;
v___y_1737_ = v_a_1683_;
goto v___jp_1731_;
}
}
else
{
lean_dec(v___y_1781_);
lean_dec(v___y_1729_);
lean_dec(v___y_1700_);
lean_dec_ref(v_major_1699_);
lean_dec_ref(v_recursorInfo_1678_);
return l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg(v_tacticName_1676_, v_mvarId_1675_, v___x_1780_, v_a_1680_, v_a_1681_, v_a_1682_, v_a_1683_);
}
}
else
{
uint8_t v_tag_1791_; 
lean_dec_ref(v___x_1780_);
lean_dec(v___y_1729_);
lean_dec(v___y_1700_);
lean_dec_ref(v_major_1699_);
lean_dec_ref(v_recursorInfo_1678_);
lean_dec(v_tacticName_1676_);
lean_dec(v_mvarId_1675_);
v_tag_1791_ = 1;
struct lean_results_1 _res = {v___y_1781_, v_tag_1791_};
return _res;
}
}
else
{
uint8_t v_tag_1792_; 
lean_dec(v___y_1729_);
lean_dec(v___y_1700_);
lean_dec_ref(v_major_1699_);
lean_dec_ref(v_recursorInfo_1678_);
lean_dec(v_tacticName_1676_);
lean_dec(v_mvarId_1675_);
v_tag_1792_ = 1;
struct lean_results_1 _res = {v___y_1777_, v_tag_1792_};
return _res;
}
v___jp_1731_:
{
if (lean_ptr_tag(v_majorTypeFn_1732_) == 4)
{
lean_object* v_us_1738_; lean_object* v_recursorName_1739_; lean_object* v_univLevelPos_1740_; uint8_t v_depElim_1741_; lean_object* v_paramsPos_1742_; lean_object* v___x_1743_; uint8_t v___x_1744_; lean_object* v___x_1745_; lean_object* v___y_1746_; uint8_t v___y_1747_; 
v_us_1738_ = lean_ctor_get(v_majorTypeFn_1732_, 1);
lean_inc(v_us_1738_);
lean_dec_ref_known(v_majorTypeFn_1732_, 2);
v_recursorName_1739_ = lean_ctor_get(v_recursorInfo_1678_, 0);
lean_inc(v_recursorName_1739_);
v_univLevelPos_1740_ = lean_ctor_get(v_recursorInfo_1678_, 2);
lean_inc(v_univLevelPos_1740_);
v_depElim_1741_ = lean_ctor_get_uint8(v_recursorInfo_1678_, sizeof(void*)*8);
v_paramsPos_1742_ = lean_ctor_get(v_recursorInfo_1678_, 5);
lean_inc(v_paramsPos_1742_);
lean_dec_ref(v_recursorInfo_1678_);
v___x_1743_ = lean_array_mk(v_us_1738_);
v___x_1744_ = 0;
v___x_1745_ = ((lean_object*)(l_Lean_Meta_mkRecursorAppPrefix___closed__3));
lean_inc(v_tacticName_1676_);
lean_inc(v_mvarId_1675_);
lean_inc(v___y_1729_);
{
struct lean_results_1 _res = l_List_foldlM___at___00Lean_Meta_mkRecursorAppPrefix_spec__0(v___y_1729_, v___x_1743_, v_mvarId_1675_, v_tacticName_1676_, v___x_1745_, v_univLevelPos_1740_, v___y_1734_, v___y_1735_, v___y_1736_, v___y_1737_);
v___y_1746_ = _res.v0;
v___y_1747_ = _res.v1;
}
lean_dec_ref(v___x_1743_);
if (v___y_1747_ == 0)
{
lean_object* v_snd_1748_; uint8_t v___x_1749_; 
v_snd_1748_ = lean_ctor_get(v___y_1746_, 1);
v___x_1749_ = lean_unbox(v_snd_1748_);
if (v___x_1749_ == 0)
{
lean_object* v_fst_1750_; lean_object* v___x_1752_; uint8_t v_isShared_1753_; uint8_t v_isSharedCheck_1769_; 
v_fst_1750_ = lean_ctor_get(v___y_1746_, 0);
v_isSharedCheck_1769_ = !lean_is_exclusive(v___y_1746_);
if (v_isSharedCheck_1769_ == 0)
{
lean_object* v_unused_1770_; 
v_unused_1770_ = lean_ctor_get(v___y_1746_, 1);
lean_dec(v_unused_1770_);
v___x_1752_ = v___y_1746_;
v_isShared_1753_ = v_isSharedCheck_1769_;
goto v_resetjp_1751_;
}
else
{
lean_inc(v_fst_1750_);
lean_dec(v___y_1746_);
v___x_1752_ = lean_box(0);
v_isShared_1753_ = v_isSharedCheck_1769_;
goto v_resetjp_1751_;
}
v_resetjp_1751_:
{
uint8_t v___x_1754_; 
v___x_1754_ = l_Lean_Level_isZero(v___y_1729_);
lean_dec(v___y_1729_);
if (v___x_1754_ == 0)
{
lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; lean_object* v___x_1760_; 
lean_dec(v_fst_1750_);
lean_dec(v_paramsPos_1742_);
lean_dec_ref(v_majorTypeArgs_1733_);
lean_dec(v___y_1700_);
lean_dec_ref(v_major_1699_);
v___x_1755_ = ((lean_object*)(l_Lean_Meta_mkRecursorAppPrefix___closed__6));
v___x_1756_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1756_, 0, v_mvarId_1675_);
v___x_1757_ = lean_obj_once(&l_Lean_Meta_mkRecursorAppPrefix___closed__8, &l_Lean_Meta_mkRecursorAppPrefix___closed__8_once, _init_l_Lean_Meta_mkRecursorAppPrefix___closed__8);
v___x_1758_ = l_Lean_MessageData_ofName(v_recursorName_1739_);
if (v_isShared_1753_ == 0)
{
lean_ctor_set_tag(v___x_1752_, 8);
lean_ctor_set(v___x_1752_, 1, v___x_1758_);
lean_ctor_set(v___x_1752_, 0, v___x_1757_);
v___x_1760_ = v___x_1752_;
goto v_reusejp_1759_;
}
else
{
lean_object* v_reuseFailAlloc_1768_; 
v_reuseFailAlloc_1768_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1768_, 0, v___x_1757_);
lean_ctor_set(v_reuseFailAlloc_1768_, 1, v___x_1758_);
v___x_1760_ = v_reuseFailAlloc_1768_;
goto v_reusejp_1759_;
}
v_reusejp_1759_:
{
lean_object* v___x_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; lean_object* v___x_1764_; lean_object* v___y_1765_; uint8_t v___y_1766_; uint8_t v_tag_1767_; 
v___x_1761_ = lean_obj_once(&l_Lean_Meta_mkRecursorAppPrefix___closed__10, &l_Lean_Meta_mkRecursorAppPrefix___closed__10_once, _init_l_Lean_Meta_mkRecursorAppPrefix___closed__10);
v___x_1762_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1762_, 0, v___x_1760_);
lean_ctor_set(v___x_1762_, 1, v___x_1761_);
v___x_1763_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1763_, 0, v___x_1762_);
v___x_1764_ = l_Lean_Meta_mkTacticExMsg(v_tacticName_1676_, v___x_1756_, v___x_1763_);
lean_dec_ref_known(v___x_1763_, 1);
{
struct lean_results_1 _res = l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1___redArg(v___x_1755_, v___x_1764_, v___y_1734_, v___y_1735_, v___y_1736_, v___y_1737_);
v___y_1765_ = _res.v0;
v___y_1766_ = _res.v1;
}
v_tag_1767_ = 1;
struct lean_results_1 _res = {v___y_1765_, v_tag_1767_};
return _res;
}
}
else
{
lean_del_object(v___x_1752_);
lean_dec(v_tacticName_1676_);
v___y_1703_ = v_fst_1750_;
v___y_1704_ = v_paramsPos_1742_;
v___y_1705_ = v_recursorName_1739_;
v___y_1706_ = v_majorTypeArgs_1733_;
v___y_1707_ = v_depElim_1741_;
v___y_1708_ = v___x_1744_;
v___y_1709_ = v___y_1734_;
v___y_1710_ = v___y_1735_;
v___y_1711_ = v___y_1736_;
v___y_1712_ = v___y_1737_;
goto v___jp_1702_;
}
}
}
else
{
lean_object* v_fst_1771_; 
lean_dec(v___y_1729_);
lean_dec(v_tacticName_1676_);
v_fst_1771_ = lean_ctor_get(v___y_1746_, 0);
lean_inc(v_fst_1771_);
lean_dec(v___y_1746_);
v___y_1703_ = v_fst_1771_;
v___y_1704_ = v_paramsPos_1742_;
v___y_1705_ = v_recursorName_1739_;
v___y_1706_ = v_majorTypeArgs_1733_;
v___y_1707_ = v_depElim_1741_;
v___y_1708_ = v___x_1744_;
v___y_1709_ = v___y_1734_;
v___y_1710_ = v___y_1735_;
v___y_1711_ = v___y_1736_;
v___y_1712_ = v___y_1737_;
goto v___jp_1702_;
}
}
else
{
uint8_t v_tag_1772_; 
lean_dec(v_paramsPos_1742_);
lean_dec(v_recursorName_1739_);
lean_dec_ref(v_majorTypeArgs_1733_);
lean_dec(v___y_1729_);
lean_dec(v___y_1700_);
lean_dec_ref(v_major_1699_);
lean_dec(v_tacticName_1676_);
lean_dec(v_mvarId_1675_);
v_tag_1772_ = 1;
struct lean_results_1 _res = {v___y_1746_, v_tag_1772_};
return _res;
}
}
else
{
lean_object* v___x_1773_; lean_object* v___x_1774_; 
lean_dec_ref(v_majorTypeArgs_1733_);
lean_dec_ref(v_majorTypeFn_1732_);
lean_dec(v___y_1729_);
lean_dec(v___y_1700_);
lean_dec_ref(v_major_1699_);
lean_dec_ref(v_recursorInfo_1678_);
v___x_1773_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1773_, 0, v_mvarId_1675_);
v___x_1774_ = ((lean_object*)(l_Lean_Meta_mkRecursorAppPrefix___closed__14));
return l_Lean_Meta_throwTacticEx___redArg(v_tacticName_1676_, v___x_1773_, v___x_1774_, v___y_1734_, v___y_1735_, v___y_1736_, v___y_1737_);
}
}
}
else
{
uint8_t v_tag_1793_; 
lean_dec(v___y_1700_);
lean_dec_ref(v_major_1699_);
lean_dec_ref(v_recursorInfo_1678_);
lean_dec(v_majorFVarId_1677_);
lean_dec(v_tacticName_1676_);
lean_dec(v_mvarId_1675_);
v_tag_1793_ = 1;
struct lean_results_1 _res = {v___y_1729_, v_tag_1793_};
return _res;
}
}
else
{
uint8_t v_tag_1794_; 
lean_dec(v___y_1700_);
lean_dec_ref(v_major_1699_);
lean_dec_ref(v_recursorInfo_1678_);
lean_dec(v_majorFVarId_1677_);
lean_dec(v_tacticName_1676_);
lean_dec(v_mvarId_1675_);
v_tag_1794_ = 1;
struct lean_results_1 _res = {v___y_1727_, v_tag_1794_};
return _res;
}
v___jp_1702_:
{
lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___y_1715_; uint8_t v___y_1716_; 
v___x_1713_ = lean_array_to_list(v___y_1703_);
v___x_1714_ = l_Lean_mkConst(v___y_1705_, v___x_1713_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams(v_mvarId_1675_, v___y_1706_, v___y_1704_, v___x_1714_, v___y_1709_, v___y_1710_, v___y_1711_, v___y_1712_);
v___y_1715_ = _res.v0;
v___y_1716_ = _res.v1;
}
lean_dec_ref(v___y_1706_);
if (v___y_1716_ == 0)
{
if (v___y_1707_ == 0)
{
lean_dec_ref(v_major_1699_);
v___y_1686_ = v___y_1715_;
v___y_1687_ = v___y_1708_;
v_motive_1688_ = v___y_1700_;
v___y_1689_ = v___y_1709_;
v___y_1690_ = v___y_1710_;
v___y_1691_ = v___y_1711_;
v___y_1692_ = v___y_1712_;
goto v___jp_1685_;
}
else
{
lean_object* v___x_1717_; 
lean_inc_ref(v_major_1699_);
v___x_1717_ = lean_infer_type(v_major_1699_, v___y_1709_, v___y_1710_, v___y_1711_, v___y_1712_);
if (lean_ptr_tag(v___x_1717_) == 0)
{
lean_object* v_a_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___y_1722_; uint8_t v___y_1723_; 
v_a_1718_ = lean_ctor_get(v___x_1717_, 0);
lean_inc(v_a_1718_);
lean_dec_ref_known(v___x_1717_, 1);
v___x_1719_ = lean_unsigned_to_nat(1u);
v___x_1720_ = lean_mk_empty_array_with_capacity(v___x_1719_);
v___x_1721_ = lean_array_push(v___x_1720_, v_major_1699_);
{
struct lean_results_1 _res = l_Lean_Expr_abstractM(v___y_1700_, v___x_1721_, v___y_1709_, v___y_1710_, v___y_1711_, v___y_1712_);
v___y_1722_ = _res.v0;
v___y_1723_ = _res.v1;
}
lean_dec_ref(v___x_1721_);
if (v___y_1723_ == 0)
{
lean_object* v___x_1724_; uint8_t v___x_1725_; lean_object* v___x_1726_; 
v___x_1724_ = ((lean_object*)(l_Lean_Meta_mkRecursorAppPrefix___closed__1));
v___x_1725_ = 0;
v___x_1726_ = l_Lean_mkLambda(v___x_1724_, v___x_1725_, v_a_1718_, v___y_1722_);
v___y_1686_ = v___y_1715_;
v___y_1687_ = v___y_1708_;
v_motive_1688_ = v___x_1726_;
v___y_1689_ = v___y_1709_;
v___y_1690_ = v___y_1710_;
v___y_1691_ = v___y_1711_;
v___y_1692_ = v___y_1712_;
goto v___jp_1685_;
}
else
{
lean_dec(v_a_1718_);
lean_dec(v___y_1715_);
struct lean_results_1 _res = {v___y_1722_, v___y_1723_};
return _res;
}
}
else
{
lean_dec(v___y_1715_);
lean_dec(v___y_1700_);
lean_dec_ref(v_major_1699_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1717_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1717_);
lean_dec_ref(v___x_1717_);
return _res;
}
}
}
else
{
lean_dec(v___y_1700_);
lean_dec_ref(v_major_1699_);
struct lean_results_1 _res = {v___y_1715_, v___y_1716_};
return _res;
}
}
}
else
{
lean_dec_ref(v_major_1699_);
lean_dec_ref(v_recursorInfo_1678_);
lean_dec(v_majorFVarId_1677_);
lean_dec(v_tacticName_1676_);
lean_dec(v_mvarId_1675_);
struct lean_results_1 _res = {v___y_1700_, v___y_1701_};
return _res;
}
v___jp_1685_:
{
uint8_t v___x_1693_; uint8_t v___x_1694_; lean_object* v___y_1695_; uint8_t v___y_1696_; 
v___x_1693_ = 1;
v___x_1694_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_indices_1679_, v_motive_1688_, v___y_1687_, v___x_1693_, v___y_1687_, v___x_1693_, v___x_1694_, v___y_1689_, v___y_1690_, v___y_1691_, v___y_1692_);
v___y_1695_ = _res.v0;
v___y_1696_ = _res.v1;
}
if (v___y_1696_ == 0)
{
lean_object* v___x_1697_; uint8_t v_tag_1698_; 
v___x_1697_ = l_Lean_Expr_app___override(v___y_1686_, v___y_1695_);
v_tag_1698_ = 0;
struct lean_results_1 _res = {v___x_1697_, v_tag_1698_};
return _res;
}
else
{
lean_dec_ref(v___y_1686_);
struct lean_results_1 _res = {v___y_1695_, v___y_1696_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkRecursorAppPrefix___boxed(lean_object* v_mvarId_1795_, lean_object* v_tacticName_1796_, lean_object* v_majorFVarId_1797_, lean_object* v_recursorInfo_1798_, lean_object* v_indices_1799_, lean_object* v_a_1800_, lean_object* v_a_1801_, lean_object* v_a_1802_, lean_object* v_a_1803_, lean_object* v_a_1804_){
_start:
{
lean_object* v_res_1805_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkRecursorAppPrefix(v_mvarId_1795_, v_tacticName_1796_, v_majorFVarId_1797_, v_recursorInfo_1798_, v_indices_1799_, v_a_1800_, v_a_1801_, v_a_1802_, v_a_1803_);
v_res_1805_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1805_, 0, _res.v0);
}
lean_dec(v_a_1803_);
lean_dec_ref(v_a_1802_);
lean_dec(v_a_1801_);
lean_dec_ref(v_a_1800_);
lean_dec_ref(v_indices_1799_);
return v_res_1805_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1(lean_object* v_00_u03b1_1806_, lean_object* v_name_1807_, lean_object* v_msg_1808_, lean_object* v___y_1809_, lean_object* v___y_1810_, lean_object* v___y_1811_, lean_object* v___y_1812_){
_start:
{
return l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1___redArg(v_name_1807_, v_msg_1808_, v___y_1809_, v___y_1810_, v___y_1811_, v___y_1812_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1___boxed(lean_object* v_00_u03b1_1816_, lean_object* v_name_1817_, lean_object* v_msg_1818_, lean_object* v___y_1819_, lean_object* v___y_1820_, lean_object* v___y_1821_, lean_object* v___y_1822_, lean_object* v___y_1823_){
_start:
{
lean_object* v_res_1824_; 
{
struct lean_results_1 _res = l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1(v_00_u03b1_1816_, v_name_1817_, v_msg_1818_, v___y_1819_, v___y_1820_, v___y_1821_, v___y_1822_);
v_res_1824_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1824_, 0, _res.v0);
}
lean_dec(v___y_1822_);
lean_dec_ref(v___y_1821_);
lean_dec(v___y_1820_);
lean_dec_ref(v___y_1819_);
return v_res_1824_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___redArg(lean_object* v_mvarId_1825_, lean_object* v_x_1826_, lean_object* v___y_1827_, lean_object* v___y_1828_, lean_object* v___y_1829_, lean_object* v___y_1830_){
_start:
{
lean_object* v___y_1832_; uint8_t v___y_1833_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1825_, v_x_1826_, v___y_1827_, v___y_1828_, v___y_1829_, v___y_1830_);
v___y_1832_ = _res.v0;
v___y_1833_ = _res.v1;
}
if (v___y_1833_ == 0)
{
uint8_t v_tag_1834_; 
v_tag_1834_ = 0;
struct lean_results_1 _res = {v___y_1832_, v_tag_1834_};
return _res;
}
else
{
uint8_t v_tag_1835_; 
v_tag_1835_ = 1;
struct lean_results_1 _res = {v___y_1832_, v_tag_1835_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___redArg___boxed(lean_object* v_mvarId_1836_, lean_object* v_x_1837_, lean_object* v___y_1838_, lean_object* v___y_1839_, lean_object* v___y_1840_, lean_object* v___y_1841_, lean_object* v___y_1842_){
_start:
{
lean_object* v_res_1843_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___redArg(v_mvarId_1836_, v_x_1837_, v___y_1838_, v___y_1839_, v___y_1840_, v___y_1841_);
v_res_1843_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1843_, 0, _res.v0);
}
lean_dec(v___y_1841_);
lean_dec_ref(v___y_1840_);
lean_dec(v___y_1839_);
lean_dec_ref(v___y_1838_);
return v_res_1843_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3(lean_object* v_00_u03b1_1844_, lean_object* v_mvarId_1845_, lean_object* v_x_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_, lean_object* v___y_1849_, lean_object* v___y_1850_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___redArg(v_mvarId_1845_, v_x_1846_, v___y_1847_, v___y_1848_, v___y_1849_, v___y_1850_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___boxed(lean_object* v_00_u03b1_1854_, lean_object* v_mvarId_1855_, lean_object* v_x_1856_, lean_object* v___y_1857_, lean_object* v___y_1858_, lean_object* v___y_1859_, lean_object* v___y_1860_, lean_object* v___y_1861_){
_start:
{
lean_object* v_res_1862_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3(v_00_u03b1_1854_, v_mvarId_1855_, v_x_1856_, v___y_1857_, v___y_1858_, v___y_1859_, v___y_1860_);
v_res_1862_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1862_, 0, _res.v0);
}
lean_dec(v___y_1860_);
lean_dec_ref(v___y_1859_);
lean_dec(v___y_1858_);
lean_dec_ref(v___y_1857_);
return v_res_1862_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_induction___lam__0(lean_object* v_snd_1863_, lean_object* v___x_1864_, lean_object* v_fst_1865_, lean_object* v_a_1866_, lean_object* v___x_1867_, lean_object* v_givenNames_1868_, lean_object* v_fst_1869_, lean_object* v___x_1870_, lean_object* v_fst_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_, lean_object* v___y_1874_, lean_object* v___y_1875_){
_start:
{
lean_object* v___y_1877_; uint8_t v___y_1878_; 
lean_inc_ref(v_a_1866_);
lean_inc(v_snd_1863_);
{
struct lean_results_1 _res = l_Lean_Meta_mkRecursorAppPrefix(v_snd_1863_, v___x_1864_, v_fst_1865_, v_a_1866_, v___x_1867_, v___y_1872_, v___y_1873_, v___y_1874_, v___y_1875_);
v___y_1877_ = _res.v0;
v___y_1878_ = _res.v1;
}
if (v___y_1878_ == 0)
{
lean_object* v___y_1879_; uint8_t v___y_1880_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize(v_snd_1863_, v_givenNames_1868_, v_a_1866_, v_fst_1869_, v___x_1870_, v___x_1867_, v_fst_1871_, v___y_1877_, v___y_1872_, v___y_1873_, v___y_1874_, v___y_1875_);
v___y_1879_ = _res.v0;
v___y_1880_ = _res.v1;
}
lean_dec_ref(v_a_1866_);
struct lean_results_1 _res = {v___y_1879_, v___y_1880_};
return _res;
}
else
{
uint8_t v_tag_1881_; 
lean_dec(v_fst_1871_);
lean_dec_ref(v___x_1870_);
lean_dec_ref(v_a_1866_);
lean_dec(v_snd_1863_);
v_tag_1881_ = 1;
struct lean_results_1 _res = {v___y_1877_, v_tag_1881_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_induction___lam__0___boxed(lean_object* v_snd_1882_, lean_object* v___x_1883_, lean_object* v_fst_1884_, lean_object* v_a_1885_, lean_object* v___x_1886_, lean_object* v_givenNames_1887_, lean_object* v_fst_1888_, lean_object* v___x_1889_, lean_object* v_fst_1890_, lean_object* v___y_1891_, lean_object* v___y_1892_, lean_object* v___y_1893_, lean_object* v___y_1894_, lean_object* v___y_1895_){
_start:
{
lean_object* v_res_1896_; 
{
struct lean_results_1 _res = l_Lean_MVarId_induction___lam__0(v_snd_1882_, v___x_1883_, v_fst_1884_, v_a_1885_, v___x_1886_, v_givenNames_1887_, v_fst_1888_, v___x_1889_, v_fst_1890_, v___y_1891_, v___y_1892_, v___y_1893_, v___y_1894_);
v_res_1896_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1896_, 0, _res.v0);
}
lean_dec(v___y_1894_);
lean_dec_ref(v___y_1893_);
lean_dec(v___y_1892_);
lean_dec_ref(v___y_1891_);
lean_dec_ref(v_fst_1888_);
lean_dec_ref(v_givenNames_1887_);
lean_dec_ref(v___x_1886_);
return v_res_1896_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_induction_spec__2(lean_object* v_fst_1897_, lean_object* v_as_1898_, size_t v_sz_1899_, size_t v_i_1900_, lean_object* v_b_1901_){
_start:
{
uint8_t v___x_1902_; 
v___x_1902_ = lean_usize_dec_lt(v_i_1900_, v_sz_1899_);
if (v___x_1902_ == 0)
{
return v_b_1901_;
}
else
{
lean_object* v_fst_1903_; lean_object* v_snd_1904_; lean_object* v___x_1906_; uint8_t v_isShared_1907_; uint8_t v_isSharedCheck_1922_; 
v_fst_1903_ = lean_ctor_get(v_b_1901_, 0);
v_snd_1904_ = lean_ctor_get(v_b_1901_, 1);
v_isSharedCheck_1922_ = !lean_is_exclusive(v_b_1901_);
if (v_isSharedCheck_1922_ == 0)
{
v___x_1906_ = v_b_1901_;
v_isShared_1907_ = v_isSharedCheck_1922_;
goto v_resetjp_1905_;
}
else
{
lean_inc(v_snd_1904_);
lean_inc(v_fst_1903_);
lean_dec(v_b_1901_);
v___x_1906_ = lean_box(0);
v_isShared_1907_ = v_isSharedCheck_1922_;
goto v_resetjp_1905_;
}
v_resetjp_1905_:
{
lean_object* v___x_1908_; lean_object* v_a_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1917_; 
v___x_1908_ = lean_box(0);
v_a_1909_ = lean_array_uget_borrowed(v_as_1898_, v_i_1900_);
v___x_1910_ = l_Lean_Expr_fvarId_x21(v_a_1909_);
v___x_1911_ = lean_array_get_borrowed(v___x_1908_, v_fst_1897_, v_snd_1904_);
lean_inc(v___x_1911_);
v___x_1912_ = l_Lean_mkFVar(v___x_1911_);
v___x_1913_ = l_Lean_Meta_FVarSubst_insert(v_fst_1903_, v___x_1910_, v___x_1912_);
v___x_1914_ = lean_unsigned_to_nat(1u);
v___x_1915_ = lean_nat_add(v_snd_1904_, v___x_1914_);
lean_dec(v_snd_1904_);
if (v_isShared_1907_ == 0)
{
lean_ctor_set(v___x_1906_, 1, v___x_1915_);
lean_ctor_set(v___x_1906_, 0, v___x_1913_);
v___x_1917_ = v___x_1906_;
goto v_reusejp_1916_;
}
else
{
lean_object* v_reuseFailAlloc_1921_; 
v_reuseFailAlloc_1921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1921_, 0, v___x_1913_);
lean_ctor_set(v_reuseFailAlloc_1921_, 1, v___x_1915_);
v___x_1917_ = v_reuseFailAlloc_1921_;
goto v_reusejp_1916_;
}
v_reusejp_1916_:
{
size_t v___x_1918_; size_t v___x_1919_; 
v___x_1918_ = ((size_t)1ULL);
v___x_1919_ = lean_usize_add(v_i_1900_, v___x_1918_);
v_i_1900_ = v___x_1919_;
v_b_1901_ = v___x_1917_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_induction_spec__2___boxed(lean_object* v_fst_1923_, lean_object* v_as_1924_, lean_object* v_sz_1925_, lean_object* v_i_1926_, lean_object* v_b_1927_){
_start:
{
size_t v_sz_boxed_1928_; size_t v_i_boxed_1929_; lean_object* v_res_1930_; 
v_sz_boxed_1928_ = lean_unbox_usize(v_sz_1925_);
lean_dec(v_sz_1925_);
v_i_boxed_1929_ = lean_unbox_usize(v_i_1926_);
lean_dec(v_i_1926_);
v_res_1930_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_induction_spec__2(v_fst_1923_, v_as_1924_, v_sz_boxed_1928_, v_i_boxed_1929_, v_b_1927_);
lean_dec_ref(v_as_1924_);
lean_dec_ref(v_fst_1923_);
return v_res_1930_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_induction_spec__1(size_t v_sz_1931_, size_t v_i_1932_, lean_object* v_bs_1933_){
_start:
{
uint8_t v___x_1934_; 
v___x_1934_ = lean_usize_dec_lt(v_i_1932_, v_sz_1931_);
if (v___x_1934_ == 0)
{
return v_bs_1933_;
}
else
{
lean_object* v_v_1935_; lean_object* v___x_1936_; lean_object* v_bs_x27_1937_; lean_object* v___x_1938_; size_t v___x_1939_; size_t v___x_1940_; lean_object* v___x_1941_; 
v_v_1935_ = lean_array_uget(v_bs_1933_, v_i_1932_);
v___x_1936_ = lean_unsigned_to_nat(0u);
v_bs_x27_1937_ = lean_array_uset(v_bs_1933_, v_i_1932_, v___x_1936_);
v___x_1938_ = l_Lean_Expr_fvarId_x21(v_v_1935_);
lean_dec(v_v_1935_);
v___x_1939_ = ((size_t)1ULL);
v___x_1940_ = lean_usize_add(v_i_1932_, v___x_1939_);
v___x_1941_ = lean_array_uset(v_bs_x27_1937_, v_i_1932_, v___x_1938_);
v_i_1932_ = v___x_1940_;
v_bs_1933_ = v___x_1941_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_induction_spec__1___boxed(lean_object* v_sz_1943_, lean_object* v_i_1944_, lean_object* v_bs_1945_){
_start:
{
size_t v_sz_boxed_1946_; size_t v_i_boxed_1947_; lean_object* v_res_1948_; 
v_sz_boxed_1946_ = lean_unbox_usize(v_sz_1943_);
lean_dec(v_sz_1943_);
v_i_boxed_1947_ = lean_unbox_usize(v_i_1944_);
lean_dec(v_i_1944_);
v_res_1948_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_induction_spec__1(v_sz_boxed_1946_, v_i_boxed_1947_, v_bs_1945_);
return v_res_1948_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_MVarId_induction_spec__0(lean_object* v_majorTypeArgs_1949_, lean_object* v_mvarId_1950_, lean_object* v_val_1951_, lean_object* v_as_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_){
_start:
{
if (!lean_is_scalar(v_as_1952_))
{
lean_object* v_head_1960_; 
v_head_1960_ = lean_ctor_get(v_as_1952_, 0);
lean_inc(v_head_1960_);
if (!lean_is_scalar(v_head_1960_))
{
lean_object* v_tail_1964_; lean_object* v___x_1966_; uint8_t v_isShared_1967_; uint8_t v_isSharedCheck_1991_; 
v_tail_1964_ = lean_ctor_get(v_as_1952_, 1);
v_isSharedCheck_1991_ = !lean_is_exclusive(v_as_1952_);
if (v_isSharedCheck_1991_ == 0)
{
lean_object* v_unused_1992_; 
v_unused_1992_ = lean_ctor_get(v_as_1952_, 0);
lean_dec(v_unused_1992_);
v___x_1966_ = v_as_1952_;
v_isShared_1967_ = v_isSharedCheck_1991_;
goto v_resetjp_1965_;
}
else
{
lean_inc(v_tail_1964_);
lean_dec(v_as_1952_);
v___x_1966_ = lean_box(0);
v_isShared_1967_ = v_isSharedCheck_1991_;
goto v_resetjp_1965_;
}
v_resetjp_1965_:
{
lean_object* v_val_1968_; lean_object* v___x_1970_; uint8_t v_isShared_1971_; uint8_t v_isSharedCheck_1990_; 
v_val_1968_ = lean_ctor_get(v_head_1960_, 0);
v_isSharedCheck_1990_ = !lean_is_exclusive(v_head_1960_);
if (v_isSharedCheck_1990_ == 0)
{
v___x_1970_ = v_head_1960_;
v_isShared_1971_ = v_isSharedCheck_1990_;
goto v_resetjp_1969_;
}
else
{
lean_inc(v_val_1968_);
lean_dec(v_head_1960_);
v___x_1970_ = lean_box(0);
v_isShared_1971_ = v_isSharedCheck_1990_;
goto v_resetjp_1969_;
}
v_resetjp_1969_:
{
lean_object* v___x_1972_; uint8_t v___x_1973_; 
v___x_1972_ = lean_array_get_size(v_majorTypeArgs_1949_);
v___x_1973_ = lean_nat_dec_le(v___x_1972_, v_val_1968_);
lean_dec(v_val_1968_);
if (v___x_1973_ == 0)
{
lean_del_object(v___x_1970_);
lean_del_object(v___x_1966_);
v_as_1952_ = v_tail_1964_;
goto _start;
}
else
{
lean_object* v___x_1976_; lean_object* v___x_1978_; 
v___x_1976_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__1));
lean_inc(v_mvarId_1950_);
if (v_isShared_1971_ == 0)
{
lean_ctor_set(v___x_1970_, 0, v_mvarId_1950_);
v___x_1978_ = v___x_1970_;
goto v_reusejp_1977_;
}
else
{
lean_object* v_reuseFailAlloc_1989_; 
v_reuseFailAlloc_1989_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1989_, 0, v_mvarId_1950_);
v___x_1978_ = v_reuseFailAlloc_1989_;
goto v_reusejp_1977_;
}
v_reusejp_1977_:
{
lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1982_; 
v___x_1979_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__5, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__5);
lean_inc_ref(v_val_1951_);
v___x_1980_ = l_Lean_indentExpr(v_val_1951_);
if (v_isShared_1967_ == 0)
{
lean_ctor_set_tag(v___x_1966_, 8);
lean_ctor_set(v___x_1966_, 1, v___x_1980_);
lean_ctor_set(v___x_1966_, 0, v___x_1979_);
v___x_1982_ = v___x_1966_;
goto v_reusejp_1981_;
}
else
{
lean_object* v_reuseFailAlloc_1988_; 
v_reuseFailAlloc_1988_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1988_, 0, v___x_1979_);
lean_ctor_set(v_reuseFailAlloc_1988_, 1, v___x_1980_);
v___x_1982_ = v_reuseFailAlloc_1988_;
goto v_reusejp_1981_;
}
v_reusejp_1981_:
{
lean_object* v___x_1983_; lean_object* v___y_1984_; uint8_t v___y_1985_; 
v___x_1983_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1983_, 0, v___x_1982_);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___x_1976_, v___x_1978_, v___x_1983_, v___y_1953_, v___y_1954_, v___y_1955_, v___y_1956_);
v___y_1984_ = _res.v0;
v___y_1985_ = _res.v1;
}
lean_dec_ref_known(v___x_1983_, 1);
if (v___y_1985_ == 0)
{
lean_dec(v___y_1984_);
v_as_1952_ = v_tail_1964_;
goto _start;
}
else
{
lean_dec(v_tail_1964_);
lean_dec_ref(v_val_1951_);
lean_dec(v_mvarId_1950_);
struct lean_results_1 _res = {v___y_1984_, v___y_1985_};
return _res;
}
}
}
}
}
}
}
else
{
lean_object* v_tail_1961_; 
v_tail_1961_ = lean_ctor_get(v_as_1952_, 1);
lean_inc(v_tail_1961_);
lean_dec_ref_known(v_as_1952_, 2);
v_as_1952_ = v_tail_1961_;
goto _start;
}
}
else
{
lean_object* v___x_1958_; uint8_t v_tag_1959_; 
lean_dec_ref(v_val_1951_);
lean_dec(v_mvarId_1950_);
v___x_1958_ = lean_box(0);
v_tag_1959_ = 0;
struct lean_results_1 _res = {v___x_1958_, v_tag_1959_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_MVarId_induction_spec__0___boxed(lean_object* v_majorTypeArgs_1993_, lean_object* v_mvarId_1994_, lean_object* v_val_1995_, lean_object* v_as_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_, lean_object* v___y_1999_, lean_object* v___y_2000_, lean_object* v___y_2001_){
_start:
{
lean_object* v_res_2002_; 
{
struct lean_results_1 _res = l_List_forM___at___00Lean_MVarId_induction_spec__0(v_majorTypeArgs_1993_, v_mvarId_1994_, v_val_1995_, v_as_1996_, v___y_1997_, v___y_1998_, v___y_1999_, v___y_2000_);
v_res_2002_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2002_, 0, _res.v0);
}
lean_dec(v___y_2000_);
lean_dec_ref(v___y_1999_);
lean_dec(v___y_1998_);
lean_dec_ref(v___y_1997_);
lean_dec_ref(v_majorTypeArgs_1993_);
return v_res_2002_;
}
}
static lean_object* _init_l_Lean_MVarId_induction___lam__1___closed__1(void){
_start:
{
lean_object* v___x_2004_; lean_object* v___x_2005_; 
v___x_2004_ = ((lean_object*)(l_Lean_MVarId_induction___lam__1___closed__0));
v___x_2005_ = l_Lean_stringToMessageData(v___x_2004_);
return v___x_2005_;
}
}
static lean_object* _init_l_Lean_MVarId_induction___lam__1___closed__3(void){
_start:
{
lean_object* v___x_2007_; lean_object* v___x_2008_; 
v___x_2007_ = ((lean_object*)(l_Lean_MVarId_induction___lam__1___closed__2));
v___x_2008_ = l_Lean_stringToMessageData(v___x_2007_);
return v___x_2008_;
}
}
static lean_object* _init_l_Lean_MVarId_induction___lam__1___closed__5(void){
_start:
{
lean_object* v___x_2010_; lean_object* v___x_2011_; 
v___x_2010_ = ((lean_object*)(l_Lean_MVarId_induction___lam__1___closed__4));
v___x_2011_ = l_Lean_stringToMessageData(v___x_2010_);
return v___x_2011_;
}
}
static lean_object* _init_l_Lean_MVarId_induction___lam__1___closed__7(void){
_start:
{
lean_object* v___x_2013_; lean_object* v___x_2014_; 
v___x_2013_ = ((lean_object*)(l_Lean_MVarId_induction___lam__1___closed__6));
v___x_2014_ = l_Lean_stringToMessageData(v___x_2013_);
return v___x_2014_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_induction___lam__1(lean_object* v___x_2015_, lean_object* v_mvarId_2016_, lean_object* v_majorFVarId_2017_, lean_object* v_recursorName_2018_, lean_object* v_givenNames_2019_, lean_object* v_cls_2020_, lean_object* v___y_2021_, lean_object* v___y_2022_, lean_object* v___y_2023_, lean_object* v___y_2024_){
_start:
{
lean_object* v___y_2027_; lean_object* v___y_2028_; lean_object* v___y_2029_; lean_object* v___y_2030_; lean_object* v___y_2031_; lean_object* v___y_2032_; lean_object* v___y_2033_; size_t v___y_2034_; lean_object* v___y_2035_; lean_object* v___y_2036_; lean_object* v___y_2037_; lean_object* v___y_2038_; lean_object* v___y_2039_; lean_object* v___y_2040_; lean_object* v___y_2047_; lean_object* v___y_2048_; lean_object* v___y_2049_; lean_object* v___y_2050_; lean_object* v___y_2051_; lean_object* v___y_2052_; lean_object* v___y_2053_; lean_object* v___y_2112_; uint8_t v___y_2113_; lean_object* v___y_2114_; lean_object* v___y_2115_; lean_object* v___y_2116_; lean_object* v___y_2117_; lean_object* v___y_2118_; lean_object* v_majorTypeArgs_2119_; lean_object* v___y_2120_; lean_object* v___y_2121_; lean_object* v___y_2122_; lean_object* v___y_2123_; lean_object* v___y_2147_; lean_object* v___y_2148_; lean_object* v___y_2149_; lean_object* v___y_2150_; lean_object* v_toCold_2176_; lean_object* v_options_2177_; uint8_t v_hasTrace_2178_; 
v_toCold_2176_ = lean_ctor_get(v___y_2023_, 0);
v_options_2177_ = lean_ctor_get(v_toCold_2176_, 2);
v_hasTrace_2178_ = lean_ctor_get_uint8(v_options_2177_, sizeof(void*)*1);
if (v_hasTrace_2178_ == 0)
{
v___y_2147_ = v___y_2021_;
v___y_2148_ = v___y_2022_;
v___y_2149_ = v___y_2023_;
v___y_2150_ = v___y_2024_;
goto v___jp_2146_;
}
else
{
lean_object* v_inheritedTraceOptions_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; uint8_t v___x_2182_; 
v_inheritedTraceOptions_2179_ = lean_ctor_get(v_toCold_2176_, 11);
v___x_2180_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__4));
lean_inc(v_cls_2020_);
v___x_2181_ = l_Lean_Name_append(v___x_2180_, v_cls_2020_);
v___x_2182_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2179_, v_options_2177_, v___x_2181_);
lean_dec(v___x_2181_);
if (v___x_2182_ == 0)
{
v___y_2147_ = v___y_2021_;
v___y_2148_ = v___y_2022_;
v___y_2149_ = v___y_2023_;
v___y_2150_ = v___y_2024_;
goto v___jp_2146_;
}
else
{
lean_object* v___x_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; lean_object* v___y_2186_; uint8_t v___y_2187_; 
v___x_2183_ = lean_obj_once(&l_Lean_MVarId_induction___lam__1___closed__7, &l_Lean_MVarId_induction___lam__1___closed__7_once, _init_l_Lean_MVarId_induction___lam__1___closed__7);
lean_inc(v_mvarId_2016_);
v___x_2184_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2184_, 0, v_mvarId_2016_);
v___x_2185_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2185_, 0, v___x_2183_);
lean_ctor_set(v___x_2185_, 1, v___x_2184_);
lean_inc(v_cls_2020_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1(v_cls_2020_, v___x_2185_, v___y_2021_, v___y_2022_, v___y_2023_, v___y_2024_);
v___y_2186_ = _res.v0;
v___y_2187_ = _res.v1;
}
if (v___y_2187_ == 0)
{
lean_dec(v___y_2186_);
v___y_2147_ = v___y_2021_;
v___y_2148_ = v___y_2022_;
v___y_2149_ = v___y_2023_;
v___y_2150_ = v___y_2024_;
goto v___jp_2146_;
}
else
{
uint8_t v_tag_2188_; 
lean_dec(v_cls_2020_);
lean_dec_ref(v_givenNames_2019_);
lean_dec(v_recursorName_2018_);
lean_dec(v_majorFVarId_2017_);
lean_dec(v_mvarId_2016_);
lean_dec_ref(v___x_2015_);
v_tag_2188_ = 1;
struct lean_results_1 _res = {v___y_2186_, v_tag_2188_};
return _res;
}
}
}
v___jp_2026_:
{
size_t v_sz_2041_; lean_object* v___x_2042_; lean_object* v___f_2043_; 
v_sz_2041_ = lean_array_size(v___y_2036_);
v___x_2042_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__3(v_sz_2041_, v___y_2034_, v___y_2036_);
v___f_2043_ = lean_alloc_closure((void*)(l_Lean_MVarId_induction___lam__0___boxed), 14, 9);
lean_closure_set(v___f_2043_, 0, v___y_2027_);
lean_closure_set(v___f_2043_, 1, v___y_2028_);
lean_closure_set(v___f_2043_, 2, v___y_2032_);
lean_closure_set(v___f_2043_, 3, v___y_2031_);
lean_closure_set(v___f_2043_, 4, v___x_2042_);
lean_closure_set(v___f_2043_, 5, v_givenNames_2019_);
lean_closure_set(v___f_2043_, 6, v___y_2033_);
lean_closure_set(v___f_2043_, 7, v___y_2030_);
lean_closure_set(v___f_2043_, 8, v___y_2029_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___redArg(v___y_2035_, v___f_2043_, v___y_2037_, v___y_2038_, v___y_2039_, v___y_2040_);
}
v___jp_2046_:
{
size_t v_sz_2054_; size_t v___x_2055_; lean_object* v___x_2056_; lean_object* v___x_2057_; uint8_t v___x_2058_; uint8_t v___x_2059_; lean_object* v___y_2060_; uint8_t v___y_2061_; 
v_sz_2054_ = lean_array_size(v___y_2049_);
v___x_2055_ = ((size_t)0ULL);
lean_inc_ref(v___y_2049_);
v___x_2056_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_induction_spec__1(v_sz_2054_, v___x_2055_, v___y_2049_);
lean_inc(v_majorFVarId_2017_);
v___x_2057_ = lean_array_push(v___x_2056_, v_majorFVarId_2017_);
v___x_2058_ = 1;
v___x_2059_ = 0;
{
struct lean_results_1 _res = l_Lean_MVarId_revert(v_mvarId_2016_, v___x_2057_, v___x_2058_, v___x_2059_, v___y_2050_, v___y_2051_, v___y_2052_, v___y_2053_);
v___y_2060_ = _res.v0;
v___y_2061_ = _res.v1;
}
if (v___y_2061_ == 0)
{
lean_object* v_fst_2062_; lean_object* v_snd_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v___y_2066_; uint8_t v___y_2067_; 
v_fst_2062_ = lean_ctor_get(v___y_2060_, 0);
lean_inc(v_fst_2062_);
v_snd_2063_ = lean_ctor_get(v___y_2060_, 1);
lean_inc(v_snd_2063_);
lean_dec(v___y_2060_);
v___x_2064_ = lean_array_get_size(v___y_2049_);
v___x_2065_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_introNCore(v_snd_2063_, v___x_2064_, v___x_2065_, v___x_2059_, v___x_2058_, v___y_2050_, v___y_2051_, v___y_2052_, v___y_2053_);
v___y_2066_ = _res.v0;
v___y_2067_ = _res.v1;
}
if (v___y_2067_ == 0)
{
lean_object* v_fst_2068_; lean_object* v_snd_2069_; lean_object* v___y_2070_; uint8_t v___y_2071_; 
v_fst_2068_ = lean_ctor_get(v___y_2066_, 0);
lean_inc(v_fst_2068_);
v_snd_2069_ = lean_ctor_get(v___y_2066_, 1);
lean_inc(v_snd_2069_);
lean_dec(v___y_2066_);
{
struct lean_results_1 _res = l_Lean_Meta_intro1Core(v_snd_2069_, v___x_2058_, v___y_2050_, v___y_2051_, v___y_2052_, v___y_2053_);
v___y_2070_ = _res.v0;
v___y_2071_ = _res.v1;
}
if (v___y_2071_ == 0)
{
lean_object* v_fst_2072_; lean_object* v_snd_2073_; lean_object* v___x_2075_; uint8_t v_isShared_2076_; uint8_t v_isSharedCheck_2107_; 
v_fst_2072_ = lean_ctor_get(v___y_2070_, 0);
v_snd_2073_ = lean_ctor_get(v___y_2070_, 1);
v_isSharedCheck_2107_ = !lean_is_exclusive(v___y_2070_);
if (v_isSharedCheck_2107_ == 0)
{
v___x_2075_ = v___y_2070_;
v_isShared_2076_ = v_isSharedCheck_2107_;
goto v_resetjp_2074_;
}
else
{
lean_inc(v_snd_2073_);
lean_inc(v_fst_2072_);
lean_dec(v___y_2070_);
v___x_2075_ = lean_box(0);
v_isShared_2076_ = v_isSharedCheck_2107_;
goto v_resetjp_2074_;
}
v_resetjp_2074_:
{
lean_object* v___x_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; lean_object* v___x_2080_; lean_object* v___x_2082_; 
v___x_2077_ = lean_box(0);
lean_inc(v_fst_2072_);
v___x_2078_ = l_Lean_mkFVar(v_fst_2072_);
lean_inc_ref(v___x_2078_);
v___x_2079_ = l_Lean_Meta_FVarSubst_insert(v___x_2077_, v_majorFVarId_2017_, v___x_2078_);
v___x_2080_ = lean_unsigned_to_nat(0u);
if (v_isShared_2076_ == 0)
{
lean_ctor_set(v___x_2075_, 1, v___x_2080_);
lean_ctor_set(v___x_2075_, 0, v___x_2079_);
v___x_2082_ = v___x_2075_;
goto v_reusejp_2081_;
}
else
{
lean_object* v_reuseFailAlloc_2106_; 
v_reuseFailAlloc_2106_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2106_, 0, v___x_2079_);
lean_ctor_set(v_reuseFailAlloc_2106_, 1, v___x_2080_);
v___x_2082_ = v_reuseFailAlloc_2106_;
goto v_reusejp_2081_;
}
v_reusejp_2081_:
{
lean_object* v___x_2083_; lean_object* v_toCold_2084_; lean_object* v_options_2085_; uint8_t v_hasTrace_2086_; 
v___x_2083_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_induction_spec__2(v_fst_2068_, v___y_2049_, v_sz_2054_, v___x_2055_, v___x_2082_);
lean_dec_ref(v___y_2049_);
v_toCold_2084_ = lean_ctor_get(v___y_2052_, 0);
v_options_2085_ = lean_ctor_get(v_toCold_2084_, 2);
v_hasTrace_2086_ = lean_ctor_get_uint8(v_options_2085_, sizeof(void*)*1);
if (v_hasTrace_2086_ == 0)
{
lean_object* v_fst_2087_; 
lean_dec(v_cls_2020_);
v_fst_2087_ = lean_ctor_get(v___x_2083_, 0);
lean_inc(v_fst_2087_);
lean_dec_ref(v___x_2083_);
lean_inc(v_snd_2073_);
v___y_2027_ = v_snd_2073_;
v___y_2028_ = v___y_2047_;
v___y_2029_ = v_fst_2087_;
v___y_2030_ = v___x_2078_;
v___y_2031_ = v___y_2048_;
v___y_2032_ = v_fst_2072_;
v___y_2033_ = v_fst_2062_;
v___y_2034_ = v___x_2055_;
v___y_2035_ = v_snd_2073_;
v___y_2036_ = v_fst_2068_;
v___y_2037_ = v___y_2050_;
v___y_2038_ = v___y_2051_;
v___y_2039_ = v___y_2052_;
v___y_2040_ = v___y_2053_;
goto v___jp_2026_;
}
else
{
lean_object* v_fst_2088_; lean_object* v___x_2090_; uint8_t v_isShared_2091_; uint8_t v_isSharedCheck_2104_; 
v_fst_2088_ = lean_ctor_get(v___x_2083_, 0);
v_isSharedCheck_2104_ = !lean_is_exclusive(v___x_2083_);
if (v_isSharedCheck_2104_ == 0)
{
lean_object* v_unused_2105_; 
v_unused_2105_ = lean_ctor_get(v___x_2083_, 1);
lean_dec(v_unused_2105_);
v___x_2090_ = v___x_2083_;
v_isShared_2091_ = v_isSharedCheck_2104_;
goto v_resetjp_2089_;
}
else
{
lean_inc(v_fst_2088_);
lean_dec(v___x_2083_);
v___x_2090_ = lean_box(0);
v_isShared_2091_ = v_isSharedCheck_2104_;
goto v_resetjp_2089_;
}
v_resetjp_2089_:
{
lean_object* v_inheritedTraceOptions_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; uint8_t v___x_2095_; 
v_inheritedTraceOptions_2092_ = lean_ctor_get(v_toCold_2084_, 11);
v___x_2093_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__4));
lean_inc(v_cls_2020_);
v___x_2094_ = l_Lean_Name_append(v___x_2093_, v_cls_2020_);
v___x_2095_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2092_, v_options_2085_, v___x_2094_);
lean_dec(v___x_2094_);
if (v___x_2095_ == 0)
{
lean_del_object(v___x_2090_);
lean_dec(v_cls_2020_);
lean_inc(v_snd_2073_);
v___y_2027_ = v_snd_2073_;
v___y_2028_ = v___y_2047_;
v___y_2029_ = v_fst_2088_;
v___y_2030_ = v___x_2078_;
v___y_2031_ = v___y_2048_;
v___y_2032_ = v_fst_2072_;
v___y_2033_ = v_fst_2062_;
v___y_2034_ = v___x_2055_;
v___y_2035_ = v_snd_2073_;
v___y_2036_ = v_fst_2068_;
v___y_2037_ = v___y_2050_;
v___y_2038_ = v___y_2051_;
v___y_2039_ = v___y_2052_;
v___y_2040_ = v___y_2053_;
goto v___jp_2026_;
}
else
{
lean_object* v___x_2096_; lean_object* v___x_2097_; lean_object* v___x_2099_; 
v___x_2096_ = lean_obj_once(&l_Lean_MVarId_induction___lam__1___closed__1, &l_Lean_MVarId_induction___lam__1___closed__1_once, _init_l_Lean_MVarId_induction___lam__1___closed__1);
lean_inc(v_snd_2073_);
v___x_2097_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2097_, 0, v_snd_2073_);
if (v_isShared_2091_ == 0)
{
lean_ctor_set_tag(v___x_2090_, 8);
lean_ctor_set(v___x_2090_, 1, v___x_2097_);
lean_ctor_set(v___x_2090_, 0, v___x_2096_);
v___x_2099_ = v___x_2090_;
goto v_reusejp_2098_;
}
else
{
lean_object* v_reuseFailAlloc_2103_; 
v_reuseFailAlloc_2103_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2103_, 0, v___x_2096_);
lean_ctor_set(v_reuseFailAlloc_2103_, 1, v___x_2097_);
v___x_2099_ = v_reuseFailAlloc_2103_;
goto v_reusejp_2098_;
}
v_reusejp_2098_:
{
lean_object* v___y_2100_; uint8_t v___y_2101_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1(v_cls_2020_, v___x_2099_, v___y_2050_, v___y_2051_, v___y_2052_, v___y_2053_);
v___y_2100_ = _res.v0;
v___y_2101_ = _res.v1;
}
if (v___y_2101_ == 0)
{
lean_dec(v___y_2100_);
lean_inc(v_snd_2073_);
v___y_2027_ = v_snd_2073_;
v___y_2028_ = v___y_2047_;
v___y_2029_ = v_fst_2088_;
v___y_2030_ = v___x_2078_;
v___y_2031_ = v___y_2048_;
v___y_2032_ = v_fst_2072_;
v___y_2033_ = v_fst_2062_;
v___y_2034_ = v___x_2055_;
v___y_2035_ = v_snd_2073_;
v___y_2036_ = v_fst_2068_;
v___y_2037_ = v___y_2050_;
v___y_2038_ = v___y_2051_;
v___y_2039_ = v___y_2052_;
v___y_2040_ = v___y_2053_;
goto v___jp_2026_;
}
else
{
uint8_t v_tag_2102_; 
lean_dec(v_fst_2088_);
lean_dec_ref(v___x_2078_);
lean_dec(v_snd_2073_);
lean_dec(v_fst_2072_);
lean_dec(v_fst_2068_);
lean_dec(v_fst_2062_);
lean_dec_ref(v___y_2048_);
lean_dec(v___y_2047_);
lean_dec_ref(v_givenNames_2019_);
v_tag_2102_ = 1;
struct lean_results_1 _res = {v___y_2100_, v_tag_2102_};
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
uint8_t v_tag_2108_; 
lean_dec(v_fst_2068_);
lean_dec(v_fst_2062_);
lean_dec_ref(v___y_2049_);
lean_dec_ref(v___y_2048_);
lean_dec(v___y_2047_);
lean_dec(v_cls_2020_);
lean_dec_ref(v_givenNames_2019_);
lean_dec(v_majorFVarId_2017_);
v_tag_2108_ = 1;
struct lean_results_1 _res = {v___y_2070_, v_tag_2108_};
return _res;
}
}
else
{
uint8_t v_tag_2109_; 
lean_dec(v_fst_2062_);
lean_dec_ref(v___y_2049_);
lean_dec_ref(v___y_2048_);
lean_dec(v___y_2047_);
lean_dec(v_cls_2020_);
lean_dec_ref(v_givenNames_2019_);
lean_dec(v_majorFVarId_2017_);
v_tag_2109_ = 1;
struct lean_results_1 _res = {v___y_2066_, v_tag_2109_};
return _res;
}
}
else
{
uint8_t v_tag_2110_; 
lean_dec_ref(v___y_2049_);
lean_dec_ref(v___y_2048_);
lean_dec(v___y_2047_);
lean_dec(v_cls_2020_);
lean_dec_ref(v_givenNames_2019_);
lean_dec(v_majorFVarId_2017_);
v_tag_2110_ = 1;
struct lean_results_1 _res = {v___y_2060_, v_tag_2110_};
return _res;
}
}
v___jp_2111_:
{
lean_object* v___y_2124_; uint8_t v___y_2125_; 
lean_inc_ref(v___y_2118_);
lean_inc(v_mvarId_2016_);
{
struct lean_results_1 _res = l_List_forM___at___00Lean_MVarId_induction_spec__0(v_majorTypeArgs_2119_, v_mvarId_2016_, v___y_2118_, v___y_2115_, v___y_2120_, v___y_2121_, v___y_2122_, v___y_2123_);
v___y_2124_ = _res.v0;
v___y_2125_ = _res.v1;
}
lean_dec_ref(v_majorTypeArgs_2119_);
if (v___y_2125_ == 0)
{
lean_object* v___y_2126_; uint8_t v___y_2127_; 
lean_dec(v___y_2124_);
lean_inc(v___y_2117_);
lean_inc(v_mvarId_2016_);
{
struct lean_results_1 _res = l_Lean_Meta_getMajorTypeIndices(v_mvarId_2016_, v___y_2117_, v___y_2116_, v___y_2118_, v___y_2120_, v___y_2121_, v___y_2122_, v___y_2123_);
v___y_2126_ = _res.v0;
v___y_2127_ = _res.v1;
}
if (v___y_2127_ == 0)
{
lean_object* v___y_2128_; uint8_t v___y_2129_; 
lean_inc(v_mvarId_2016_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_2016_, v___y_2120_, v___y_2121_, v___y_2122_, v___y_2123_);
v___y_2128_ = _res.v0;
v___y_2129_ = _res.v1;
}
if (v___y_2129_ == 0)
{
if (v___y_2113_ == 0)
{
lean_object* v___y_2130_; uint8_t v___y_2131_; uint8_t v___x_2132_; 
lean_inc(v_majorFVarId_2017_);
{
struct lean_results_1 _res = l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2___redArg(v___y_2128_, v_majorFVarId_2017_, v___y_2121_);
v___y_2130_ = _res.v0;
v___y_2131_ = _res.v1;
}
v___x_2132_ = lean_unbox(v___y_2130_);
lean_dec(v___y_2130_);
if (v___x_2132_ == 0)
{
lean_dec(v___y_2117_);
lean_dec(v_recursorName_2018_);
v___y_2047_ = v___y_2112_;
v___y_2048_ = v___y_2114_;
v___y_2049_ = v___y_2126_;
v___y_2050_ = v___y_2120_;
v___y_2051_ = v___y_2121_;
v___y_2052_ = v___y_2122_;
v___y_2053_ = v___y_2123_;
goto v___jp_2046_;
}
else
{
lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; lean_object* v___x_2137_; lean_object* v___x_2138_; lean_object* v___x_2139_; lean_object* v___y_2140_; uint8_t v___y_2141_; 
lean_inc(v_mvarId_2016_);
v___x_2133_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2133_, 0, v_mvarId_2016_);
v___x_2134_ = lean_obj_once(&l_Lean_MVarId_induction___lam__1___closed__3, &l_Lean_MVarId_induction___lam__1___closed__3_once, _init_l_Lean_MVarId_induction___lam__1___closed__3);
v___x_2135_ = l_Lean_MessageData_ofName(v_recursorName_2018_);
v___x_2136_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2136_, 0, v___x_2134_);
lean_ctor_set(v___x_2136_, 1, v___x_2135_);
v___x_2137_ = lean_obj_once(&l_Lean_MVarId_induction___lam__1___closed__5, &l_Lean_MVarId_induction___lam__1___closed__5_once, _init_l_Lean_MVarId_induction___lam__1___closed__5);
v___x_2138_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2138_, 0, v___x_2136_);
lean_ctor_set(v___x_2138_, 1, v___x_2137_);
v___x_2139_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2139_, 0, v___x_2138_);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___y_2117_, v___x_2133_, v___x_2139_, v___y_2120_, v___y_2121_, v___y_2122_, v___y_2123_);
v___y_2140_ = _res.v0;
v___y_2141_ = _res.v1;
}
lean_dec_ref_known(v___x_2139_, 1);
if (v___y_2141_ == 0)
{
lean_dec(v___y_2140_);
v___y_2047_ = v___y_2112_;
v___y_2048_ = v___y_2114_;
v___y_2049_ = v___y_2126_;
v___y_2050_ = v___y_2120_;
v___y_2051_ = v___y_2121_;
v___y_2052_ = v___y_2122_;
v___y_2053_ = v___y_2123_;
goto v___jp_2046_;
}
else
{
uint8_t v_tag_2142_; 
lean_dec(v___y_2126_);
lean_dec_ref(v___y_2114_);
lean_dec(v___y_2112_);
lean_dec(v_cls_2020_);
lean_dec_ref(v_givenNames_2019_);
lean_dec(v_majorFVarId_2017_);
lean_dec(v_mvarId_2016_);
v_tag_2142_ = 1;
struct lean_results_1 _res = {v___y_2140_, v_tag_2142_};
return _res;
}
}
}
else
{
lean_dec(v___y_2128_);
lean_dec(v___y_2117_);
lean_dec(v_recursorName_2018_);
v___y_2047_ = v___y_2112_;
v___y_2048_ = v___y_2114_;
v___y_2049_ = v___y_2126_;
v___y_2050_ = v___y_2120_;
v___y_2051_ = v___y_2121_;
v___y_2052_ = v___y_2122_;
v___y_2053_ = v___y_2123_;
goto v___jp_2046_;
}
}
else
{
uint8_t v_tag_2143_; 
lean_dec(v___y_2126_);
lean_dec(v___y_2117_);
lean_dec_ref(v___y_2114_);
lean_dec(v___y_2112_);
lean_dec(v_cls_2020_);
lean_dec_ref(v_givenNames_2019_);
lean_dec(v_recursorName_2018_);
lean_dec(v_majorFVarId_2017_);
lean_dec(v_mvarId_2016_);
v_tag_2143_ = 1;
struct lean_results_1 _res = {v___y_2128_, v_tag_2143_};
return _res;
}
}
else
{
uint8_t v_tag_2144_; 
lean_dec(v___y_2117_);
lean_dec_ref(v___y_2114_);
lean_dec(v___y_2112_);
lean_dec(v_cls_2020_);
lean_dec_ref(v_givenNames_2019_);
lean_dec(v_recursorName_2018_);
lean_dec(v_majorFVarId_2017_);
lean_dec(v_mvarId_2016_);
v_tag_2144_ = 1;
struct lean_results_1 _res = {v___y_2126_, v_tag_2144_};
return _res;
}
}
else
{
uint8_t v_tag_2145_; 
lean_dec_ref(v___y_2118_);
lean_dec(v___y_2117_);
lean_dec_ref(v___y_2116_);
lean_dec_ref(v___y_2114_);
lean_dec(v___y_2112_);
lean_dec(v_cls_2020_);
lean_dec_ref(v_givenNames_2019_);
lean_dec(v_recursorName_2018_);
lean_dec(v_majorFVarId_2017_);
lean_dec(v_mvarId_2016_);
v_tag_2145_ = 1;
struct lean_results_1 _res = {v___y_2124_, v_tag_2145_};
return _res;
}
}
v___jp_2146_:
{
lean_object* v___x_2151_; lean_object* v___y_2152_; uint8_t v___y_2153_; 
v___x_2151_ = l_Lean_Name_mkStr1(v___x_2015_);
lean_inc(v___x_2151_);
lean_inc(v_mvarId_2016_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_2016_, v___x_2151_, v___y_2147_, v___y_2148_, v___y_2149_, v___y_2150_);
v___y_2152_ = _res.v0;
v___y_2153_ = _res.v1;
}
if (v___y_2153_ == 0)
{
lean_object* v___y_2154_; uint8_t v___y_2155_; 
lean_dec(v___y_2152_);
lean_inc(v_majorFVarId_2017_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_majorFVarId_2017_, v___y_2147_, v___y_2149_, v___y_2150_);
v___y_2154_ = _res.v0;
v___y_2155_ = _res.v1;
}
if (v___y_2155_ == 0)
{
lean_object* v___x_2156_; lean_object* v___y_2157_; uint8_t v___y_2158_; 
v___x_2156_ = lean_box(0);
lean_inc(v_recursorName_2018_);
{
struct lean_results_1 _res = l_Lean_Meta_mkRecursorInfo(v_recursorName_2018_, v___x_2156_, v___y_2147_, v___y_2148_, v___y_2149_, v___y_2150_);
v___y_2157_ = _res.v0;
v___y_2158_ = _res.v1;
}
if (v___y_2158_ == 0)
{
lean_object* v_typeName_2159_; uint8_t v_depElim_2160_; lean_object* v_paramsPos_2161_; lean_object* v___x_2162_; lean_object* v___y_2163_; uint8_t v___y_2164_; 
v_typeName_2159_ = lean_ctor_get(v___y_2157_, 1);
v_depElim_2160_ = lean_ctor_get_uint8(v___y_2157_, sizeof(void*)*8);
v_paramsPos_2161_ = lean_ctor_get(v___y_2157_, 5);
lean_inc(v_paramsPos_2161_);
v___x_2162_ = l_Lean_LocalDecl_type(v___y_2154_);
lean_dec(v___y_2154_);
lean_inc_ref(v___x_2162_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfUntil(v___x_2162_, v_typeName_2159_, v___y_2147_, v___y_2148_, v___y_2149_, v___y_2150_);
v___y_2163_ = _res.v0;
v___y_2164_ = _res.v1;
}
if (v___y_2164_ == 0)
{
if (lean_obj_tag(v___y_2163_) == 1)
{
lean_object* v_val_2165_; uint8_t v___x_2166_; 
lean_dec_ref(v___x_2162_);
v_val_2165_ = lean_ctor_get(v___y_2163_, 0);
lean_inc(v_val_2165_);
lean_dec_ref_known(v___y_2163_, 1);
v___x_2166_ = l_Lean_Expr_isApp(v_val_2165_);
if (v___x_2166_ == 0)
{
lean_object* v___x_2167_; 
v___x_2167_ = ((lean_object*)(l_Lean_Meta_instInhabitedInductionSubgoal_default___closed__0));
lean_inc(v___y_2157_);
lean_inc(v___x_2151_);
v___y_2112_ = v___x_2151_;
v___y_2113_ = v_depElim_2160_;
v___y_2114_ = v___y_2157_;
v___y_2115_ = v_paramsPos_2161_;
v___y_2116_ = v___y_2157_;
v___y_2117_ = v___x_2151_;
v___y_2118_ = v_val_2165_;
v_majorTypeArgs_2119_ = v___x_2167_;
v___y_2120_ = v___y_2147_;
v___y_2121_ = v___y_2148_;
v___y_2122_ = v___y_2149_;
v___y_2123_ = v___y_2150_;
goto v___jp_2111_;
}
else
{
lean_object* v___x_2168_; lean_object* v___x_2169_; 
v___x_2168_ = l_Lean_Expr_getAppNumArgs(v_val_2165_);
v___x_2169_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2168_, v_val_2165_);
lean_dec(v___x_2168_);
lean_inc(v___y_2157_);
lean_inc(v___x_2151_);
v___y_2112_ = v___x_2151_;
v___y_2113_ = v_depElim_2160_;
v___y_2114_ = v___y_2157_;
v___y_2115_ = v_paramsPos_2161_;
v___y_2116_ = v___y_2157_;
v___y_2117_ = v___x_2151_;
v___y_2118_ = v_val_2165_;
v_majorTypeArgs_2119_ = v___x_2169_;
v___y_2120_ = v___y_2147_;
v___y_2121_ = v___y_2148_;
v___y_2122_ = v___y_2149_;
v___y_2123_ = v___y_2150_;
goto v___jp_2111_;
}
}
else
{
lean_dec(v___y_2163_);
lean_dec(v_paramsPos_2161_);
lean_dec(v___y_2157_);
lean_dec(v_cls_2020_);
lean_dec_ref(v_givenNames_2019_);
lean_dec(v_recursorName_2018_);
lean_dec(v_majorFVarId_2017_);
return l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg(v___x_2151_, v_mvarId_2016_, v___x_2162_, v___y_2147_, v___y_2148_, v___y_2149_, v___y_2150_);
}
}
else
{
uint8_t v_tag_2172_; 
lean_dec_ref(v___x_2162_);
lean_dec(v_paramsPos_2161_);
lean_dec(v___y_2157_);
lean_dec(v___x_2151_);
lean_dec(v_cls_2020_);
lean_dec_ref(v_givenNames_2019_);
lean_dec(v_recursorName_2018_);
lean_dec(v_majorFVarId_2017_);
lean_dec(v_mvarId_2016_);
v_tag_2172_ = 1;
struct lean_results_1 _res = {v___y_2163_, v_tag_2172_};
return _res;
}
}
else
{
uint8_t v_tag_2173_; 
lean_dec(v___y_2154_);
lean_dec(v___x_2151_);
lean_dec(v_cls_2020_);
lean_dec_ref(v_givenNames_2019_);
lean_dec(v_recursorName_2018_);
lean_dec(v_majorFVarId_2017_);
lean_dec(v_mvarId_2016_);
v_tag_2173_ = 1;
struct lean_results_1 _res = {v___y_2157_, v_tag_2173_};
return _res;
}
}
else
{
uint8_t v_tag_2174_; 
lean_dec(v___x_2151_);
lean_dec(v_cls_2020_);
lean_dec_ref(v_givenNames_2019_);
lean_dec(v_recursorName_2018_);
lean_dec(v_majorFVarId_2017_);
lean_dec(v_mvarId_2016_);
v_tag_2174_ = 1;
struct lean_results_1 _res = {v___y_2154_, v_tag_2174_};
return _res;
}
}
else
{
uint8_t v_tag_2175_; 
lean_dec(v___x_2151_);
lean_dec(v_cls_2020_);
lean_dec_ref(v_givenNames_2019_);
lean_dec(v_recursorName_2018_);
lean_dec(v_majorFVarId_2017_);
lean_dec(v_mvarId_2016_);
v_tag_2175_ = 1;
struct lean_results_1 _res = {v___y_2152_, v_tag_2175_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_induction___lam__1___boxed(lean_object* v___x_2189_, lean_object* v_mvarId_2190_, lean_object* v_majorFVarId_2191_, lean_object* v_recursorName_2192_, lean_object* v_givenNames_2193_, lean_object* v_cls_2194_, lean_object* v___y_2195_, lean_object* v___y_2196_, lean_object* v___y_2197_, lean_object* v___y_2198_, lean_object* v___y_2199_){
_start:
{
lean_object* v_res_2200_; 
{
struct lean_results_1 _res = l_Lean_MVarId_induction___lam__1(v___x_2189_, v_mvarId_2190_, v_majorFVarId_2191_, v_recursorName_2192_, v_givenNames_2193_, v_cls_2194_, v___y_2195_, v___y_2196_, v___y_2197_, v___y_2198_);
v_res_2200_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2200_, 0, _res.v0);
}
lean_dec(v___y_2198_);
lean_dec_ref(v___y_2197_);
lean_dec(v___y_2196_);
lean_dec_ref(v___y_2195_);
return v_res_2200_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_induction(lean_object* v_mvarId_2201_, lean_object* v_majorFVarId_2202_, lean_object* v_recursorName_2203_, lean_object* v_givenNames_2204_, lean_object* v_a_2205_, lean_object* v_a_2206_, lean_object* v_a_2207_, lean_object* v_a_2208_){
_start:
{
lean_object* v___x_2210_; lean_object* v_cls_2211_; lean_object* v___f_2212_; 
v___x_2210_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__0));
v_cls_2211_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__2));
lean_inc(v_mvarId_2201_);
v___f_2212_ = lean_alloc_closure((void*)(l_Lean_MVarId_induction___lam__1___boxed), 11, 6);
lean_closure_set(v___f_2212_, 0, v___x_2210_);
lean_closure_set(v___f_2212_, 1, v_mvarId_2201_);
lean_closure_set(v___f_2212_, 2, v_majorFVarId_2202_);
lean_closure_set(v___f_2212_, 3, v_recursorName_2203_);
lean_closure_set(v___f_2212_, 4, v_givenNames_2204_);
lean_closure_set(v___f_2212_, 5, v_cls_2211_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___redArg(v_mvarId_2201_, v___f_2212_, v_a_2205_, v_a_2206_, v_a_2207_, v_a_2208_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_induction___boxed(lean_object* v_mvarId_2215_, lean_object* v_majorFVarId_2216_, lean_object* v_recursorName_2217_, lean_object* v_givenNames_2218_, lean_object* v_a_2219_, lean_object* v_a_2220_, lean_object* v_a_2221_, lean_object* v_a_2222_, lean_object* v_a_2223_){
_start:
{
lean_object* v_res_2224_; 
{
struct lean_results_1 _res = l_Lean_MVarId_induction(v_mvarId_2215_, v_majorFVarId_2216_, v_recursorName_2217_, v_givenNames_2218_, v_a_2219_, v_a_2220_, v_a_2221_, v_a_2222_);
v_res_2224_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2224_, 0, _res.v0);
}
lean_dec(v_a_2222_);
lean_dec_ref(v_a_2221_);
lean_dec(v_a_2220_);
lean_dec_ref(v_a_2219_);
return v_res_2224_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; 
v___x_2272_ = lean_unsigned_to_nat(2221195325u);
v___x_2273_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_));
v___x_2274_ = l_Lean_Name_num___override(v___x_2273_, v___x_2272_);
return v___x_2274_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2276_; lean_object* v___x_2277_; lean_object* v___x_2278_; 
v___x_2276_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_));
v___x_2277_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_);
v___x_2278_ = l_Lean_Name_str___override(v___x_2277_, v___x_2276_);
return v___x_2278_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; 
v___x_2280_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_));
v___x_2281_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_);
v___x_2282_ = l_Lean_Name_str___override(v___x_2281_, v___x_2280_);
return v___x_2282_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; 
v___x_2283_ = lean_unsigned_to_nat(2u);
v___x_2284_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_);
v___x_2285_ = l_Lean_Name_num___override(v___x_2284_, v___x_2283_);
return v___x_2285_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2287_; uint8_t v___x_2288_; lean_object* v___x_2289_; 
v___x_2287_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__2));
v___x_2288_ = 0;
v___x_2289_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_);
return l_Lean_registerTraceClass(v___x_2287_, v___x_2288_, v___x_2289_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2____boxed(lean_object* v_a_2292_){
_start:
{
lean_object* v_res_2293_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_();
v_res_2293_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2293_, 0, _res.v0);
}
return v_res_2293_;
}
}
lean_object* runtime_initialize_Lean_Meta_RecursorInfo(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_SynthInstance(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Revert(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Intro(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_FVarSubst(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_WHNF(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Induction(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_RecursorInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Revert(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Intro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_FVarSubst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Induction(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_RecursorInfo(uint8_t builtin);
lean_object* initialize_Lean_Meta_SynthInstance(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Revert(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Intro(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_FVarSubst(uint8_t builtin);
lean_object* initialize_Lean_Meta_WHNF(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Induction(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_RecursorInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Revert(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Intro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_FVarSubst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Induction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Induction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Induction(builtin);
}
#ifdef __cplusplus
}
#endif
