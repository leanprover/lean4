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
lean_object* l_Lean_Meta_throwTacticEx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_whnfForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_synthInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Expr_abstractM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_normalizeLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
uint8_t l_Lean_Level_isZero(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_Meta_mkTacticExMsg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Lean_Meta_whnfUntil(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_introNCore(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_FVarSubst_insert(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* l_Lean_MVarId_tryClear(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
uint8_t l_Lean_BinderInfo_isInstImplicit(uint8_t);
lean_object* l_Lean_Meta_synthInstance_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_RecursorInfo_firstIndexPos(lean_object*);
lean_object* l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_eraseMacroScopes(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_revert(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_intro1Core(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_MVarId_checkNotAssigned(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkRecursorInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTargetArity(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "induction"};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__0_value),LEAN_SCALAR_PTR_LITERAL(78, 130, 81, 169, 97, 77, 195, 126)}};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "failed to generate type class instance parameter"};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__2_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__4;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__5;
static const lean_string_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "ill-formed recursor"};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__6_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__7_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__8;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_instInhabitedInductionSubgoal_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_instInhabitedInductionSubgoal_default___closed__0 = (const lean_object*)&l_Lean_Meta_instInhabitedInductionSubgoal_default___closed__0_value;
static const lean_ctor_object l_Lean_Meta_instInhabitedInductionSubgoal_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_instInhabitedInductionSubgoal_default___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_instInhabitedInductionSubgoal_default___closed__1 = (const lean_object*)&l_Lean_Meta_instInhabitedInductionSubgoal_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_instInhabitedInductionSubgoal_default = (const lean_object*)&l_Lean_Meta_instInhabitedInductionSubgoal_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_instInhabitedInductionSubgoal = (const lean_object*)&l_Lean_Meta_instInhabitedInductionSubgoal_default___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTypeBody(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTypeBody___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_instInhabitedAltVarNames_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_instInhabitedAltVarNames_default___closed__0 = (const lean_object*)&l_Lean_Meta_instInhabitedAltVarNames_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_instInhabitedAltVarNames_default = (const lean_object*)&l_Lean_Meta_instInhabitedAltVarNames_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_instInhabitedAltVarNames = (const lean_object*)&l_Lean_Meta_instInhabitedAltVarNames_default___closed__0_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__4___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__4___closed__0_value;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "unexpected major premise type"};
static const lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMajorTypeIndices(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMajorTypeIndices___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Meta_mkRecursorAppPrefix_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static lean_once_cell_t l_Lean_Meta_mkRecursorAppPrefix___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkRecursorAppPrefix___closed__13;
static lean_once_cell_t l_Lean_Meta_mkRecursorAppPrefix___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkRecursorAppPrefix___closed__14;
LEAN_EXPORT lean_object* l_Lean_Meta_mkRecursorAppPrefix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkRecursorAppPrefix___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_induction___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_induction___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_induction_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_induction_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_induction_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_induction_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_MVarId_induction_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_MVarId_induction___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_induction___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_induction(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_();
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
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__4(void){
_start:
{
lean_object* v___x_19_; lean_object* v___x_20_; 
v___x_19_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__3));
v___x_20_ = l_Lean_MessageData_ofFormat(v___x_19_);
return v___x_20_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__5(void){
_start:
{
lean_object* v___x_21_; lean_object* v___x_22_; 
v___x_21_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__4, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__4_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__4);
v___x_22_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_22_, 0, v___x_21_);
return v___x_22_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__8(void){
_start:
{
lean_object* v___x_26_; lean_object* v___x_27_; 
v___x_26_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__7));
v___x_27_ = l_Lean_MessageData_ofFormat(v___x_26_);
return v___x_27_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9(void){
_start:
{
lean_object* v___x_28_; lean_object* v___x_29_; 
v___x_28_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__8, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__8_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__8);
v___x_29_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_29_, 0, v___x_28_);
return v___x_29_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams(lean_object* v_mvarId_30_, lean_object* v_majorTypeArgs_31_, lean_object* v_x_32_, lean_object* v_x_33_, lean_object* v_a_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_){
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
lean_object* v_val_78_; lean_object* v___x_80_; uint8_t v_isShared_81_; uint8_t v_isSharedCheck_93_; 
v_val_78_ = lean_ctor_get(v_head_40_, 0);
v_isSharedCheck_93_ = !lean_is_exclusive(v_head_40_);
if (v_isSharedCheck_93_ == 0)
{
v___x_80_ = v_head_40_;
v_isShared_81_ = v_isSharedCheck_93_;
goto v_resetjp_79_;
}
else
{
lean_inc(v_val_78_);
lean_dec(v_head_40_);
v___x_80_ = lean_box(0);
v_isShared_81_ = v_isSharedCheck_93_;
goto v_resetjp_79_;
}
v_resetjp_79_:
{
lean_object* v___x_82_; uint8_t v___x_83_; 
v___x_82_ = lean_array_get_size(v_majorTypeArgs_31_);
v___x_83_ = lean_nat_dec_lt(v_val_78_, v___x_82_);
if (v___x_83_ == 0)
{
lean_object* v___x_84_; lean_object* v___x_86_; 
lean_dec(v_val_78_);
lean_dec(v_tail_41_);
lean_dec_ref(v_x_33_);
v___x_84_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__1));
if (v_isShared_81_ == 0)
{
lean_ctor_set(v___x_80_, 0, v_mvarId_30_);
v___x_86_ = v___x_80_;
goto v_reusejp_85_;
}
else
{
lean_object* v_reuseFailAlloc_89_; 
v_reuseFailAlloc_89_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_89_, 0, v_mvarId_30_);
v___x_86_ = v_reuseFailAlloc_89_;
goto v_reusejp_85_;
}
v_reusejp_85_:
{
lean_object* v___x_87_; lean_object* v___x_88_; 
v___x_87_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9);
v___x_88_ = l_Lean_Meta_throwTacticEx___redArg(v___x_84_, v___x_86_, v___x_87_, v_a_34_, v_a_35_, v_a_36_, v_a_37_);
return v___x_88_;
}
}
else
{
lean_object* v___x_90_; lean_object* v___x_91_; 
lean_del_object(v___x_80_);
v___x_90_ = lean_array_fget_borrowed(v_majorTypeArgs_31_, v_val_78_);
lean_dec(v_val_78_);
lean_inc(v___x_90_);
v___x_91_ = l_Lean_Expr_app___override(v_x_33_, v___x_90_);
v_x_32_ = v_tail_41_;
v_x_33_ = v___x_91_;
goto _start;
}
}
}
else
{
lean_object* v___x_46_; 
lean_inc_ref(v_x_33_);
v___x_46_ = lean_infer_type(v_x_33_, v_a_34_, v_a_35_, v_a_36_, v_a_37_);
if (lean_ptr_tag(v___x_46_) == 0)
{
lean_object* v_a_47_; lean_object* v___x_48_; 
v_a_47_ = lean_ctor_get(v___x_46_, 0);
lean_inc(v_a_47_);
lean_dec_ref_known(v___x_46_, 1);
v___x_48_ = l_Lean_Meta_whnfForall(v_a_47_, v_a_34_, v_a_35_, v_a_36_, v_a_37_);
if (lean_ptr_tag(v___x_48_) == 0)
{
lean_object* v_a_49_; lean_object* v___x_51_; uint8_t v_isShared_52_; uint8_t v_isSharedCheck_77_; 
v_a_49_ = lean_ctor_get(v___x_48_, 0);
v_isSharedCheck_77_ = !lean_is_exclusive(v___x_48_);
if (v_isSharedCheck_77_ == 0)
{
v___x_51_ = v___x_48_;
v_isShared_52_ = v_isSharedCheck_77_;
goto v_resetjp_50_;
}
else
{
lean_inc(v_a_49_);
lean_dec(v___x_48_);
v___x_51_ = lean_box(0);
v_isShared_52_ = v_isSharedCheck_77_;
goto v_resetjp_50_;
}
v_resetjp_50_:
{
if (lean_obj_tag(v_a_49_) == 7)
{
lean_object* v_binderType_53_; lean_object* v___x_54_; 
lean_del_object(v___x_51_);
v_binderType_53_ = lean_ctor_get(v_a_49_, 1);
lean_inc_ref(v_binderType_53_);
lean_dec_ref_known(v_a_49_, 3);
v___x_54_ = l_Lean_Meta_synthInstance(v_binderType_53_, v_head_40_, v_a_34_, v_a_35_, v_a_36_, v_a_37_);
if (lean_ptr_tag(v___x_54_) == 0)
{
lean_object* v_a_55_; 
v_a_55_ = lean_ctor_get(v___x_54_, 0);
lean_inc(v_a_55_);
lean_dec_ref_known(v___x_54_, 1);
v_a_43_ = v_a_55_;
goto v___jp_42_;
}
else
{
lean_object* v_a_56_; uint8_t v___x_57_; 
v_a_56_ = lean_ctor_get(v___x_54_, 0);
v___x_57_ = l_Lean_Exception_isInterrupt(v_a_56_);
if (v___x_57_ == 0)
{
uint8_t v___x_58_; 
lean_inc(v_a_56_);
v___x_58_ = l_Lean_Exception_isRuntime(v_a_56_);
if (v___x_58_ == 0)
{
lean_object* v___x_60_; uint8_t v_isShared_61_; uint8_t v_isSharedCheck_69_; 
v_isSharedCheck_69_ = !lean_is_exclusive(v___x_54_);
if (v_isSharedCheck_69_ == 0)
{
lean_object* v_unused_70_; 
v_unused_70_ = lean_ctor_get(v___x_54_, 0);
lean_dec(v_unused_70_);
v___x_60_ = v___x_54_;
v_isShared_61_ = v_isSharedCheck_69_;
goto v_resetjp_59_;
}
else
{
lean_dec(v___x_54_);
v___x_60_ = lean_box(0);
v_isShared_61_ = v_isSharedCheck_69_;
goto v_resetjp_59_;
}
v_resetjp_59_:
{
lean_object* v___x_62_; lean_object* v___x_64_; 
v___x_62_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__1));
lean_inc(v_mvarId_30_);
if (v_isShared_61_ == 0)
{
lean_ctor_set(v___x_60_, 0, v_mvarId_30_);
v___x_64_ = v___x_60_;
goto v_reusejp_63_;
}
else
{
lean_object* v_reuseFailAlloc_68_; 
v_reuseFailAlloc_68_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_68_, 0, v_mvarId_30_);
v___x_64_ = v_reuseFailAlloc_68_;
goto v_reusejp_63_;
}
v_reusejp_63_:
{
lean_object* v___x_65_; lean_object* v___x_66_; 
v___x_65_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__5, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__5_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__5);
v___x_66_ = l_Lean_Meta_throwTacticEx___redArg(v___x_62_, v___x_64_, v___x_65_, v_a_34_, v_a_35_, v_a_36_, v_a_37_);
if (lean_ptr_tag(v___x_66_) == 0)
{
lean_object* v_a_67_; 
v_a_67_ = lean_ctor_get(v___x_66_, 0);
lean_inc(v_a_67_);
lean_dec_ref_known(v___x_66_, 1);
v_a_43_ = v_a_67_;
goto v___jp_42_;
}
else
{
lean_dec(v_tail_41_);
lean_dec_ref(v_x_33_);
lean_dec(v_mvarId_30_);
return v___x_66_;
}
}
}
}
else
{
lean_dec(v_tail_41_);
lean_dec_ref(v_x_33_);
lean_dec(v_mvarId_30_);
return v___x_54_;
}
}
else
{
lean_dec(v_tail_41_);
lean_dec_ref(v_x_33_);
lean_dec(v_mvarId_30_);
return v___x_54_;
}
}
}
else
{
lean_object* v___x_71_; lean_object* v___x_73_; 
lean_dec(v_a_49_);
lean_dec(v_tail_41_);
lean_dec_ref(v_x_33_);
v___x_71_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__1));
if (v_isShared_52_ == 0)
{
lean_ctor_set_tag(v___x_51_, 1);
lean_ctor_set(v___x_51_, 0, v_mvarId_30_);
v___x_73_ = v___x_51_;
goto v_reusejp_72_;
}
else
{
lean_object* v_reuseFailAlloc_76_; 
v_reuseFailAlloc_76_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_76_, 0, v_mvarId_30_);
v___x_73_ = v_reuseFailAlloc_76_;
goto v_reusejp_72_;
}
v_reusejp_72_:
{
lean_object* v___x_74_; lean_object* v___x_75_; 
v___x_74_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9);
v___x_75_ = l_Lean_Meta_throwTacticEx___redArg(v___x_71_, v___x_73_, v___x_74_, v_a_34_, v_a_35_, v_a_36_, v_a_37_);
return v___x_75_;
}
}
}
}
else
{
lean_dec(v_tail_41_);
lean_dec_ref(v_x_33_);
lean_dec(v_mvarId_30_);
return v___x_48_;
}
}
else
{
lean_dec(v_tail_41_);
lean_dec_ref(v_x_33_);
lean_dec(v_mvarId_30_);
return v___x_46_;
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
lean_object* v___x_39_; 
lean_dec(v_mvarId_30_);
v___x_39_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_39_, 0, v_x_33_);
return v___x_39_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___boxed(lean_object* v_mvarId_94_, lean_object* v_majorTypeArgs_95_, lean_object* v_x_96_, lean_object* v_x_97_, lean_object* v_a_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_){
_start:
{
lean_object* v_res_103_; 
v_res_103_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams(v_mvarId_94_, v_majorTypeArgs_95_, v_x_96_, v_x_97_, v_a_98_, v_a_99_, v_a_100_, v_a_101_);
lean_dec(v_a_101_);
lean_dec_ref(v_a_100_);
lean_dec(v_a_99_);
lean_dec_ref(v_a_98_);
lean_dec_ref(v_majorTypeArgs_95_);
return v_res_103_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTypeBody(lean_object* v_mvarId_112_, lean_object* v_type_113_, lean_object* v_x_114_, lean_object* v_a_115_, lean_object* v_a_116_, lean_object* v_a_117_, lean_object* v_a_118_){
_start:
{
lean_object* v___x_120_; 
v___x_120_ = l_Lean_Meta_whnfForall(v_type_113_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
if (lean_ptr_tag(v___x_120_) == 0)
{
lean_object* v_a_121_; lean_object* v___x_123_; uint8_t v_isShared_124_; uint8_t v_isSharedCheck_134_; 
v_a_121_ = lean_ctor_get(v___x_120_, 0);
v_isSharedCheck_134_ = !lean_is_exclusive(v___x_120_);
if (v_isSharedCheck_134_ == 0)
{
v___x_123_ = v___x_120_;
v_isShared_124_ = v_isSharedCheck_134_;
goto v_resetjp_122_;
}
else
{
lean_inc(v_a_121_);
lean_dec(v___x_120_);
v___x_123_ = lean_box(0);
v_isShared_124_ = v_isSharedCheck_134_;
goto v_resetjp_122_;
}
v_resetjp_122_:
{
if (lean_obj_tag(v_a_121_) == 7)
{
lean_object* v_body_125_; lean_object* v___x_126_; lean_object* v___x_128_; 
lean_dec(v_mvarId_112_);
v_body_125_ = lean_ctor_get(v_a_121_, 2);
lean_inc_ref(v_body_125_);
lean_dec_ref_known(v_a_121_, 3);
v___x_126_ = lean_expr_instantiate1(v_body_125_, v_x_114_);
lean_dec_ref(v_body_125_);
if (v_isShared_124_ == 0)
{
lean_ctor_set(v___x_123_, 0, v___x_126_);
v___x_128_ = v___x_123_;
goto v_reusejp_127_;
}
else
{
lean_object* v_reuseFailAlloc_129_; 
v_reuseFailAlloc_129_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_129_, 0, v___x_126_);
v___x_128_ = v_reuseFailAlloc_129_;
goto v_reusejp_127_;
}
v_reusejp_127_:
{
return v___x_128_;
}
}
else
{
lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; 
lean_del_object(v___x_123_);
lean_dec(v_a_121_);
v___x_130_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__1));
v___x_131_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_131_, 0, v_mvarId_112_);
v___x_132_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9);
v___x_133_ = l_Lean_Meta_throwTacticEx___redArg(v___x_130_, v___x_131_, v___x_132_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
return v___x_133_;
}
}
}
else
{
lean_dec(v_mvarId_112_);
return v___x_120_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTypeBody___boxed(lean_object* v_mvarId_135_, lean_object* v_type_136_, lean_object* v_x_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_){
_start:
{
lean_object* v_res_143_; 
v_res_143_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTypeBody(v_mvarId_135_, v_type_136_, v_x_137_, v_a_138_, v_a_139_, v_a_140_, v_a_141_);
lean_dec(v_a_141_);
lean_dec_ref(v_a_140_);
lean_dec(v_a_139_);
lean_dec_ref(v_a_138_);
lean_dec_ref(v_x_137_);
return v_res_143_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__4(lean_object* v_msg_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_){
_start:
{
lean_object* v___f_156_; lean_object* v___x_6328__overap_157_; lean_object* v___x_158_; 
v___f_156_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__4___closed__0));
v___x_6328__overap_157_ = lean_panic_fn_borrowed(v___f_156_, v_msg_150_);
lean_inc(v___y_154_);
lean_inc_ref(v___y_153_);
lean_inc(v___y_152_);
lean_inc_ref(v___y_151_);
v___x_158_ = lean_apply_5(v___x_6328__overap_157_, v___y_151_, v___y_152_, v___y_153_, v___y_154_, lean_box(0));
return v___x_158_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__4___boxed(lean_object* v_msg_159_, lean_object* v___y_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_){
_start:
{
lean_object* v_res_165_; 
v_res_165_ = l_panic___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__4(v_msg_159_, v___y_160_, v___y_161_, v___y_162_, v___y_163_);
lean_dec(v___y_163_);
lean_dec_ref(v___y_162_);
lean_dec(v___y_161_);
lean_dec_ref(v___y_160_);
return v_res_165_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__2___redArg(lean_object* v___x_166_, lean_object* v_reverted_167_, lean_object* v_fst_168_, lean_object* v_n_169_, lean_object* v_j_170_, lean_object* v_a_171_){
_start:
{
lean_object* v_zero_172_; uint8_t v_isZero_173_; 
v_zero_172_ = lean_unsigned_to_nat(0u);
v_isZero_173_ = lean_nat_dec_eq(v_j_170_, v_zero_172_);
if (v_isZero_173_ == 1)
{
lean_dec(v_j_170_);
return v_a_171_;
}
else
{
lean_object* v___x_174_; lean_object* v_n_175_; lean_object* v___x_176_; lean_object* v___x_177_; uint8_t v___x_178_; 
v___x_174_ = lean_unsigned_to_nat(1u);
v_n_175_ = lean_nat_sub(v_j_170_, v___x_174_);
v___x_176_ = lean_nat_sub(v_n_169_, v_j_170_);
lean_dec(v_j_170_);
v___x_177_ = lean_nat_add(v___x_166_, v___x_174_);
v___x_178_ = lean_nat_dec_lt(v___x_176_, v___x_177_);
lean_dec(v___x_177_);
if (v___x_178_ == 0)
{
lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; 
v___x_179_ = lean_box(0);
v___x_180_ = lean_array_fget_borrowed(v_reverted_167_, v___x_176_);
v___x_181_ = lean_nat_sub(v___x_176_, v___x_166_);
lean_dec(v___x_176_);
v___x_182_ = lean_nat_sub(v___x_181_, v___x_174_);
lean_dec(v___x_181_);
v___x_183_ = lean_array_get_borrowed(v___x_179_, v_fst_168_, v___x_182_);
lean_dec(v___x_182_);
lean_inc(v___x_183_);
v___x_184_ = l_Lean_mkFVar(v___x_183_);
lean_inc(v___x_180_);
v___x_185_ = l_Lean_Meta_FVarSubst_insert(v_a_171_, v___x_180_, v___x_184_);
v_j_170_ = v_n_175_;
v_a_171_ = v___x_185_;
goto _start;
}
else
{
lean_dec(v___x_176_);
v_j_170_ = v_n_175_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__2___redArg___boxed(lean_object* v___x_188_, lean_object* v_reverted_189_, lean_object* v_fst_190_, lean_object* v_n_191_, lean_object* v_j_192_, lean_object* v_a_193_){
_start:
{
lean_object* v_res_194_; 
v_res_194_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__2___redArg(v___x_188_, v_reverted_189_, v_fst_190_, v_n_191_, v_j_192_, v_a_193_);
lean_dec(v_n_191_);
lean_dec_ref(v_fst_190_);
lean_dec_ref(v_reverted_189_);
lean_dec(v___x_188_);
return v_res_194_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__5(lean_object* v_mvarId_195_, lean_object* v_as_196_, size_t v_i_197_, size_t v_stop_198_, lean_object* v_b_199_, lean_object* v___y_200_, lean_object* v___y_201_, lean_object* v___y_202_, lean_object* v___y_203_){
_start:
{
uint8_t v___x_205_; 
v___x_205_ = lean_usize_dec_eq(v_i_197_, v_stop_198_);
if (v___x_205_ == 0)
{
lean_object* v_fst_206_; lean_object* v_snd_207_; lean_object* v___x_209_; uint8_t v_isShared_210_; uint8_t v_isSharedCheck_229_; 
v_fst_206_ = lean_ctor_get(v_b_199_, 0);
v_snd_207_ = lean_ctor_get(v_b_199_, 1);
v_isSharedCheck_229_ = !lean_is_exclusive(v_b_199_);
if (v_isSharedCheck_229_ == 0)
{
v___x_209_ = v_b_199_;
v_isShared_210_ = v_isSharedCheck_229_;
goto v_resetjp_208_;
}
else
{
lean_inc(v_snd_207_);
lean_inc(v_fst_206_);
lean_dec(v_b_199_);
v___x_209_ = lean_box(0);
v_isShared_210_ = v_isSharedCheck_229_;
goto v_resetjp_208_;
}
v_resetjp_208_:
{
lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; 
v___x_211_ = lean_array_uget_borrowed(v_as_196_, v_i_197_);
lean_inc(v___x_211_);
v___x_212_ = l_Lean_Expr_app___override(v_fst_206_, v___x_211_);
lean_inc(v_mvarId_195_);
v___x_213_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTypeBody(v_mvarId_195_, v_snd_207_, v___x_211_, v___y_200_, v___y_201_, v___y_202_, v___y_203_);
if (lean_ptr_tag(v___x_213_) == 0)
{
lean_object* v_a_214_; lean_object* v___x_216_; 
v_a_214_ = lean_ctor_get(v___x_213_, 0);
lean_inc(v_a_214_);
lean_dec_ref_known(v___x_213_, 1);
if (v_isShared_210_ == 0)
{
lean_ctor_set(v___x_209_, 1, v_a_214_);
lean_ctor_set(v___x_209_, 0, v___x_212_);
v___x_216_ = v___x_209_;
goto v_reusejp_215_;
}
else
{
lean_object* v_reuseFailAlloc_220_; 
v_reuseFailAlloc_220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_220_, 0, v___x_212_);
lean_ctor_set(v_reuseFailAlloc_220_, 1, v_a_214_);
v___x_216_ = v_reuseFailAlloc_220_;
goto v_reusejp_215_;
}
v_reusejp_215_:
{
size_t v___x_217_; size_t v___x_218_; 
v___x_217_ = ((size_t)1ULL);
v___x_218_ = lean_usize_add(v_i_197_, v___x_217_);
v_i_197_ = v___x_218_;
v_b_199_ = v___x_216_;
goto _start;
}
}
else
{
lean_object* v_a_221_; lean_object* v___x_223_; uint8_t v_isShared_224_; uint8_t v_isSharedCheck_228_; 
lean_dec_ref(v___x_212_);
lean_del_object(v___x_209_);
lean_dec(v_mvarId_195_);
v_a_221_ = lean_ctor_get(v___x_213_, 0);
v_isSharedCheck_228_ = !lean_is_exclusive(v___x_213_);
if (v_isSharedCheck_228_ == 0)
{
v___x_223_ = v___x_213_;
v_isShared_224_ = v_isSharedCheck_228_;
goto v_resetjp_222_;
}
else
{
lean_inc(v_a_221_);
lean_dec(v___x_213_);
v___x_223_ = lean_box(0);
v_isShared_224_ = v_isSharedCheck_228_;
goto v_resetjp_222_;
}
v_resetjp_222_:
{
lean_object* v___x_226_; 
if (v_isShared_224_ == 0)
{
v___x_226_ = v___x_223_;
goto v_reusejp_225_;
}
else
{
lean_object* v_reuseFailAlloc_227_; 
v_reuseFailAlloc_227_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_227_, 0, v_a_221_);
v___x_226_ = v_reuseFailAlloc_227_;
goto v_reusejp_225_;
}
v_reusejp_225_:
{
return v___x_226_;
}
}
}
}
}
else
{
lean_object* v___x_230_; 
lean_dec(v_mvarId_195_);
v___x_230_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_230_, 0, v_b_199_);
return v___x_230_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__5___boxed(lean_object* v_mvarId_231_, lean_object* v_as_232_, lean_object* v_i_233_, lean_object* v_stop_234_, lean_object* v_b_235_, lean_object* v___y_236_, lean_object* v___y_237_, lean_object* v___y_238_, lean_object* v___y_239_, lean_object* v___y_240_){
_start:
{
size_t v_i_boxed_241_; size_t v_stop_boxed_242_; lean_object* v_res_243_; 
v_i_boxed_241_ = lean_unbox_usize(v_i_233_);
lean_dec(v_i_233_);
v_stop_boxed_242_ = lean_unbox_usize(v_stop_234_);
lean_dec(v_stop_234_);
v_res_243_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__5(v_mvarId_231_, v_as_232_, v_i_boxed_241_, v_stop_boxed_242_, v_b_235_, v___y_236_, v___y_237_, v___y_238_, v___y_239_);
lean_dec(v___y_239_);
lean_dec_ref(v___y_238_);
lean_dec(v___y_237_);
lean_dec_ref(v___y_236_);
lean_dec_ref(v_as_232_);
return v_res_243_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__8_spec__9___redArg(lean_object* v_x_244_, lean_object* v_x_245_, lean_object* v_x_246_, lean_object* v_x_247_){
_start:
{
lean_object* v_ks_248_; lean_object* v_vs_249_; lean_object* v___x_251_; uint8_t v_isShared_252_; uint8_t v_isSharedCheck_273_; 
v_ks_248_ = lean_ctor_get(v_x_244_, 0);
v_vs_249_ = lean_ctor_get(v_x_244_, 1);
v_isSharedCheck_273_ = !lean_is_exclusive(v_x_244_);
if (v_isSharedCheck_273_ == 0)
{
v___x_251_ = v_x_244_;
v_isShared_252_ = v_isSharedCheck_273_;
goto v_resetjp_250_;
}
else
{
lean_inc(v_vs_249_);
lean_inc(v_ks_248_);
lean_dec(v_x_244_);
v___x_251_ = lean_box(0);
v_isShared_252_ = v_isSharedCheck_273_;
goto v_resetjp_250_;
}
v_resetjp_250_:
{
lean_object* v___x_253_; uint8_t v___x_254_; 
v___x_253_ = lean_array_get_size(v_ks_248_);
v___x_254_ = lean_nat_dec_lt(v_x_245_, v___x_253_);
if (v___x_254_ == 0)
{
lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_258_; 
lean_dec(v_x_245_);
v___x_255_ = lean_array_push(v_ks_248_, v_x_246_);
v___x_256_ = lean_array_push(v_vs_249_, v_x_247_);
if (v_isShared_252_ == 0)
{
lean_ctor_set(v___x_251_, 1, v___x_256_);
lean_ctor_set(v___x_251_, 0, v___x_255_);
v___x_258_ = v___x_251_;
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
else
{
lean_object* v_k_x27_260_; uint8_t v___x_261_; 
v_k_x27_260_ = lean_array_fget_borrowed(v_ks_248_, v_x_245_);
v___x_261_ = l_Lean_instBEqMVarId_beq(v_x_246_, v_k_x27_260_);
if (v___x_261_ == 0)
{
lean_object* v___x_263_; 
if (v_isShared_252_ == 0)
{
v___x_263_ = v___x_251_;
goto v_reusejp_262_;
}
else
{
lean_object* v_reuseFailAlloc_267_; 
v_reuseFailAlloc_267_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_267_, 0, v_ks_248_);
lean_ctor_set(v_reuseFailAlloc_267_, 1, v_vs_249_);
v___x_263_ = v_reuseFailAlloc_267_;
goto v_reusejp_262_;
}
v_reusejp_262_:
{
lean_object* v___x_264_; lean_object* v___x_265_; 
v___x_264_ = lean_unsigned_to_nat(1u);
v___x_265_ = lean_nat_add(v_x_245_, v___x_264_);
lean_dec(v_x_245_);
v_x_244_ = v___x_263_;
v_x_245_ = v___x_265_;
goto _start;
}
}
else
{
lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_271_; 
v___x_268_ = lean_array_fset(v_ks_248_, v_x_245_, v_x_246_);
v___x_269_ = lean_array_fset(v_vs_249_, v_x_245_, v_x_247_);
lean_dec(v_x_245_);
if (v_isShared_252_ == 0)
{
lean_ctor_set(v___x_251_, 1, v___x_269_);
lean_ctor_set(v___x_251_, 0, v___x_268_);
v___x_271_ = v___x_251_;
goto v_reusejp_270_;
}
else
{
lean_object* v_reuseFailAlloc_272_; 
v_reuseFailAlloc_272_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_272_, 0, v___x_268_);
lean_ctor_set(v_reuseFailAlloc_272_, 1, v___x_269_);
v___x_271_ = v_reuseFailAlloc_272_;
goto v_reusejp_270_;
}
v_reusejp_270_:
{
return v___x_271_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__8___redArg(lean_object* v_n_274_, lean_object* v_k_275_, lean_object* v_v_276_){
_start:
{
lean_object* v___x_277_; lean_object* v___x_278_; 
v___x_277_ = lean_unsigned_to_nat(0u);
v___x_278_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__8_spec__9___redArg(v_n_274_, v___x_277_, v_k_275_, v_v_276_);
return v___x_278_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_279_; 
v___x_279_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_279_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg(lean_object* v_x_280_, size_t v_x_281_, size_t v_x_282_, lean_object* v_x_283_, lean_object* v_x_284_){
_start:
{
if (lean_ptr_tag(v_x_280_) == 0)
{
lean_object* v_es_285_; size_t v___x_286_; size_t v___x_287_; lean_object* v_j_288_; lean_object* v___x_289_; uint8_t v___x_290_; 
v_es_285_ = lean_ctor_get(v_x_280_, 0);
v___x_286_ = ((size_t)31ULL);
v___x_287_ = lean_usize_land(v_x_281_, v___x_286_);
v_j_288_ = lean_usize_to_nat(v___x_287_);
v___x_289_ = lean_array_get_size(v_es_285_);
v___x_290_ = lean_nat_dec_lt(v_j_288_, v___x_289_);
if (v___x_290_ == 0)
{
lean_dec(v_j_288_);
lean_dec(v_x_284_);
lean_dec(v_x_283_);
return v_x_280_;
}
else
{
lean_object* v___x_292_; uint8_t v_isShared_293_; uint8_t v_isSharedCheck_330_; 
lean_inc_ref(v_es_285_);
v_isSharedCheck_330_ = !lean_is_exclusive(v_x_280_);
if (v_isSharedCheck_330_ == 0)
{
lean_object* v_unused_331_; 
v_unused_331_ = lean_ctor_get(v_x_280_, 0);
lean_dec(v_unused_331_);
v___x_292_ = v_x_280_;
v_isShared_293_ = v_isSharedCheck_330_;
goto v_resetjp_291_;
}
else
{
lean_dec(v_x_280_);
v___x_292_ = lean_box(0);
v_isShared_293_ = v_isSharedCheck_330_;
goto v_resetjp_291_;
}
v_resetjp_291_:
{
lean_object* v_xs_294_; lean_object* v_v_295_; lean_object* v___x_296_; lean_object* v_xs_x27_297_; lean_object* v___y_299_; 
v_xs_294_ = lean_ensure_exclusive_array(v_es_285_);
v_v_295_ = lean_array_fget_borrowed(v_xs_294_, v_j_288_);
v___x_296_ = lean_box(0);
v_xs_x27_297_ = lean_array_fset_exclusive_no_dec(v_xs_294_, v_j_288_, v___x_296_);
switch(lean_obj_tag(v_v_295_))
{
case 0:
{
lean_object* v_key_304_; lean_object* v_val_305_; lean_object* v___x_307_; uint8_t v_isShared_308_; uint8_t v_isSharedCheck_315_; 
v_key_304_ = lean_ctor_get(v_v_295_, 0);
v_val_305_ = lean_ctor_get(v_v_295_, 1);
v_isSharedCheck_315_ = !lean_is_exclusive(v_v_295_);
if (v_isSharedCheck_315_ == 0)
{
v___x_307_ = v_v_295_;
v_isShared_308_ = v_isSharedCheck_315_;
goto v_resetjp_306_;
}
else
{
lean_inc(v_val_305_);
lean_inc(v_key_304_);
lean_dec(v_v_295_);
v___x_307_ = lean_box(0);
v_isShared_308_ = v_isSharedCheck_315_;
goto v_resetjp_306_;
}
v_resetjp_306_:
{
uint8_t v___x_309_; 
v___x_309_ = l_Lean_instBEqMVarId_beq(v_x_283_, v_key_304_);
if (v___x_309_ == 0)
{
lean_object* v___x_310_; lean_object* v___x_311_; 
lean_del_object(v___x_307_);
v___x_310_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_304_, v_val_305_, v_x_283_, v_x_284_);
v___x_311_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_311_, 0, v___x_310_);
v___y_299_ = v___x_311_;
goto v___jp_298_;
}
else
{
lean_object* v___x_313_; 
lean_dec(v_val_305_);
lean_dec(v_key_304_);
if (v_isShared_308_ == 0)
{
lean_ctor_set(v___x_307_, 1, v_x_284_);
lean_ctor_set(v___x_307_, 0, v_x_283_);
v___x_313_ = v___x_307_;
goto v_reusejp_312_;
}
else
{
lean_object* v_reuseFailAlloc_314_; 
v_reuseFailAlloc_314_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_314_, 0, v_x_283_);
lean_ctor_set(v_reuseFailAlloc_314_, 1, v_x_284_);
v___x_313_ = v_reuseFailAlloc_314_;
goto v_reusejp_312_;
}
v_reusejp_312_:
{
v___y_299_ = v___x_313_;
goto v___jp_298_;
}
}
}
}
case 1:
{
lean_object* v_node_316_; lean_object* v___x_318_; uint8_t v_isShared_319_; uint8_t v_isSharedCheck_328_; 
v_node_316_ = lean_ctor_get(v_v_295_, 0);
v_isSharedCheck_328_ = !lean_is_exclusive(v_v_295_);
if (v_isSharedCheck_328_ == 0)
{
v___x_318_ = v_v_295_;
v_isShared_319_ = v_isSharedCheck_328_;
goto v_resetjp_317_;
}
else
{
lean_inc(v_node_316_);
lean_dec(v_v_295_);
v___x_318_ = lean_box(0);
v_isShared_319_ = v_isSharedCheck_328_;
goto v_resetjp_317_;
}
v_resetjp_317_:
{
size_t v___x_320_; size_t v___x_321_; size_t v___x_322_; size_t v___x_323_; lean_object* v___x_324_; lean_object* v___x_326_; 
v___x_320_ = ((size_t)5ULL);
v___x_321_ = lean_usize_shift_right(v_x_281_, v___x_320_);
v___x_322_ = ((size_t)1ULL);
v___x_323_ = lean_usize_add(v_x_282_, v___x_322_);
v___x_324_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg(v_node_316_, v___x_321_, v___x_323_, v_x_283_, v_x_284_);
if (v_isShared_319_ == 0)
{
lean_ctor_set(v___x_318_, 0, v___x_324_);
v___x_326_ = v___x_318_;
goto v_reusejp_325_;
}
else
{
lean_object* v_reuseFailAlloc_327_; 
v_reuseFailAlloc_327_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_327_, 0, v___x_324_);
v___x_326_ = v_reuseFailAlloc_327_;
goto v_reusejp_325_;
}
v_reusejp_325_:
{
v___y_299_ = v___x_326_;
goto v___jp_298_;
}
}
}
case 2:
{
lean_object* v___x_329_; 
v___x_329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_329_, 0, v_x_283_);
lean_ctor_set(v___x_329_, 1, v_x_284_);
v___y_299_ = v___x_329_;
goto v___jp_298_;
}
default: LEAN_UNREACHABLE();
}
v___jp_298_:
{
lean_object* v___x_300_; lean_object* v___x_302_; 
v___x_300_ = lean_array_fset(v_xs_x27_297_, v_j_288_, v___y_299_);
lean_dec(v_j_288_);
if (v_isShared_293_ == 0)
{
lean_ctor_set(v___x_292_, 0, v___x_300_);
v___x_302_ = v___x_292_;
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
else
{
lean_object* v_ks_332_; lean_object* v_vs_333_; lean_object* v___x_335_; uint8_t v_isShared_336_; uint8_t v_isSharedCheck_351_; 
v_ks_332_ = lean_ctor_get(v_x_280_, 0);
v_vs_333_ = lean_ctor_get(v_x_280_, 1);
v_isSharedCheck_351_ = !lean_is_exclusive(v_x_280_);
if (v_isSharedCheck_351_ == 0)
{
v___x_335_ = v_x_280_;
v_isShared_336_ = v_isSharedCheck_351_;
goto v_resetjp_334_;
}
else
{
lean_inc(v_vs_333_);
lean_inc(v_ks_332_);
lean_dec(v_x_280_);
v___x_335_ = lean_box(0);
v_isShared_336_ = v_isSharedCheck_351_;
goto v_resetjp_334_;
}
v_resetjp_334_:
{
lean_object* v___x_338_; 
if (v_isShared_336_ == 0)
{
v___x_338_ = v___x_335_;
goto v_reusejp_337_;
}
else
{
lean_object* v_reuseFailAlloc_350_; 
v_reuseFailAlloc_350_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_350_, 0, v_ks_332_);
lean_ctor_set(v_reuseFailAlloc_350_, 1, v_vs_333_);
v___x_338_ = v_reuseFailAlloc_350_;
goto v_reusejp_337_;
}
v_reusejp_337_:
{
lean_object* v_newNode_339_; size_t v___x_340_; uint8_t v___x_341_; 
v_newNode_339_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__8___redArg(v___x_338_, v_x_283_, v_x_284_);
v___x_340_ = ((size_t)7ULL);
v___x_341_ = lean_usize_dec_le(v___x_340_, v_x_282_);
if (v___x_341_ == 0)
{
lean_object* v___x_342_; lean_object* v___x_343_; uint8_t v___x_344_; 
v___x_342_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_339_);
v___x_343_ = lean_unsigned_to_nat(4u);
v___x_344_ = lean_nat_dec_lt(v___x_342_, v___x_343_);
lean_dec(v___x_342_);
if (v___x_344_ == 0)
{
lean_object* v_ks_345_; lean_object* v_vs_346_; lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; 
v_ks_345_ = lean_ctor_get(v_newNode_339_, 0);
lean_inc_ref(v_ks_345_);
v_vs_346_ = lean_ctor_get(v_newNode_339_, 1);
lean_inc_ref(v_vs_346_);
lean_dec_ref(v_newNode_339_);
v___x_347_ = lean_unsigned_to_nat(0u);
v___x_348_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_349_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__9___redArg(v_x_282_, v_ks_345_, v_vs_346_, v___x_347_, v___x_348_);
lean_dec_ref(v_vs_346_);
lean_dec_ref(v_ks_345_);
return v___x_349_;
}
else
{
return v_newNode_339_;
}
}
else
{
return v_newNode_339_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__9___redArg(size_t v_depth_352_, lean_object* v_keys_353_, lean_object* v_vals_354_, lean_object* v_i_355_, lean_object* v_entries_356_){
_start:
{
lean_object* v___x_357_; uint8_t v___x_358_; 
v___x_357_ = lean_array_get_size(v_keys_353_);
v___x_358_ = lean_nat_dec_lt(v_i_355_, v___x_357_);
if (v___x_358_ == 0)
{
lean_dec(v_i_355_);
return v_entries_356_;
}
else
{
lean_object* v_k_359_; lean_object* v_v_360_; uint64_t v___x_361_; size_t v_h_362_; size_t v___x_363_; lean_object* v___x_364_; size_t v___x_365_; size_t v___x_366_; size_t v___x_367_; size_t v_h_368_; lean_object* v___x_369_; lean_object* v___x_370_; 
v_k_359_ = lean_array_fget_borrowed(v_keys_353_, v_i_355_);
v_v_360_ = lean_array_fget_borrowed(v_vals_354_, v_i_355_);
v___x_361_ = l_Lean_instHashableMVarId_hash(v_k_359_);
v_h_362_ = lean_uint64_to_usize(v___x_361_);
v___x_363_ = ((size_t)5ULL);
v___x_364_ = lean_unsigned_to_nat(1u);
v___x_365_ = ((size_t)1ULL);
v___x_366_ = lean_usize_sub(v_depth_352_, v___x_365_);
v___x_367_ = lean_usize_mul(v___x_363_, v___x_366_);
v_h_368_ = lean_usize_shift_right(v_h_362_, v___x_367_);
v___x_369_ = lean_nat_add(v_i_355_, v___x_364_);
lean_dec(v_i_355_);
lean_inc(v_v_360_);
lean_inc(v_k_359_);
v___x_370_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg(v_entries_356_, v_h_368_, v_depth_352_, v_k_359_, v_v_360_);
v_i_355_ = v___x_369_;
v_entries_356_ = v___x_370_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__9___redArg___boxed(lean_object* v_depth_372_, lean_object* v_keys_373_, lean_object* v_vals_374_, lean_object* v_i_375_, lean_object* v_entries_376_){
_start:
{
size_t v_depth_boxed_377_; lean_object* v_res_378_; 
v_depth_boxed_377_ = lean_unbox_usize(v_depth_372_);
lean_dec(v_depth_372_);
v_res_378_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__9___redArg(v_depth_boxed_377_, v_keys_373_, v_vals_374_, v_i_375_, v_entries_376_);
lean_dec_ref(v_vals_374_);
lean_dec_ref(v_keys_373_);
return v_res_378_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_x_379_, lean_object* v_x_380_, lean_object* v_x_381_, lean_object* v_x_382_, lean_object* v_x_383_){
_start:
{
size_t v_x_7454__boxed_384_; size_t v_x_7455__boxed_385_; lean_object* v_res_386_; 
v_x_7454__boxed_384_ = lean_unbox_usize(v_x_380_);
lean_dec(v_x_380_);
v_x_7455__boxed_385_ = lean_unbox_usize(v_x_381_);
lean_dec(v_x_381_);
v_res_386_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg(v_x_379_, v_x_7454__boxed_384_, v_x_7455__boxed_385_, v_x_382_, v_x_383_);
return v_res_386_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0___redArg(lean_object* v_x_387_, lean_object* v_x_388_, lean_object* v_x_389_){
_start:
{
uint64_t v___x_390_; size_t v___x_391_; size_t v___x_392_; lean_object* v___x_393_; 
v___x_390_ = l_Lean_instHashableMVarId_hash(v_x_388_);
v___x_391_ = lean_uint64_to_usize(v___x_390_);
v___x_392_ = ((size_t)1ULL);
v___x_393_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg(v_x_387_, v___x_391_, v___x_392_, v_x_388_, v_x_389_);
return v___x_393_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0___redArg(lean_object* v_mvarId_394_, lean_object* v_val_395_, lean_object* v___y_396_){
_start:
{
lean_object* v___x_398_; lean_object* v_mctx_399_; lean_object* v_cache_400_; lean_object* v_zetaDeltaFVarIds_401_; lean_object* v_postponed_402_; lean_object* v_diag_403_; lean_object* v___x_405_; uint8_t v_isShared_406_; uint8_t v_isSharedCheck_432_; 
v___x_398_ = lean_st_ref_take(v___y_396_);
v_mctx_399_ = lean_ctor_get(v___x_398_, 0);
v_cache_400_ = lean_ctor_get(v___x_398_, 1);
v_zetaDeltaFVarIds_401_ = lean_ctor_get(v___x_398_, 2);
v_postponed_402_ = lean_ctor_get(v___x_398_, 3);
v_diag_403_ = lean_ctor_get(v___x_398_, 4);
v_isSharedCheck_432_ = !lean_is_exclusive(v___x_398_);
if (v_isSharedCheck_432_ == 0)
{
v___x_405_ = v___x_398_;
v_isShared_406_ = v_isSharedCheck_432_;
goto v_resetjp_404_;
}
else
{
lean_inc(v_diag_403_);
lean_inc(v_postponed_402_);
lean_inc(v_zetaDeltaFVarIds_401_);
lean_inc(v_cache_400_);
lean_inc(v_mctx_399_);
lean_dec(v___x_398_);
v___x_405_ = lean_box(0);
v_isShared_406_ = v_isSharedCheck_432_;
goto v_resetjp_404_;
}
v_resetjp_404_:
{
lean_object* v_depth_407_; lean_object* v_levelAssignDepth_408_; lean_object* v_lmvarCounter_409_; lean_object* v_mvarCounter_410_; lean_object* v_lDecls_411_; lean_object* v_decls_412_; lean_object* v_userNames_413_; lean_object* v_lAssignment_414_; lean_object* v_eAssignment_415_; lean_object* v_dAssignment_416_; lean_object* v_instanceTypedMVars_417_; lean_object* v___x_419_; uint8_t v_isShared_420_; uint8_t v_isSharedCheck_431_; 
v_depth_407_ = lean_ctor_get(v_mctx_399_, 0);
v_levelAssignDepth_408_ = lean_ctor_get(v_mctx_399_, 1);
v_lmvarCounter_409_ = lean_ctor_get(v_mctx_399_, 2);
v_mvarCounter_410_ = lean_ctor_get(v_mctx_399_, 3);
v_lDecls_411_ = lean_ctor_get(v_mctx_399_, 4);
v_decls_412_ = lean_ctor_get(v_mctx_399_, 5);
v_userNames_413_ = lean_ctor_get(v_mctx_399_, 6);
v_lAssignment_414_ = lean_ctor_get(v_mctx_399_, 7);
v_eAssignment_415_ = lean_ctor_get(v_mctx_399_, 8);
v_dAssignment_416_ = lean_ctor_get(v_mctx_399_, 9);
v_instanceTypedMVars_417_ = lean_ctor_get(v_mctx_399_, 10);
v_isSharedCheck_431_ = !lean_is_exclusive(v_mctx_399_);
if (v_isSharedCheck_431_ == 0)
{
v___x_419_ = v_mctx_399_;
v_isShared_420_ = v_isSharedCheck_431_;
goto v_resetjp_418_;
}
else
{
lean_inc(v_instanceTypedMVars_417_);
lean_inc(v_dAssignment_416_);
lean_inc(v_eAssignment_415_);
lean_inc(v_lAssignment_414_);
lean_inc(v_userNames_413_);
lean_inc(v_decls_412_);
lean_inc(v_lDecls_411_);
lean_inc(v_mvarCounter_410_);
lean_inc(v_lmvarCounter_409_);
lean_inc(v_levelAssignDepth_408_);
lean_inc(v_depth_407_);
lean_dec(v_mctx_399_);
v___x_419_ = lean_box(0);
v_isShared_420_ = v_isSharedCheck_431_;
goto v_resetjp_418_;
}
v_resetjp_418_:
{
lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_424_; 
v___x_421_ = lean_box(0);
v___x_422_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0___redArg(v_eAssignment_415_, v_mvarId_394_, v_val_395_);
if (v_isShared_420_ == 0)
{
lean_ctor_set(v___x_419_, 8, v___x_422_);
v___x_424_ = v___x_419_;
goto v_reusejp_423_;
}
else
{
lean_object* v_reuseFailAlloc_430_; 
v_reuseFailAlloc_430_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_430_, 0, v_depth_407_);
lean_ctor_set(v_reuseFailAlloc_430_, 1, v_levelAssignDepth_408_);
lean_ctor_set(v_reuseFailAlloc_430_, 2, v_lmvarCounter_409_);
lean_ctor_set(v_reuseFailAlloc_430_, 3, v_mvarCounter_410_);
lean_ctor_set(v_reuseFailAlloc_430_, 4, v_lDecls_411_);
lean_ctor_set(v_reuseFailAlloc_430_, 5, v_decls_412_);
lean_ctor_set(v_reuseFailAlloc_430_, 6, v_userNames_413_);
lean_ctor_set(v_reuseFailAlloc_430_, 7, v_lAssignment_414_);
lean_ctor_set(v_reuseFailAlloc_430_, 8, v___x_422_);
lean_ctor_set(v_reuseFailAlloc_430_, 9, v_dAssignment_416_);
lean_ctor_set(v_reuseFailAlloc_430_, 10, v_instanceTypedMVars_417_);
v___x_424_ = v_reuseFailAlloc_430_;
goto v_reusejp_423_;
}
v_reusejp_423_:
{
lean_object* v___x_426_; 
if (v_isShared_406_ == 0)
{
lean_ctor_set(v___x_405_, 0, v___x_424_);
v___x_426_ = v___x_405_;
goto v_reusejp_425_;
}
else
{
lean_object* v_reuseFailAlloc_429_; 
v_reuseFailAlloc_429_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_429_, 0, v___x_424_);
lean_ctor_set(v_reuseFailAlloc_429_, 1, v_cache_400_);
lean_ctor_set(v_reuseFailAlloc_429_, 2, v_zetaDeltaFVarIds_401_);
lean_ctor_set(v_reuseFailAlloc_429_, 3, v_postponed_402_);
lean_ctor_set(v_reuseFailAlloc_429_, 4, v_diag_403_);
v___x_426_ = v_reuseFailAlloc_429_;
goto v_reusejp_425_;
}
v_reusejp_425_:
{
lean_object* v___x_427_; lean_object* v___x_428_; 
v___x_427_ = lean_st_ref_put(v___y_396_, v___x_426_);
v___x_428_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_428_, 0, v___x_421_);
return v___x_428_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0___redArg___boxed(lean_object* v_mvarId_433_, lean_object* v_val_434_, lean_object* v___y_435_, lean_object* v___y_436_){
_start:
{
lean_object* v_res_437_; 
v_res_437_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0___redArg(v_mvarId_433_, v_val_434_, v___y_435_);
lean_dec(v___y_435_);
return v_res_437_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__3(size_t v_sz_438_, size_t v_i_439_, lean_object* v_bs_440_){
_start:
{
uint8_t v___x_441_; 
v___x_441_ = lean_usize_dec_lt(v_i_439_, v_sz_438_);
if (v___x_441_ == 0)
{
return v_bs_440_;
}
else
{
lean_object* v_v_442_; lean_object* v___x_443_; lean_object* v_bs_x27_444_; lean_object* v___x_445_; size_t v___x_446_; size_t v___x_447_; lean_object* v___x_448_; 
v_v_442_ = lean_array_uget(v_bs_440_, v_i_439_);
v___x_443_ = lean_unsigned_to_nat(0u);
v_bs_x27_444_ = lean_array_uset(v_bs_440_, v_i_439_, v___x_443_);
v___x_445_ = l_Lean_mkFVar(v_v_442_);
v___x_446_ = ((size_t)1ULL);
v___x_447_ = lean_usize_add(v_i_439_, v___x_446_);
v___x_448_ = lean_array_uset(v_bs_x27_444_, v_i_439_, v___x_445_);
v_i_439_ = v___x_447_;
v_bs_440_ = v___x_448_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__3___boxed(lean_object* v_sz_450_, lean_object* v_i_451_, lean_object* v_bs_452_){
_start:
{
size_t v_sz_boxed_453_; size_t v_i_boxed_454_; lean_object* v_res_455_; 
v_sz_boxed_453_ = lean_unbox_usize(v_sz_450_);
lean_dec(v_sz_450_);
v_i_boxed_454_ = lean_unbox_usize(v_i_451_);
lean_dec(v_i_451_);
v_res_455_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__3(v_sz_boxed_453_, v_i_boxed_454_, v_bs_452_);
return v_res_455_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1_spec__2(lean_object* v_msgData_456_, lean_object* v___y_457_, lean_object* v___y_458_, lean_object* v___y_459_, lean_object* v___y_460_){
_start:
{
lean_object* v___x_462_; lean_object* v_env_463_; uint8_t v___x_464_; lean_object* v_env_465_; lean_object* v___x_466_; lean_object* v_toCold_467_; lean_object* v_mctx_468_; lean_object* v_lctx_469_; lean_object* v_options_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; 
v___x_462_ = lean_st_ref_get(v___y_460_);
v_env_463_ = lean_ctor_get(v___x_462_, 0);
lean_inc_ref(v_env_463_);
lean_dec(v___x_462_);
v___x_464_ = 0;
v_env_465_ = l_Lean_Environment_setRecordingDeps(v_env_463_, v___x_464_);
v___x_466_ = lean_st_ref_get(v___y_458_);
v_toCold_467_ = lean_ctor_get(v___y_459_, 0);
v_mctx_468_ = lean_ctor_get(v___x_466_, 0);
lean_inc_ref(v_mctx_468_);
lean_dec(v___x_466_);
v_lctx_469_ = lean_ctor_get(v___y_457_, 2);
v_options_470_ = lean_ctor_get(v_toCold_467_, 2);
lean_inc_ref(v_options_470_);
lean_inc_ref(v_lctx_469_);
v___x_471_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_471_, 0, v_env_465_);
lean_ctor_set(v___x_471_, 1, v_mctx_468_);
lean_ctor_set(v___x_471_, 2, v_lctx_469_);
lean_ctor_set(v___x_471_, 3, v_options_470_);
v___x_472_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_472_, 0, v___x_471_);
lean_ctor_set(v___x_472_, 1, v_msgData_456_);
v___x_473_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_473_, 0, v___x_472_);
return v___x_473_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1_spec__2___boxed(lean_object* v_msgData_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_){
_start:
{
lean_object* v_res_480_; 
v_res_480_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1_spec__2(v_msgData_474_, v___y_475_, v___y_476_, v___y_477_, v___y_478_);
lean_dec(v___y_478_);
lean_dec_ref(v___y_477_);
lean_dec(v___y_476_);
lean_dec_ref(v___y_475_);
return v_res_480_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1(lean_object* v_cls_484_, lean_object* v_msg_485_, lean_object* v___y_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_){
_start:
{
lean_object* v_ref_491_; lean_object* v___x_492_; lean_object* v_a_493_; lean_object* v___x_495_; uint8_t v_isShared_496_; uint8_t v_isSharedCheck_538_; 
v_ref_491_ = lean_ctor_get(v___y_488_, 2);
v___x_492_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1_spec__2(v_msg_485_, v___y_486_, v___y_487_, v___y_488_, v___y_489_);
v_a_493_ = lean_ctor_get(v___x_492_, 0);
v_isSharedCheck_538_ = !lean_is_exclusive(v___x_492_);
if (v_isSharedCheck_538_ == 0)
{
v___x_495_ = v___x_492_;
v_isShared_496_ = v_isSharedCheck_538_;
goto v_resetjp_494_;
}
else
{
lean_inc(v_a_493_);
lean_dec(v___x_492_);
v___x_495_ = lean_box(0);
v_isShared_496_ = v_isSharedCheck_538_;
goto v_resetjp_494_;
}
v_resetjp_494_:
{
lean_object* v___x_497_; lean_object* v_traceState_498_; lean_object* v_env_499_; lean_object* v_nextMacroScope_500_; lean_object* v_ngen_501_; lean_object* v_auxDeclNGen_502_; lean_object* v_cache_503_; lean_object* v_recordedDeps_504_; lean_object* v_messages_505_; lean_object* v_infoState_506_; lean_object* v_snapshotTasks_507_; lean_object* v___x_509_; uint8_t v_isShared_510_; uint8_t v_isSharedCheck_537_; 
v___x_497_ = lean_st_ref_take(v___y_489_);
v_traceState_498_ = lean_ctor_get(v___x_497_, 4);
v_env_499_ = lean_ctor_get(v___x_497_, 0);
v_nextMacroScope_500_ = lean_ctor_get(v___x_497_, 1);
v_ngen_501_ = lean_ctor_get(v___x_497_, 2);
v_auxDeclNGen_502_ = lean_ctor_get(v___x_497_, 3);
v_cache_503_ = lean_ctor_get(v___x_497_, 5);
v_recordedDeps_504_ = lean_ctor_get(v___x_497_, 6);
v_messages_505_ = lean_ctor_get(v___x_497_, 7);
v_infoState_506_ = lean_ctor_get(v___x_497_, 8);
v_snapshotTasks_507_ = lean_ctor_get(v___x_497_, 9);
v_isSharedCheck_537_ = !lean_is_exclusive(v___x_497_);
if (v_isSharedCheck_537_ == 0)
{
v___x_509_ = v___x_497_;
v_isShared_510_ = v_isSharedCheck_537_;
goto v_resetjp_508_;
}
else
{
lean_inc(v_snapshotTasks_507_);
lean_inc(v_infoState_506_);
lean_inc(v_messages_505_);
lean_inc(v_recordedDeps_504_);
lean_inc(v_cache_503_);
lean_inc(v_traceState_498_);
lean_inc(v_auxDeclNGen_502_);
lean_inc(v_ngen_501_);
lean_inc(v_nextMacroScope_500_);
lean_inc(v_env_499_);
lean_dec(v___x_497_);
v___x_509_ = lean_box(0);
v_isShared_510_ = v_isSharedCheck_537_;
goto v_resetjp_508_;
}
v_resetjp_508_:
{
uint64_t v_tid_511_; lean_object* v_traces_512_; lean_object* v___x_514_; uint8_t v_isShared_515_; uint8_t v_isSharedCheck_536_; 
v_tid_511_ = lean_ctor_get_uint64(v_traceState_498_, sizeof(void*)*1);
v_traces_512_ = lean_ctor_get(v_traceState_498_, 0);
v_isSharedCheck_536_ = !lean_is_exclusive(v_traceState_498_);
if (v_isSharedCheck_536_ == 0)
{
v___x_514_ = v_traceState_498_;
v_isShared_515_ = v_isSharedCheck_536_;
goto v_resetjp_513_;
}
else
{
lean_inc(v_traces_512_);
lean_dec(v_traceState_498_);
v___x_514_ = lean_box(0);
v_isShared_515_ = v_isSharedCheck_536_;
goto v_resetjp_513_;
}
v_resetjp_513_:
{
lean_object* v___x_516_; lean_object* v___x_517_; double v___x_518_; uint8_t v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_527_; 
v___x_516_ = lean_box(0);
v___x_517_ = lean_box(0);
v___x_518_ = lean_float_of_bits(0ULL);
v___x_519_ = 0;
v___x_520_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___closed__0));
v___x_521_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_521_, 0, v_cls_484_);
lean_ctor_set(v___x_521_, 1, v___x_517_);
lean_ctor_set(v___x_521_, 2, v___x_520_);
lean_ctor_set_float(v___x_521_, sizeof(void*)*3, v___x_518_);
lean_ctor_set_float(v___x_521_, sizeof(void*)*3 + 8, v___x_518_);
lean_ctor_set_uint8(v___x_521_, sizeof(void*)*3 + 16, v___x_519_);
v___x_522_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___closed__1));
v___x_523_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_523_, 0, v___x_521_);
lean_ctor_set(v___x_523_, 1, v_a_493_);
lean_ctor_set(v___x_523_, 2, v___x_522_);
lean_inc(v_ref_491_);
v___x_524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_524_, 0, v_ref_491_);
lean_ctor_set(v___x_524_, 1, v___x_523_);
v___x_525_ = l_Lean_PersistentArray_push___redArg(v_traces_512_, v___x_524_);
if (v_isShared_515_ == 0)
{
lean_ctor_set(v___x_514_, 0, v___x_525_);
v___x_527_ = v___x_514_;
goto v_reusejp_526_;
}
else
{
lean_object* v_reuseFailAlloc_535_; 
v_reuseFailAlloc_535_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_535_, 0, v___x_525_);
lean_ctor_set_uint64(v_reuseFailAlloc_535_, sizeof(void*)*1, v_tid_511_);
v___x_527_ = v_reuseFailAlloc_535_;
goto v_reusejp_526_;
}
v_reusejp_526_:
{
lean_object* v___x_529_; 
if (v_isShared_510_ == 0)
{
lean_ctor_set(v___x_509_, 4, v___x_527_);
v___x_529_ = v___x_509_;
goto v_reusejp_528_;
}
else
{
lean_object* v_reuseFailAlloc_534_; 
v_reuseFailAlloc_534_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_534_, 0, v_env_499_);
lean_ctor_set(v_reuseFailAlloc_534_, 1, v_nextMacroScope_500_);
lean_ctor_set(v_reuseFailAlloc_534_, 2, v_ngen_501_);
lean_ctor_set(v_reuseFailAlloc_534_, 3, v_auxDeclNGen_502_);
lean_ctor_set(v_reuseFailAlloc_534_, 4, v___x_527_);
lean_ctor_set(v_reuseFailAlloc_534_, 5, v_cache_503_);
lean_ctor_set(v_reuseFailAlloc_534_, 6, v_recordedDeps_504_);
lean_ctor_set(v_reuseFailAlloc_534_, 7, v_messages_505_);
lean_ctor_set(v_reuseFailAlloc_534_, 8, v_infoState_506_);
lean_ctor_set(v_reuseFailAlloc_534_, 9, v_snapshotTasks_507_);
v___x_529_ = v_reuseFailAlloc_534_;
goto v_reusejp_528_;
}
v_reusejp_528_:
{
lean_object* v___x_530_; lean_object* v___x_532_; 
v___x_530_ = lean_st_ref_put(v___y_489_, v___x_529_);
if (v_isShared_496_ == 0)
{
lean_ctor_set(v___x_495_, 0, v___x_516_);
v___x_532_ = v___x_495_;
goto v_reusejp_531_;
}
else
{
lean_object* v_reuseFailAlloc_533_; 
v_reuseFailAlloc_533_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_533_, 0, v___x_516_);
v___x_532_ = v_reuseFailAlloc_533_;
goto v_reusejp_531_;
}
v_reusejp_531_:
{
return v___x_532_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___boxed(lean_object* v_cls_539_, lean_object* v_msg_540_, lean_object* v___y_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_){
_start:
{
lean_object* v_res_546_; 
v_res_546_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1(v_cls_539_, v_msg_540_, v___y_541_, v___y_542_, v___y_543_, v___y_544_);
lean_dec(v___y_544_);
lean_dec_ref(v___y_543_);
lean_dec(v___y_542_);
lean_dec_ref(v___y_541_);
return v_res_546_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__5(void){
_start:
{
lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; 
v___x_556_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__2));
v___x_557_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__4));
v___x_558_ = l_Lean_Name_append(v___x_557_, v___x_556_);
return v___x_558_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__7(void){
_start:
{
lean_object* v___x_560_; lean_object* v___x_561_; 
v___x_560_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__6));
v___x_561_ = l_Lean_stringToMessageData(v___x_560_);
return v___x_561_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__9(void){
_start:
{
lean_object* v___x_563_; lean_object* v___x_564_; 
v___x_563_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__8));
v___x_564_ = l_Lean_stringToMessageData(v___x_563_);
return v___x_564_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__11(void){
_start:
{
lean_object* v___x_566_; lean_object* v___x_567_; 
v___x_566_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__10));
v___x_567_ = l_Lean_stringToMessageData(v___x_566_);
return v___x_567_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__15(void){
_start:
{
lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; 
v___x_571_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__14));
v___x_572_ = lean_unsigned_to_nat(15u);
v___x_573_ = lean_unsigned_to_nat(120u);
v___x_574_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__13));
v___x_575_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__12));
v___x_576_ = l_mkPanicMessageWithDecl(v___x_575_, v___x_574_, v___x_573_, v___x_572_, v___x_571_);
return v___x_576_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop(lean_object* v_mvarId_577_, lean_object* v_givenNames_578_, lean_object* v_recursorInfo_579_, lean_object* v_reverted_580_, lean_object* v_major_581_, lean_object* v_indices_582_, lean_object* v_baseSubst_583_, lean_object* v_initialArity_584_, lean_object* v_numMinors_585_, lean_object* v_pos_586_, lean_object* v_minorIdx_587_, lean_object* v_recursor_588_, lean_object* v_recursorType_589_, uint8_t v_consumedMajor_590_, lean_object* v_subgoals_591_, lean_object* v_a_592_, lean_object* v_a_593_, lean_object* v_a_594_, lean_object* v_a_595_){
_start:
{
lean_object* v___y_598_; lean_object* v___y_599_; lean_object* v___y_600_; lean_object* v___y_601_; lean_object* v___x_654_; 
v___x_654_ = l_Lean_Meta_whnfForall(v_recursorType_589_, v_a_592_, v_a_593_, v_a_594_, v_a_595_);
if (lean_ptr_tag(v___x_654_) == 0)
{
lean_object* v_a_655_; uint8_t v___x_669_; 
v_a_655_ = lean_ctor_get(v___x_654_, 0);
lean_inc(v_a_655_);
lean_dec_ref_known(v___x_654_, 1);
v___x_669_ = l_Lean_Expr_isForall(v_a_655_);
if (v___x_669_ == 0)
{
lean_dec(v_a_655_);
lean_dec(v_minorIdx_587_);
lean_dec(v_pos_586_);
lean_dec(v_baseSubst_583_);
lean_dec_ref(v_major_581_);
goto v___jp_656_;
}
else
{
lean_object* v_numArgs_670_; uint8_t v___x_671_; lean_object* v___y_673_; lean_object* v___y_674_; lean_object* v___y_675_; lean_object* v___y_676_; lean_object* v___y_677_; lean_object* v___y_678_; lean_object* v___y_679_; lean_object* v___y_680_; lean_object* v___y_681_; lean_object* v___y_682_; lean_object* v___y_683_; uint8_t v___y_684_; lean_object* v___y_685_; lean_object* v___y_686_; uint8_t v___y_687_; lean_object* v___y_723_; lean_object* v___y_724_; lean_object* v___y_725_; lean_object* v___y_726_; lean_object* v___y_727_; lean_object* v___y_728_; uint8_t v___y_729_; lean_object* v___y_730_; lean_object* v___y_731_; lean_object* v___y_732_; lean_object* v___y_733_; lean_object* v___y_734_; lean_object* v___y_735_; lean_object* v___y_736_; lean_object* v___y_754_; lean_object* v___y_755_; lean_object* v___y_756_; lean_object* v___y_757_; lean_object* v___y_758_; lean_object* v___y_759_; lean_object* v___y_760_; lean_object* v___y_761_; uint8_t v___y_762_; lean_object* v___y_763_; lean_object* v___y_764_; lean_object* v___y_765_; lean_object* v___y_766_; lean_object* v___y_810_; lean_object* v___y_811_; uint8_t v___y_812_; lean_object* v___y_813_; lean_object* v___y_814_; lean_object* v___y_815_; lean_object* v___y_816_; lean_object* v___y_817_; lean_object* v___y_818_; lean_object* v___y_830_; lean_object* v___y_831_; lean_object* v___y_832_; lean_object* v___y_833_; lean_object* v___y_834_; lean_object* v___y_835_; lean_object* v___y_836_; uint8_t v___y_837_; lean_object* v___y_853_; uint8_t v___y_854_; lean_object* v___y_855_; lean_object* v___y_856_; lean_object* v___y_857_; lean_object* v___y_858_; lean_object* v___y_859_; lean_object* v___y_860_; 
v_numArgs_670_ = lean_ctor_get(v_recursorInfo_579_, 3);
v___x_671_ = lean_nat_dec_lt(v_pos_586_, v_numArgs_670_);
if (v___x_671_ == 0)
{
lean_dec(v_a_655_);
lean_dec(v_minorIdx_587_);
lean_dec(v_pos_586_);
lean_dec(v_baseSubst_583_);
lean_dec_ref(v_major_581_);
goto v___jp_656_;
}
else
{
lean_object* v___x_920_; uint8_t v___x_921_; 
v___x_920_ = l_Lean_Meta_RecursorInfo_firstIndexPos(v_recursorInfo_579_);
v___x_921_ = lean_nat_dec_eq(v_pos_586_, v___x_920_);
lean_dec(v___x_920_);
if (v___x_921_ == 0)
{
lean_object* v___x_922_; 
lean_inc(v_mvarId_577_);
v___x_922_ = l_Lean_MVarId_getTag(v_mvarId_577_, v_a_592_, v_a_593_, v_a_594_, v_a_595_);
if (lean_ptr_tag(v___x_922_) == 0)
{
lean_object* v_a_923_; lean_object* v___y_925_; lean_object* v___y_926_; lean_object* v___y_927_; lean_object* v___y_928_; uint8_t v___x_939_; 
v_a_923_ = lean_ctor_get(v___x_922_, 0);
lean_inc(v_a_923_);
lean_dec_ref_known(v___x_922_, 1);
v___x_939_ = lean_nat_dec_le(v_numMinors_585_, v_minorIdx_587_);
if (v___x_939_ == 0)
{
v___y_925_ = v_a_592_;
v___y_926_ = v_a_593_;
v___y_927_ = v_a_594_;
v___y_928_ = v_a_595_;
goto v___jp_924_;
}
else
{
lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; 
v___x_940_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__1));
lean_inc(v_mvarId_577_);
v___x_941_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_941_, 0, v_mvarId_577_);
v___x_942_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9);
v___x_943_ = l_Lean_Meta_throwTacticEx___redArg(v___x_940_, v___x_941_, v___x_942_, v_a_592_, v_a_593_, v_a_594_, v_a_595_);
if (lean_ptr_tag(v___x_943_) == 0)
{
lean_dec_ref_known(v___x_943_, 1);
v___y_925_ = v_a_592_;
v___y_926_ = v_a_593_;
v___y_927_ = v_a_594_;
v___y_928_ = v_a_595_;
goto v___jp_924_;
}
else
{
lean_object* v_a_944_; lean_object* v___x_946_; uint8_t v_isShared_947_; uint8_t v_isSharedCheck_951_; 
lean_dec(v_a_923_);
lean_dec(v_a_655_);
lean_dec_ref(v_subgoals_591_);
lean_dec_ref(v_recursor_588_);
lean_dec(v_minorIdx_587_);
lean_dec(v_pos_586_);
lean_dec(v_baseSubst_583_);
lean_dec_ref(v_major_581_);
lean_dec(v_mvarId_577_);
v_a_944_ = lean_ctor_get(v___x_943_, 0);
v_isSharedCheck_951_ = !lean_is_exclusive(v___x_943_);
if (v_isSharedCheck_951_ == 0)
{
v___x_946_ = v___x_943_;
v_isShared_947_ = v_isSharedCheck_951_;
goto v_resetjp_945_;
}
else
{
lean_inc(v_a_944_);
lean_dec(v___x_943_);
v___x_946_ = lean_box(0);
v_isShared_947_ = v_isSharedCheck_951_;
goto v_resetjp_945_;
}
v_resetjp_945_:
{
lean_object* v___x_949_; 
if (v_isShared_947_ == 0)
{
v___x_949_ = v___x_946_;
goto v_reusejp_948_;
}
else
{
lean_object* v_reuseFailAlloc_950_; 
v_reuseFailAlloc_950_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_950_, 0, v_a_944_);
v___x_949_ = v_reuseFailAlloc_950_;
goto v_reusejp_948_;
}
v_reusejp_948_:
{
return v___x_949_;
}
}
}
}
v___jp_924_:
{
if (lean_obj_tag(v_a_655_) == 7)
{
lean_object* v_binderName_929_; lean_object* v_binderType_930_; uint8_t v_binderInfo_931_; lean_object* v___x_932_; lean_object* v___x_933_; uint8_t v___x_934_; 
v_binderName_929_ = lean_ctor_get(v_a_655_, 0);
v_binderType_930_ = lean_ctor_get(v_a_655_, 1);
v_binderInfo_931_ = lean_ctor_get_uint8(v_a_655_, sizeof(void*)*3 + 8);
v___x_932_ = l_Lean_Expr_headBeta(v_binderType_930_);
v___x_933_ = lean_unsigned_to_nat(1u);
v___x_934_ = lean_nat_dec_eq(v_numMinors_585_, v___x_933_);
if (v___x_934_ == 0)
{
lean_object* v___x_935_; lean_object* v___x_936_; 
v___x_935_ = l_Lean_Name_eraseMacroScopes(v_binderName_929_);
v___x_936_ = l_Lean_Name_append(v_a_923_, v___x_935_);
v___y_853_ = v___y_927_;
v___y_854_ = v_binderInfo_931_;
v___y_855_ = v___x_932_;
v___y_856_ = v___y_928_;
v___y_857_ = v___y_925_;
v___y_858_ = v___y_926_;
v___y_859_ = v___x_933_;
v___y_860_ = v___x_936_;
goto v___jp_852_;
}
else
{
v___y_853_ = v___y_927_;
v___y_854_ = v_binderInfo_931_;
v___y_855_ = v___x_932_;
v___y_856_ = v___y_928_;
v___y_857_ = v___y_925_;
v___y_858_ = v___y_926_;
v___y_859_ = v___x_933_;
v___y_860_ = v_a_923_;
goto v___jp_852_;
}
}
else
{
lean_object* v___x_937_; lean_object* v___x_938_; 
lean_dec(v_a_923_);
lean_dec(v_a_655_);
lean_dec_ref(v_subgoals_591_);
lean_dec_ref(v_recursor_588_);
lean_dec(v_minorIdx_587_);
lean_dec(v_pos_586_);
lean_dec(v_baseSubst_583_);
lean_dec_ref(v_major_581_);
lean_dec(v_mvarId_577_);
v___x_937_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__15, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__15_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__15);
v___x_938_ = l_panic___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__4(v___x_937_, v___y_925_, v___y_926_, v___y_927_, v___y_928_);
return v___x_938_;
}
}
}
else
{
lean_object* v_a_952_; lean_object* v___x_954_; uint8_t v_isShared_955_; uint8_t v_isSharedCheck_959_; 
lean_dec(v_a_655_);
lean_dec_ref(v_subgoals_591_);
lean_dec_ref(v_recursor_588_);
lean_dec(v_minorIdx_587_);
lean_dec(v_pos_586_);
lean_dec(v_baseSubst_583_);
lean_dec_ref(v_major_581_);
lean_dec(v_mvarId_577_);
v_a_952_ = lean_ctor_get(v___x_922_, 0);
v_isSharedCheck_959_ = !lean_is_exclusive(v___x_922_);
if (v_isSharedCheck_959_ == 0)
{
v___x_954_ = v___x_922_;
v_isShared_955_ = v_isSharedCheck_959_;
goto v_resetjp_953_;
}
else
{
lean_inc(v_a_952_);
lean_dec(v___x_922_);
v___x_954_ = lean_box(0);
v_isShared_955_ = v_isSharedCheck_959_;
goto v_resetjp_953_;
}
v_resetjp_953_:
{
lean_object* v___x_957_; 
if (v_isShared_955_ == 0)
{
v___x_957_ = v___x_954_;
goto v_reusejp_956_;
}
else
{
lean_object* v_reuseFailAlloc_958_; 
v_reuseFailAlloc_958_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_958_, 0, v_a_952_);
v___x_957_ = v_reuseFailAlloc_958_;
goto v_reusejp_956_;
}
v_reusejp_956_:
{
return v___x_957_;
}
}
}
}
else
{
lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v_fst_963_; lean_object* v_snd_964_; uint8_t v___x_980_; 
v___x_960_ = lean_unsigned_to_nat(0u);
v___x_961_ = lean_array_get_size(v_indices_582_);
v___x_980_ = lean_nat_dec_lt(v___x_960_, v___x_961_);
if (v___x_980_ == 0)
{
v_fst_963_ = v_recursor_588_;
v_snd_964_ = v_a_655_;
goto v___jp_962_;
}
else
{
lean_object* v___x_981_; size_t v___x_982_; size_t v___x_983_; lean_object* v___x_984_; 
v___x_981_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_981_, 0, v_recursor_588_);
lean_ctor_set(v___x_981_, 1, v_a_655_);
v___x_982_ = ((size_t)0ULL);
v___x_983_ = lean_usize_of_nat(v___x_961_);
lean_inc(v_mvarId_577_);
v___x_984_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__5(v_mvarId_577_, v_indices_582_, v___x_982_, v___x_983_, v___x_981_, v_a_592_, v_a_593_, v_a_594_, v_a_595_);
if (lean_ptr_tag(v___x_984_) == 0)
{
lean_object* v_a_985_; lean_object* v_fst_986_; lean_object* v_snd_987_; 
v_a_985_ = lean_ctor_get(v___x_984_, 0);
lean_inc(v_a_985_);
lean_dec_ref_known(v___x_984_, 1);
v_fst_986_ = lean_ctor_get(v_a_985_, 0);
lean_inc(v_fst_986_);
v_snd_987_ = lean_ctor_get(v_a_985_, 1);
lean_inc(v_snd_987_);
lean_dec(v_a_985_);
v_fst_963_ = v_fst_986_;
v_snd_964_ = v_snd_987_;
goto v___jp_962_;
}
else
{
lean_object* v_a_988_; lean_object* v___x_990_; uint8_t v_isShared_991_; uint8_t v_isSharedCheck_995_; 
lean_dec_ref(v_subgoals_591_);
lean_dec(v_minorIdx_587_);
lean_dec(v_pos_586_);
lean_dec(v_baseSubst_583_);
lean_dec_ref(v_major_581_);
lean_dec(v_mvarId_577_);
v_a_988_ = lean_ctor_get(v___x_984_, 0);
v_isSharedCheck_995_ = !lean_is_exclusive(v___x_984_);
if (v_isSharedCheck_995_ == 0)
{
v___x_990_ = v___x_984_;
v_isShared_991_ = v_isSharedCheck_995_;
goto v_resetjp_989_;
}
else
{
lean_inc(v_a_988_);
lean_dec(v___x_984_);
v___x_990_ = lean_box(0);
v_isShared_991_ = v_isSharedCheck_995_;
goto v_resetjp_989_;
}
v_resetjp_989_:
{
lean_object* v___x_993_; 
if (v_isShared_991_ == 0)
{
v___x_993_ = v___x_990_;
goto v_reusejp_992_;
}
else
{
lean_object* v_reuseFailAlloc_994_; 
v_reuseFailAlloc_994_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_994_, 0, v_a_988_);
v___x_993_ = v_reuseFailAlloc_994_;
goto v_reusejp_992_;
}
v_reusejp_992_:
{
return v___x_993_;
}
}
}
}
v___jp_962_:
{
lean_object* v___x_965_; lean_object* v___x_966_; 
lean_inc_ref(v_major_581_);
v___x_965_ = l_Lean_Expr_app___override(v_fst_963_, v_major_581_);
lean_inc(v_mvarId_577_);
v___x_966_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTypeBody(v_mvarId_577_, v_snd_964_, v_major_581_, v_a_592_, v_a_593_, v_a_594_, v_a_595_);
if (lean_ptr_tag(v___x_966_) == 0)
{
lean_object* v_a_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; 
v_a_967_ = lean_ctor_get(v___x_966_, 0);
lean_inc(v_a_967_);
lean_dec_ref_known(v___x_966_, 1);
v___x_968_ = lean_unsigned_to_nat(1u);
v___x_969_ = lean_nat_add(v_pos_586_, v___x_968_);
lean_dec(v_pos_586_);
v___x_970_ = lean_nat_add(v___x_969_, v___x_961_);
lean_dec(v___x_969_);
v_pos_586_ = v___x_970_;
v_recursor_588_ = v___x_965_;
v_recursorType_589_ = v_a_967_;
v_consumedMajor_590_ = v___x_669_;
goto _start;
}
else
{
lean_object* v_a_972_; lean_object* v___x_974_; uint8_t v_isShared_975_; uint8_t v_isSharedCheck_979_; 
lean_dec_ref(v___x_965_);
lean_dec_ref(v_subgoals_591_);
lean_dec(v_minorIdx_587_);
lean_dec(v_pos_586_);
lean_dec(v_baseSubst_583_);
lean_dec_ref(v_major_581_);
lean_dec(v_mvarId_577_);
v_a_972_ = lean_ctor_get(v___x_966_, 0);
v_isSharedCheck_979_ = !lean_is_exclusive(v___x_966_);
if (v_isSharedCheck_979_ == 0)
{
v___x_974_ = v___x_966_;
v_isShared_975_ = v_isSharedCheck_979_;
goto v_resetjp_973_;
}
else
{
lean_inc(v_a_972_);
lean_dec(v___x_966_);
v___x_974_ = lean_box(0);
v_isShared_975_ = v_isSharedCheck_979_;
goto v_resetjp_973_;
}
v_resetjp_973_:
{
lean_object* v___x_977_; 
if (v_isShared_975_ == 0)
{
v___x_977_ = v___x_974_;
goto v_reusejp_976_;
}
else
{
lean_object* v_reuseFailAlloc_978_; 
v_reuseFailAlloc_978_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_978_, 0, v_a_972_);
v___x_977_ = v_reuseFailAlloc_978_;
goto v_reusejp_976_;
}
v_reusejp_976_:
{
return v___x_977_;
}
}
}
}
}
}
v___jp_672_:
{
lean_object* v___x_688_; 
v___x_688_ = l_Lean_Meta_introNCore(v___y_682_, v___y_673_, v___y_677_, v___y_687_, v___y_684_, v___y_685_, v___y_679_, v___y_674_, v___y_680_);
if (lean_ptr_tag(v___x_688_) == 0)
{
lean_object* v_a_689_; lean_object* v_fst_690_; lean_object* v_snd_691_; lean_object* v___x_692_; lean_object* v___x_693_; 
v_a_689_ = lean_ctor_get(v___x_688_, 0);
lean_inc(v_a_689_);
lean_dec_ref_known(v___x_688_, 1);
v_fst_690_ = lean_ctor_get(v_a_689_, 0);
lean_inc(v_fst_690_);
v_snd_691_ = lean_ctor_get(v_a_689_, 1);
lean_inc(v_snd_691_);
lean_dec(v_a_689_);
v___x_692_ = lean_box(0);
v___x_693_ = l_Lean_Meta_introNCore(v_snd_691_, v___y_683_, v___x_692_, v___y_684_, v___x_671_, v___y_685_, v___y_679_, v___y_674_, v___y_680_);
if (lean_ptr_tag(v___x_693_) == 0)
{
lean_object* v_a_694_; lean_object* v_fst_695_; lean_object* v_snd_696_; lean_object* v___x_697_; size_t v_sz_698_; size_t v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; 
v_a_694_ = lean_ctor_get(v___x_693_, 0);
lean_inc(v_a_694_);
lean_dec_ref_known(v___x_693_, 1);
v_fst_695_ = lean_ctor_get(v_a_694_, 0);
lean_inc(v_fst_695_);
v_snd_696_ = lean_ctor_get(v_a_694_, 1);
lean_inc(v_snd_696_);
lean_dec(v_a_694_);
lean_inc(v_baseSubst_583_);
lean_inc(v___y_681_);
v___x_697_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__2___redArg(v___y_675_, v_reverted_580_, v_fst_695_, v___y_681_, v___y_681_, v_baseSubst_583_);
lean_dec(v___y_681_);
lean_dec(v_fst_695_);
lean_dec(v___y_675_);
v_sz_698_ = lean_array_size(v_fst_690_);
v___x_699_ = ((size_t)0ULL);
v___x_700_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__3(v_sz_698_, v___x_699_, v_fst_690_);
v___x_701_ = lean_nat_add(v_pos_586_, v___y_686_);
lean_dec(v_pos_586_);
v___x_702_ = lean_nat_add(v_minorIdx_587_, v___y_686_);
lean_dec(v_minorIdx_587_);
v___x_703_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_703_, 0, v_snd_696_);
lean_ctor_set(v___x_703_, 1, v___x_700_);
lean_ctor_set(v___x_703_, 2, v___x_697_);
v___x_704_ = lean_array_push(v_subgoals_591_, v___x_703_);
v_pos_586_ = v___x_701_;
v_minorIdx_587_ = v___x_702_;
v_recursor_588_ = v___y_676_;
v_recursorType_589_ = v___y_678_;
v_subgoals_591_ = v___x_704_;
v_a_592_ = v___y_685_;
v_a_593_ = v___y_679_;
v_a_594_ = v___y_674_;
v_a_595_ = v___y_680_;
goto _start;
}
else
{
lean_object* v_a_706_; lean_object* v___x_708_; uint8_t v_isShared_709_; uint8_t v_isSharedCheck_713_; 
lean_dec(v_fst_690_);
lean_dec(v___y_681_);
lean_dec_ref(v___y_678_);
lean_dec_ref(v___y_676_);
lean_dec(v___y_675_);
lean_dec_ref(v_subgoals_591_);
lean_dec(v_minorIdx_587_);
lean_dec(v_pos_586_);
lean_dec(v_baseSubst_583_);
lean_dec_ref(v_major_581_);
lean_dec(v_mvarId_577_);
v_a_706_ = lean_ctor_get(v___x_693_, 0);
v_isSharedCheck_713_ = !lean_is_exclusive(v___x_693_);
if (v_isSharedCheck_713_ == 0)
{
v___x_708_ = v___x_693_;
v_isShared_709_ = v_isSharedCheck_713_;
goto v_resetjp_707_;
}
else
{
lean_inc(v_a_706_);
lean_dec(v___x_693_);
v___x_708_ = lean_box(0);
v_isShared_709_ = v_isSharedCheck_713_;
goto v_resetjp_707_;
}
v_resetjp_707_:
{
lean_object* v___x_711_; 
if (v_isShared_709_ == 0)
{
v___x_711_ = v___x_708_;
goto v_reusejp_710_;
}
else
{
lean_object* v_reuseFailAlloc_712_; 
v_reuseFailAlloc_712_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_712_, 0, v_a_706_);
v___x_711_ = v_reuseFailAlloc_712_;
goto v_reusejp_710_;
}
v_reusejp_710_:
{
return v___x_711_;
}
}
}
}
else
{
lean_object* v_a_714_; lean_object* v___x_716_; uint8_t v_isShared_717_; uint8_t v_isSharedCheck_721_; 
lean_dec(v___y_683_);
lean_dec(v___y_681_);
lean_dec_ref(v___y_678_);
lean_dec_ref(v___y_676_);
lean_dec(v___y_675_);
lean_dec_ref(v_subgoals_591_);
lean_dec(v_minorIdx_587_);
lean_dec(v_pos_586_);
lean_dec(v_baseSubst_583_);
lean_dec_ref(v_major_581_);
lean_dec(v_mvarId_577_);
v_a_714_ = lean_ctor_get(v___x_688_, 0);
v_isSharedCheck_721_ = !lean_is_exclusive(v___x_688_);
if (v_isSharedCheck_721_ == 0)
{
v___x_716_ = v___x_688_;
v_isShared_717_ = v_isSharedCheck_721_;
goto v_resetjp_715_;
}
else
{
lean_inc(v_a_714_);
lean_dec(v___x_688_);
v___x_716_ = lean_box(0);
v_isShared_717_ = v_isSharedCheck_721_;
goto v_resetjp_715_;
}
v_resetjp_715_:
{
lean_object* v___x_719_; 
if (v_isShared_717_ == 0)
{
v___x_719_ = v___x_716_;
goto v_reusejp_718_;
}
else
{
lean_object* v_reuseFailAlloc_720_; 
v_reuseFailAlloc_720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_720_, 0, v_a_714_);
v___x_719_ = v_reuseFailAlloc_720_;
goto v_reusejp_718_;
}
v_reusejp_718_:
{
return v___x_719_;
}
}
}
}
v___jp_722_:
{
lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; 
v___x_737_ = l_Lean_Expr_mvarId_x21(v___y_730_);
lean_dec_ref(v___y_730_);
v___x_738_ = l_Lean_Expr_fvarId_x21(v_major_581_);
v___x_739_ = l_Lean_MVarId_tryClear(v___x_737_, v___x_738_, v___y_733_, v___y_734_, v___y_735_, v___y_736_);
if (lean_ptr_tag(v___x_739_) == 0)
{
uint8_t v_explicit_740_; 
v_explicit_740_ = lean_ctor_get_uint8(v___y_727_, sizeof(void*)*1);
if (v_explicit_740_ == 0)
{
lean_object* v_a_741_; lean_object* v_varNames_742_; 
v_a_741_ = lean_ctor_get(v___x_739_, 0);
lean_inc(v_a_741_);
lean_dec_ref_known(v___x_739_, 1);
v_varNames_742_ = lean_ctor_get(v___y_727_, 0);
lean_inc(v_varNames_742_);
lean_dec_ref(v___y_727_);
v___y_673_ = v___y_724_;
v___y_674_ = v___y_735_;
v___y_675_ = v___y_731_;
v___y_676_ = v___y_723_;
v___y_677_ = v_varNames_742_;
v___y_678_ = v___y_726_;
v___y_679_ = v___y_734_;
v___y_680_ = v___y_736_;
v___y_681_ = v___y_725_;
v___y_682_ = v_a_741_;
v___y_683_ = v___y_728_;
v___y_684_ = v___y_729_;
v___y_685_ = v___y_733_;
v___y_686_ = v___y_732_;
v___y_687_ = v___x_671_;
goto v___jp_672_;
}
else
{
lean_object* v_a_743_; lean_object* v_varNames_744_; 
v_a_743_ = lean_ctor_get(v___x_739_, 0);
lean_inc(v_a_743_);
lean_dec_ref_known(v___x_739_, 1);
v_varNames_744_ = lean_ctor_get(v___y_727_, 0);
lean_inc(v_varNames_744_);
lean_dec_ref(v___y_727_);
v___y_673_ = v___y_724_;
v___y_674_ = v___y_735_;
v___y_675_ = v___y_731_;
v___y_676_ = v___y_723_;
v___y_677_ = v_varNames_744_;
v___y_678_ = v___y_726_;
v___y_679_ = v___y_734_;
v___y_680_ = v___y_736_;
v___y_681_ = v___y_725_;
v___y_682_ = v_a_743_;
v___y_683_ = v___y_728_;
v___y_684_ = v___y_729_;
v___y_685_ = v___y_733_;
v___y_686_ = v___y_732_;
v___y_687_ = v___y_729_;
goto v___jp_672_;
}
}
else
{
lean_object* v_a_745_; lean_object* v___x_747_; uint8_t v_isShared_748_; uint8_t v_isSharedCheck_752_; 
lean_dec(v___y_731_);
lean_dec(v___y_728_);
lean_dec_ref(v___y_727_);
lean_dec_ref(v___y_726_);
lean_dec(v___y_725_);
lean_dec(v___y_724_);
lean_dec_ref(v___y_723_);
lean_dec_ref(v_subgoals_591_);
lean_dec(v_minorIdx_587_);
lean_dec(v_pos_586_);
lean_dec(v_baseSubst_583_);
lean_dec_ref(v_major_581_);
lean_dec(v_mvarId_577_);
v_a_745_ = lean_ctor_get(v___x_739_, 0);
v_isSharedCheck_752_ = !lean_is_exclusive(v___x_739_);
if (v_isSharedCheck_752_ == 0)
{
v___x_747_ = v___x_739_;
v_isShared_748_ = v_isSharedCheck_752_;
goto v_resetjp_746_;
}
else
{
lean_inc(v_a_745_);
lean_dec(v___x_739_);
v___x_747_ = lean_box(0);
v_isShared_748_ = v_isSharedCheck_752_;
goto v_resetjp_746_;
}
v_resetjp_746_:
{
lean_object* v___x_750_; 
if (v_isShared_748_ == 0)
{
v___x_750_ = v___x_747_;
goto v_reusejp_749_;
}
else
{
lean_object* v_reuseFailAlloc_751_; 
v_reuseFailAlloc_751_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_751_, 0, v_a_745_);
v___x_750_ = v_reuseFailAlloc_751_;
goto v_reusejp_749_;
}
v_reusejp_749_:
{
return v___x_750_;
}
}
}
}
v___jp_753_:
{
lean_object* v___x_767_; 
v___x_767_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_760_, v___y_755_, v___y_758_, v___y_764_, v___y_757_, v___y_763_);
if (lean_ptr_tag(v___x_767_) == 0)
{
lean_object* v_a_768_; lean_object* v___x_769_; lean_object* v___x_770_; 
v_a_768_ = lean_ctor_get(v___x_767_, 0);
lean_inc_n(v_a_768_, 2);
lean_dec_ref_known(v___x_767_, 1);
v___x_769_ = l_Lean_Expr_app___override(v_recursor_588_, v_a_768_);
lean_inc(v_mvarId_577_);
v___x_770_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTypeBody(v_mvarId_577_, v_a_655_, v_a_768_, v___y_758_, v___y_764_, v___y_757_, v___y_763_);
if (lean_ptr_tag(v___x_770_) == 0)
{
lean_object* v_toCold_771_; lean_object* v_options_772_; uint8_t v_hasTrace_773_; 
v_toCold_771_ = lean_ctor_get(v___y_757_, 0);
v_options_772_ = lean_ctor_get(v_toCold_771_, 2);
v_hasTrace_773_ = lean_ctor_get_uint8(v_options_772_, sizeof(void*)*1);
if (v_hasTrace_773_ == 0)
{
lean_object* v_a_774_; 
v_a_774_ = lean_ctor_get(v___x_770_, 0);
lean_inc(v_a_774_);
lean_dec_ref_known(v___x_770_, 1);
v___y_723_ = v___x_769_;
v___y_724_ = v___y_754_;
v___y_725_ = v___y_759_;
v___y_726_ = v_a_774_;
v___y_727_ = v___y_766_;
v___y_728_ = v___y_761_;
v___y_729_ = v___y_762_;
v___y_730_ = v_a_768_;
v___y_731_ = v___y_756_;
v___y_732_ = v___y_765_;
v___y_733_ = v___y_758_;
v___y_734_ = v___y_764_;
v___y_735_ = v___y_757_;
v___y_736_ = v___y_763_;
goto v___jp_722_;
}
else
{
lean_object* v_a_775_; lean_object* v_inheritedTraceOptions_776_; lean_object* v___x_777_; lean_object* v___x_778_; uint8_t v___x_779_; 
v_a_775_ = lean_ctor_get(v___x_770_, 0);
lean_inc(v_a_775_);
lean_dec_ref_known(v___x_770_, 1);
v_inheritedTraceOptions_776_ = lean_ctor_get(v_toCold_771_, 11);
v___x_777_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__2));
v___x_778_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__5, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__5_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__5);
v___x_779_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_776_, v_options_772_, v___x_778_);
if (v___x_779_ == 0)
{
v___y_723_ = v___x_769_;
v___y_724_ = v___y_754_;
v___y_725_ = v___y_759_;
v___y_726_ = v_a_775_;
v___y_727_ = v___y_766_;
v___y_728_ = v___y_761_;
v___y_729_ = v___y_762_;
v___y_730_ = v_a_768_;
v___y_731_ = v___y_756_;
v___y_732_ = v___y_765_;
v___y_733_ = v___y_758_;
v___y_734_ = v___y_764_;
v___y_735_ = v___y_757_;
v___y_736_ = v___y_763_;
goto v___jp_722_;
}
else
{
lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; 
v___x_780_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__11, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__11_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__11);
v___x_781_ = l_Lean_Expr_fvarId_x21(v_major_581_);
v___x_782_ = l_Lean_MessageData_ofName(v___x_781_);
v___x_783_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_783_, 0, v___x_780_);
lean_ctor_set(v___x_783_, 1, v___x_782_);
v___x_784_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1(v___x_777_, v___x_783_, v___y_758_, v___y_764_, v___y_757_, v___y_763_);
if (lean_ptr_tag(v___x_784_) == 0)
{
lean_dec_ref_known(v___x_784_, 1);
v___y_723_ = v___x_769_;
v___y_724_ = v___y_754_;
v___y_725_ = v___y_759_;
v___y_726_ = v_a_775_;
v___y_727_ = v___y_766_;
v___y_728_ = v___y_761_;
v___y_729_ = v___y_762_;
v___y_730_ = v_a_768_;
v___y_731_ = v___y_756_;
v___y_732_ = v___y_765_;
v___y_733_ = v___y_758_;
v___y_734_ = v___y_764_;
v___y_735_ = v___y_757_;
v___y_736_ = v___y_763_;
goto v___jp_722_;
}
else
{
lean_object* v_a_785_; lean_object* v___x_787_; uint8_t v_isShared_788_; uint8_t v_isSharedCheck_792_; 
lean_dec(v_a_775_);
lean_dec_ref(v___x_769_);
lean_dec(v_a_768_);
lean_dec_ref(v___y_766_);
lean_dec(v___y_761_);
lean_dec(v___y_759_);
lean_dec(v___y_756_);
lean_dec(v___y_754_);
lean_dec_ref(v_subgoals_591_);
lean_dec(v_minorIdx_587_);
lean_dec(v_pos_586_);
lean_dec(v_baseSubst_583_);
lean_dec_ref(v_major_581_);
lean_dec(v_mvarId_577_);
v_a_785_ = lean_ctor_get(v___x_784_, 0);
v_isSharedCheck_792_ = !lean_is_exclusive(v___x_784_);
if (v_isSharedCheck_792_ == 0)
{
v___x_787_ = v___x_784_;
v_isShared_788_ = v_isSharedCheck_792_;
goto v_resetjp_786_;
}
else
{
lean_inc(v_a_785_);
lean_dec(v___x_784_);
v___x_787_ = lean_box(0);
v_isShared_788_ = v_isSharedCheck_792_;
goto v_resetjp_786_;
}
v_resetjp_786_:
{
lean_object* v___x_790_; 
if (v_isShared_788_ == 0)
{
v___x_790_ = v___x_787_;
goto v_reusejp_789_;
}
else
{
lean_object* v_reuseFailAlloc_791_; 
v_reuseFailAlloc_791_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_791_, 0, v_a_785_);
v___x_790_ = v_reuseFailAlloc_791_;
goto v_reusejp_789_;
}
v_reusejp_789_:
{
return v___x_790_;
}
}
}
}
}
}
else
{
lean_object* v_a_793_; lean_object* v___x_795_; uint8_t v_isShared_796_; uint8_t v_isSharedCheck_800_; 
lean_dec_ref(v___x_769_);
lean_dec(v_a_768_);
lean_dec_ref(v___y_766_);
lean_dec(v___y_761_);
lean_dec(v___y_759_);
lean_dec(v___y_756_);
lean_dec(v___y_754_);
lean_dec_ref(v_subgoals_591_);
lean_dec(v_minorIdx_587_);
lean_dec(v_pos_586_);
lean_dec(v_baseSubst_583_);
lean_dec_ref(v_major_581_);
lean_dec(v_mvarId_577_);
v_a_793_ = lean_ctor_get(v___x_770_, 0);
v_isSharedCheck_800_ = !lean_is_exclusive(v___x_770_);
if (v_isSharedCheck_800_ == 0)
{
v___x_795_ = v___x_770_;
v_isShared_796_ = v_isSharedCheck_800_;
goto v_resetjp_794_;
}
else
{
lean_inc(v_a_793_);
lean_dec(v___x_770_);
v___x_795_ = lean_box(0);
v_isShared_796_ = v_isSharedCheck_800_;
goto v_resetjp_794_;
}
v_resetjp_794_:
{
lean_object* v___x_798_; 
if (v_isShared_796_ == 0)
{
v___x_798_ = v___x_795_;
goto v_reusejp_797_;
}
else
{
lean_object* v_reuseFailAlloc_799_; 
v_reuseFailAlloc_799_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_799_, 0, v_a_793_);
v___x_798_ = v_reuseFailAlloc_799_;
goto v_reusejp_797_;
}
v_reusejp_797_:
{
return v___x_798_;
}
}
}
}
else
{
lean_object* v_a_801_; lean_object* v___x_803_; uint8_t v_isShared_804_; uint8_t v_isSharedCheck_808_; 
lean_dec_ref(v___y_766_);
lean_dec(v___y_761_);
lean_dec(v___y_759_);
lean_dec(v___y_756_);
lean_dec(v___y_754_);
lean_dec(v_a_655_);
lean_dec_ref(v_subgoals_591_);
lean_dec_ref(v_recursor_588_);
lean_dec(v_minorIdx_587_);
lean_dec(v_pos_586_);
lean_dec(v_baseSubst_583_);
lean_dec_ref(v_major_581_);
lean_dec(v_mvarId_577_);
v_a_801_ = lean_ctor_get(v___x_767_, 0);
v_isSharedCheck_808_ = !lean_is_exclusive(v___x_767_);
if (v_isSharedCheck_808_ == 0)
{
v___x_803_ = v___x_767_;
v_isShared_804_ = v_isSharedCheck_808_;
goto v_resetjp_802_;
}
else
{
lean_inc(v_a_801_);
lean_dec(v___x_767_);
v___x_803_ = lean_box(0);
v_isShared_804_ = v_isSharedCheck_808_;
goto v_resetjp_802_;
}
v_resetjp_802_:
{
lean_object* v___x_806_; 
if (v_isShared_804_ == 0)
{
v___x_806_ = v___x_803_;
goto v_reusejp_805_;
}
else
{
lean_object* v_reuseFailAlloc_807_; 
v_reuseFailAlloc_807_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_807_, 0, v_a_801_);
v___x_806_ = v_reuseFailAlloc_807_;
goto v_reusejp_805_;
}
v_reusejp_805_:
{
return v___x_806_;
}
}
}
}
v___jp_809_:
{
lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; uint8_t v___x_825_; 
v___x_819_ = lean_nat_sub(v___y_810_, v_initialArity_584_);
lean_dec(v___y_810_);
v___x_820_ = lean_array_get_size(v_reverted_580_);
v___x_821_ = lean_array_get_size(v_indices_582_);
v___x_822_ = lean_nat_sub(v___x_820_, v___x_821_);
v___x_823_ = lean_nat_sub(v___x_822_, v___y_814_);
lean_dec(v___x_822_);
v___x_824_ = lean_array_get_size(v_givenNames_578_);
v___x_825_ = lean_nat_dec_lt(v_minorIdx_587_, v___x_824_);
if (v___x_825_ == 0)
{
lean_object* v___x_826_; lean_object* v___x_827_; 
v___x_826_ = lean_box(0);
v___x_827_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_827_, 0, v___x_826_);
lean_ctor_set_uint8(v___x_827_, sizeof(void*)*1, v___x_825_);
v___y_754_ = v___x_819_;
v___y_755_ = v___y_813_;
v___y_756_ = v___x_821_;
v___y_757_ = v___y_817_;
v___y_758_ = v___y_815_;
v___y_759_ = v___x_820_;
v___y_760_ = v___y_811_;
v___y_761_ = v___x_823_;
v___y_762_ = v___y_812_;
v___y_763_ = v___y_818_;
v___y_764_ = v___y_816_;
v___y_765_ = v___y_814_;
v___y_766_ = v___x_827_;
goto v___jp_753_;
}
else
{
lean_object* v___x_828_; 
v___x_828_ = lean_array_fget_borrowed(v_givenNames_578_, v_minorIdx_587_);
lean_inc(v___x_828_);
v___y_754_ = v___x_819_;
v___y_755_ = v___y_813_;
v___y_756_ = v___x_821_;
v___y_757_ = v___y_817_;
v___y_758_ = v___y_815_;
v___y_759_ = v___x_820_;
v___y_760_ = v___y_811_;
v___y_761_ = v___x_823_;
v___y_762_ = v___y_812_;
v___y_763_ = v___y_818_;
v___y_764_ = v___y_816_;
v___y_765_ = v___y_814_;
v___y_766_ = v___x_828_;
goto v___jp_753_;
}
}
v___jp_829_:
{
lean_object* v___x_838_; uint8_t v___x_839_; 
lean_inc_ref(v___y_832_);
v___x_838_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTargetArity(v___y_832_);
v___x_839_ = lean_nat_dec_lt(v___x_838_, v_initialArity_584_);
if (v___x_839_ == 0)
{
v___y_810_ = v___x_838_;
v___y_811_ = v___y_832_;
v___y_812_ = v___y_837_;
v___y_813_ = v___y_834_;
v___y_814_ = v___y_836_;
v___y_815_ = v___y_833_;
v___y_816_ = v___y_835_;
v___y_817_ = v___y_830_;
v___y_818_ = v___y_831_;
goto v___jp_809_;
}
else
{
lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; 
v___x_840_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__1));
lean_inc(v_mvarId_577_);
v___x_841_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_841_, 0, v_mvarId_577_);
v___x_842_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9);
v___x_843_ = l_Lean_Meta_throwTacticEx___redArg(v___x_840_, v___x_841_, v___x_842_, v___y_833_, v___y_835_, v___y_830_, v___y_831_);
if (lean_ptr_tag(v___x_843_) == 0)
{
lean_dec_ref_known(v___x_843_, 1);
v___y_810_ = v___x_838_;
v___y_811_ = v___y_832_;
v___y_812_ = v___y_837_;
v___y_813_ = v___y_834_;
v___y_814_ = v___y_836_;
v___y_815_ = v___y_833_;
v___y_816_ = v___y_835_;
v___y_817_ = v___y_830_;
v___y_818_ = v___y_831_;
goto v___jp_809_;
}
else
{
lean_object* v_a_844_; lean_object* v___x_846_; uint8_t v_isShared_847_; uint8_t v_isSharedCheck_851_; 
lean_dec(v___x_838_);
lean_dec(v___y_834_);
lean_dec_ref(v___y_832_);
lean_dec(v_a_655_);
lean_dec_ref(v_subgoals_591_);
lean_dec_ref(v_recursor_588_);
lean_dec(v_minorIdx_587_);
lean_dec(v_pos_586_);
lean_dec(v_baseSubst_583_);
lean_dec_ref(v_major_581_);
lean_dec(v_mvarId_577_);
v_a_844_ = lean_ctor_get(v___x_843_, 0);
v_isSharedCheck_851_ = !lean_is_exclusive(v___x_843_);
if (v_isSharedCheck_851_ == 0)
{
v___x_846_ = v___x_843_;
v_isShared_847_ = v_isSharedCheck_851_;
goto v_resetjp_845_;
}
else
{
lean_inc(v_a_844_);
lean_dec(v___x_843_);
v___x_846_ = lean_box(0);
v_isShared_847_ = v_isSharedCheck_851_;
goto v_resetjp_845_;
}
v_resetjp_845_:
{
lean_object* v___x_849_; 
if (v_isShared_847_ == 0)
{
v___x_849_ = v___x_846_;
goto v_reusejp_848_;
}
else
{
lean_object* v_reuseFailAlloc_850_; 
v_reuseFailAlloc_850_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_850_, 0, v_a_844_);
v___x_849_ = v_reuseFailAlloc_850_;
goto v_reusejp_848_;
}
v_reusejp_848_:
{
return v___x_849_;
}
}
}
}
}
v___jp_852_:
{
uint8_t v___x_861_; 
v___x_861_ = l_Lean_BinderInfo_isInstImplicit(v___y_854_);
if (v___x_861_ == 0)
{
v___y_830_ = v___y_853_;
v___y_831_ = v___y_856_;
v___y_832_ = v___y_855_;
v___y_833_ = v___y_857_;
v___y_834_ = v___y_860_;
v___y_835_ = v___y_858_;
v___y_836_ = v___y_859_;
v___y_837_ = v___x_861_;
goto v___jp_829_;
}
else
{
lean_object* v___x_862_; lean_object* v___x_863_; uint8_t v___x_864_; 
v___x_862_ = lean_array_get_size(v_givenNames_578_);
v___x_863_ = lean_unsigned_to_nat(0u);
v___x_864_ = lean_nat_dec_eq(v___x_862_, v___x_863_);
if (v___x_864_ == 0)
{
v___y_830_ = v___y_853_;
v___y_831_ = v___y_856_;
v___y_832_ = v___y_855_;
v___y_833_ = v___y_857_;
v___y_834_ = v___y_860_;
v___y_835_ = v___y_858_;
v___y_836_ = v___y_859_;
v___y_837_ = v___x_864_;
goto v___jp_829_;
}
else
{
lean_object* v___x_865_; lean_object* v___x_866_; 
v___x_865_ = lean_box(0);
lean_inc_ref(v___y_855_);
v___x_866_ = l_Lean_Meta_synthInstance_x3f(v___y_855_, v___x_865_, v___y_857_, v___y_858_, v___y_853_, v___y_856_);
if (lean_ptr_tag(v___x_866_) == 0)
{
lean_object* v_a_867_; 
v_a_867_ = lean_ctor_get(v___x_866_, 0);
lean_inc(v_a_867_);
lean_dec_ref_known(v___x_866_, 1);
if (!lean_is_scalar(v_a_867_))
{
lean_object* v_val_897_; lean_object* v___x_898_; lean_object* v___x_899_; 
lean_dec(v___y_860_);
lean_dec_ref(v___y_855_);
v_val_897_ = lean_ctor_get(v_a_867_, 0);
lean_inc_n(v_val_897_, 2);
lean_dec_ref_known(v_a_867_, 1);
v___x_898_ = l_Lean_Expr_app___override(v_recursor_588_, v_val_897_);
lean_inc(v_mvarId_577_);
v___x_899_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTypeBody(v_mvarId_577_, v_a_655_, v_val_897_, v___y_857_, v___y_858_, v___y_853_, v___y_856_);
lean_dec(v_val_897_);
if (lean_ptr_tag(v___x_899_) == 0)
{
lean_object* v_a_900_; lean_object* v___x_901_; lean_object* v___x_902_; 
v_a_900_ = lean_ctor_get(v___x_899_, 0);
lean_inc(v_a_900_);
lean_dec_ref_known(v___x_899_, 1);
v___x_901_ = lean_nat_add(v_pos_586_, v___y_859_);
lean_dec(v_pos_586_);
v___x_902_ = lean_nat_add(v_minorIdx_587_, v___y_859_);
lean_dec(v_minorIdx_587_);
v_pos_586_ = v___x_901_;
v_minorIdx_587_ = v___x_902_;
v_recursor_588_ = v___x_898_;
v_recursorType_589_ = v_a_900_;
v_a_592_ = v___y_857_;
v_a_593_ = v___y_858_;
v_a_594_ = v___y_853_;
v_a_595_ = v___y_856_;
goto _start;
}
else
{
lean_object* v_a_904_; lean_object* v___x_906_; uint8_t v_isShared_907_; uint8_t v_isSharedCheck_911_; 
lean_dec_ref(v___x_898_);
lean_dec_ref(v_subgoals_591_);
lean_dec(v_minorIdx_587_);
lean_dec(v_pos_586_);
lean_dec(v_baseSubst_583_);
lean_dec_ref(v_major_581_);
lean_dec(v_mvarId_577_);
v_a_904_ = lean_ctor_get(v___x_899_, 0);
v_isSharedCheck_911_ = !lean_is_exclusive(v___x_899_);
if (v_isSharedCheck_911_ == 0)
{
v___x_906_ = v___x_899_;
v_isShared_907_ = v_isSharedCheck_911_;
goto v_resetjp_905_;
}
else
{
lean_inc(v_a_904_);
lean_dec(v___x_899_);
v___x_906_ = lean_box(0);
v_isShared_907_ = v_isSharedCheck_911_;
goto v_resetjp_905_;
}
v_resetjp_905_:
{
lean_object* v___x_909_; 
if (v_isShared_907_ == 0)
{
v___x_909_ = v___x_906_;
goto v_reusejp_908_;
}
else
{
lean_object* v_reuseFailAlloc_910_; 
v_reuseFailAlloc_910_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_910_, 0, v_a_904_);
v___x_909_ = v_reuseFailAlloc_910_;
goto v_reusejp_908_;
}
v_reusejp_908_:
{
return v___x_909_;
}
}
}
}
else
{
lean_object* v___x_868_; 
v___x_868_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_855_, v___y_860_, v___y_857_, v___y_858_, v___y_853_, v___y_856_);
if (lean_ptr_tag(v___x_868_) == 0)
{
lean_object* v_a_869_; lean_object* v___x_870_; lean_object* v___x_871_; 
v_a_869_ = lean_ctor_get(v___x_868_, 0);
lean_inc_n(v_a_869_, 2);
lean_dec_ref_known(v___x_868_, 1);
v___x_870_ = l_Lean_Expr_app___override(v_recursor_588_, v_a_869_);
lean_inc(v_mvarId_577_);
v___x_871_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTypeBody(v_mvarId_577_, v_a_655_, v_a_869_, v___y_857_, v___y_858_, v___y_853_, v___y_856_);
if (lean_ptr_tag(v___x_871_) == 0)
{
lean_object* v_a_872_; lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; 
v_a_872_ = lean_ctor_get(v___x_871_, 0);
lean_inc(v_a_872_);
lean_dec_ref_known(v___x_871_, 1);
v___x_873_ = lean_nat_add(v_pos_586_, v___y_859_);
lean_dec(v_pos_586_);
v___x_874_ = lean_nat_add(v_minorIdx_587_, v___y_859_);
lean_dec(v_minorIdx_587_);
v___x_875_ = l_Lean_Expr_mvarId_x21(v_a_869_);
lean_dec(v_a_869_);
v___x_876_ = ((lean_object*)(l_Lean_Meta_instInhabitedInductionSubgoal_default___closed__0));
v___x_877_ = lean_box(0);
v___x_878_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_878_, 0, v___x_875_);
lean_ctor_set(v___x_878_, 1, v___x_876_);
lean_ctor_set(v___x_878_, 2, v___x_877_);
v___x_879_ = lean_array_push(v_subgoals_591_, v___x_878_);
v_pos_586_ = v___x_873_;
v_minorIdx_587_ = v___x_874_;
v_recursor_588_ = v___x_870_;
v_recursorType_589_ = v_a_872_;
v_subgoals_591_ = v___x_879_;
v_a_592_ = v___y_857_;
v_a_593_ = v___y_858_;
v_a_594_ = v___y_853_;
v_a_595_ = v___y_856_;
goto _start;
}
else
{
lean_object* v_a_881_; lean_object* v___x_883_; uint8_t v_isShared_884_; uint8_t v_isSharedCheck_888_; 
lean_dec_ref(v___x_870_);
lean_dec(v_a_869_);
lean_dec_ref(v_subgoals_591_);
lean_dec(v_minorIdx_587_);
lean_dec(v_pos_586_);
lean_dec(v_baseSubst_583_);
lean_dec_ref(v_major_581_);
lean_dec(v_mvarId_577_);
v_a_881_ = lean_ctor_get(v___x_871_, 0);
v_isSharedCheck_888_ = !lean_is_exclusive(v___x_871_);
if (v_isSharedCheck_888_ == 0)
{
v___x_883_ = v___x_871_;
v_isShared_884_ = v_isSharedCheck_888_;
goto v_resetjp_882_;
}
else
{
lean_inc(v_a_881_);
lean_dec(v___x_871_);
v___x_883_ = lean_box(0);
v_isShared_884_ = v_isSharedCheck_888_;
goto v_resetjp_882_;
}
v_resetjp_882_:
{
lean_object* v___x_886_; 
if (v_isShared_884_ == 0)
{
v___x_886_ = v___x_883_;
goto v_reusejp_885_;
}
else
{
lean_object* v_reuseFailAlloc_887_; 
v_reuseFailAlloc_887_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_887_, 0, v_a_881_);
v___x_886_ = v_reuseFailAlloc_887_;
goto v_reusejp_885_;
}
v_reusejp_885_:
{
return v___x_886_;
}
}
}
}
else
{
lean_object* v_a_889_; lean_object* v___x_891_; uint8_t v_isShared_892_; uint8_t v_isSharedCheck_896_; 
lean_dec(v_a_655_);
lean_dec_ref(v_subgoals_591_);
lean_dec_ref(v_recursor_588_);
lean_dec(v_minorIdx_587_);
lean_dec(v_pos_586_);
lean_dec(v_baseSubst_583_);
lean_dec_ref(v_major_581_);
lean_dec(v_mvarId_577_);
v_a_889_ = lean_ctor_get(v___x_868_, 0);
v_isSharedCheck_896_ = !lean_is_exclusive(v___x_868_);
if (v_isSharedCheck_896_ == 0)
{
v___x_891_ = v___x_868_;
v_isShared_892_ = v_isSharedCheck_896_;
goto v_resetjp_890_;
}
else
{
lean_inc(v_a_889_);
lean_dec(v___x_868_);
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
else
{
lean_object* v_a_912_; lean_object* v___x_914_; uint8_t v_isShared_915_; uint8_t v_isSharedCheck_919_; 
lean_dec(v___y_860_);
lean_dec_ref(v___y_855_);
lean_dec(v_a_655_);
lean_dec_ref(v_subgoals_591_);
lean_dec_ref(v_recursor_588_);
lean_dec(v_minorIdx_587_);
lean_dec(v_pos_586_);
lean_dec(v_baseSubst_583_);
lean_dec_ref(v_major_581_);
lean_dec(v_mvarId_577_);
v_a_912_ = lean_ctor_get(v___x_866_, 0);
v_isSharedCheck_919_ = !lean_is_exclusive(v___x_866_);
if (v_isSharedCheck_919_ == 0)
{
v___x_914_ = v___x_866_;
v_isShared_915_ = v_isSharedCheck_919_;
goto v_resetjp_913_;
}
else
{
lean_inc(v_a_912_);
lean_dec(v___x_866_);
v___x_914_ = lean_box(0);
v_isShared_915_ = v_isSharedCheck_919_;
goto v_resetjp_913_;
}
v_resetjp_913_:
{
lean_object* v___x_917_; 
if (v_isShared_915_ == 0)
{
v___x_917_ = v___x_914_;
goto v_reusejp_916_;
}
else
{
lean_object* v_reuseFailAlloc_918_; 
v_reuseFailAlloc_918_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_918_, 0, v_a_912_);
v___x_917_ = v_reuseFailAlloc_918_;
goto v_reusejp_916_;
}
v_reusejp_916_:
{
return v___x_917_;
}
}
}
}
}
}
}
v___jp_656_:
{
if (v_consumedMajor_590_ == 0)
{
lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; 
v___x_657_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__1));
lean_inc(v_mvarId_577_);
v___x_658_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_658_, 0, v_mvarId_577_);
v___x_659_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9);
v___x_660_ = l_Lean_Meta_throwTacticEx___redArg(v___x_657_, v___x_658_, v___x_659_, v_a_592_, v_a_593_, v_a_594_, v_a_595_);
if (lean_ptr_tag(v___x_660_) == 0)
{
lean_dec_ref_known(v___x_660_, 1);
v___y_598_ = v_a_592_;
v___y_599_ = v_a_593_;
v___y_600_ = v_a_594_;
v___y_601_ = v_a_595_;
goto v___jp_597_;
}
else
{
lean_object* v_a_661_; lean_object* v___x_663_; uint8_t v_isShared_664_; uint8_t v_isSharedCheck_668_; 
lean_dec_ref(v_subgoals_591_);
lean_dec_ref(v_recursor_588_);
lean_dec(v_mvarId_577_);
v_a_661_ = lean_ctor_get(v___x_660_, 0);
v_isSharedCheck_668_ = !lean_is_exclusive(v___x_660_);
if (v_isSharedCheck_668_ == 0)
{
v___x_663_ = v___x_660_;
v_isShared_664_ = v_isSharedCheck_668_;
goto v_resetjp_662_;
}
else
{
lean_inc(v_a_661_);
lean_dec(v___x_660_);
v___x_663_ = lean_box(0);
v_isShared_664_ = v_isSharedCheck_668_;
goto v_resetjp_662_;
}
v_resetjp_662_:
{
lean_object* v___x_666_; 
if (v_isShared_664_ == 0)
{
v___x_666_ = v___x_663_;
goto v_reusejp_665_;
}
else
{
lean_object* v_reuseFailAlloc_667_; 
v_reuseFailAlloc_667_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_667_, 0, v_a_661_);
v___x_666_ = v_reuseFailAlloc_667_;
goto v_reusejp_665_;
}
v_reusejp_665_:
{
return v___x_666_;
}
}
}
}
else
{
v___y_598_ = v_a_592_;
v___y_599_ = v_a_593_;
v___y_600_ = v_a_594_;
v___y_601_ = v_a_595_;
goto v___jp_597_;
}
}
}
else
{
lean_object* v_a_996_; lean_object* v___x_998_; uint8_t v_isShared_999_; uint8_t v_isSharedCheck_1003_; 
lean_dec_ref(v_subgoals_591_);
lean_dec_ref(v_recursor_588_);
lean_dec(v_minorIdx_587_);
lean_dec(v_pos_586_);
lean_dec(v_baseSubst_583_);
lean_dec_ref(v_major_581_);
lean_dec(v_mvarId_577_);
v_a_996_ = lean_ctor_get(v___x_654_, 0);
v_isSharedCheck_1003_ = !lean_is_exclusive(v___x_654_);
if (v_isSharedCheck_1003_ == 0)
{
v___x_998_ = v___x_654_;
v_isShared_999_ = v_isSharedCheck_1003_;
goto v_resetjp_997_;
}
else
{
lean_inc(v_a_996_);
lean_dec(v___x_654_);
v___x_998_ = lean_box(0);
v_isShared_999_ = v_isSharedCheck_1003_;
goto v_resetjp_997_;
}
v_resetjp_997_:
{
lean_object* v___x_1001_; 
if (v_isShared_999_ == 0)
{
v___x_1001_ = v___x_998_;
goto v_reusejp_1000_;
}
else
{
lean_object* v_reuseFailAlloc_1002_; 
v_reuseFailAlloc_1002_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1002_, 0, v_a_996_);
v___x_1001_ = v_reuseFailAlloc_1002_;
goto v_reusejp_1000_;
}
v_reusejp_1000_:
{
return v___x_1001_;
}
}
}
v___jp_597_:
{
lean_object* v___x_602_; 
v___x_602_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0___redArg(v_mvarId_577_, v_recursor_588_, v___y_599_);
if (lean_ptr_tag(v___x_602_) == 0)
{
lean_object* v___x_604_; uint8_t v_isShared_605_; uint8_t v_isSharedCheck_644_; 
v_isSharedCheck_644_ = !lean_is_exclusive(v___x_602_);
if (v_isSharedCheck_644_ == 0)
{
lean_object* v_unused_645_; 
v_unused_645_ = lean_ctor_get(v___x_602_, 0);
lean_dec(v_unused_645_);
v___x_604_ = v___x_602_;
v_isShared_605_ = v_isSharedCheck_644_;
goto v_resetjp_603_;
}
else
{
lean_dec(v___x_602_);
v___x_604_ = lean_box(0);
v_isShared_605_ = v_isSharedCheck_644_;
goto v_resetjp_603_;
}
v_resetjp_603_:
{
lean_object* v_toCold_606_; lean_object* v_options_607_; uint8_t v_hasTrace_608_; 
v_toCold_606_ = lean_ctor_get(v___y_600_, 0);
v_options_607_ = lean_ctor_get(v_toCold_606_, 2);
v_hasTrace_608_ = lean_ctor_get_uint8(v_options_607_, sizeof(void*)*1);
if (v_hasTrace_608_ == 0)
{
lean_object* v___x_610_; 
if (v_isShared_605_ == 0)
{
lean_ctor_set(v___x_604_, 0, v_subgoals_591_);
v___x_610_ = v___x_604_;
goto v_reusejp_609_;
}
else
{
lean_object* v_reuseFailAlloc_611_; 
v_reuseFailAlloc_611_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_611_, 0, v_subgoals_591_);
v___x_610_ = v_reuseFailAlloc_611_;
goto v_reusejp_609_;
}
v_reusejp_609_:
{
return v___x_610_;
}
}
else
{
lean_object* v_inheritedTraceOptions_612_; lean_object* v___x_613_; lean_object* v___x_614_; uint8_t v___x_615_; 
v_inheritedTraceOptions_612_ = lean_ctor_get(v_toCold_606_, 11);
v___x_613_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__2));
v___x_614_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__5, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__5_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__5);
v___x_615_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_612_, v_options_607_, v___x_614_);
if (v___x_615_ == 0)
{
lean_object* v___x_617_; 
if (v_isShared_605_ == 0)
{
lean_ctor_set(v___x_604_, 0, v_subgoals_591_);
v___x_617_ = v___x_604_;
goto v_reusejp_616_;
}
else
{
lean_object* v_reuseFailAlloc_618_; 
v_reuseFailAlloc_618_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_618_, 0, v_subgoals_591_);
v___x_617_ = v_reuseFailAlloc_618_;
goto v_reusejp_616_;
}
v_reusejp_616_:
{
return v___x_617_;
}
}
else
{
lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; 
lean_del_object(v___x_604_);
v___x_619_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__7, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__7_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__7);
v___x_620_ = lean_array_get_size(v_subgoals_591_);
v___x_621_ = l_Nat_reprFast(v___x_620_);
v___x_622_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_622_, 0, v___x_621_);
v___x_623_ = l_Lean_MessageData_ofFormat(v___x_622_);
v___x_624_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_624_, 0, v___x_619_);
lean_ctor_set(v___x_624_, 1, v___x_623_);
v___x_625_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__9, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__9_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__9);
v___x_626_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_626_, 0, v___x_624_);
lean_ctor_set(v___x_626_, 1, v___x_625_);
v___x_627_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1(v___x_613_, v___x_626_, v___y_598_, v___y_599_, v___y_600_, v___y_601_);
if (lean_ptr_tag(v___x_627_) == 0)
{
lean_object* v___x_629_; uint8_t v_isShared_630_; uint8_t v_isSharedCheck_634_; 
v_isSharedCheck_634_ = !lean_is_exclusive(v___x_627_);
if (v_isSharedCheck_634_ == 0)
{
lean_object* v_unused_635_; 
v_unused_635_ = lean_ctor_get(v___x_627_, 0);
lean_dec(v_unused_635_);
v___x_629_ = v___x_627_;
v_isShared_630_ = v_isSharedCheck_634_;
goto v_resetjp_628_;
}
else
{
lean_dec(v___x_627_);
v___x_629_ = lean_box(0);
v_isShared_630_ = v_isSharedCheck_634_;
goto v_resetjp_628_;
}
v_resetjp_628_:
{
lean_object* v___x_632_; 
if (v_isShared_630_ == 0)
{
lean_ctor_set(v___x_629_, 0, v_subgoals_591_);
v___x_632_ = v___x_629_;
goto v_reusejp_631_;
}
else
{
lean_object* v_reuseFailAlloc_633_; 
v_reuseFailAlloc_633_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_633_, 0, v_subgoals_591_);
v___x_632_ = v_reuseFailAlloc_633_;
goto v_reusejp_631_;
}
v_reusejp_631_:
{
return v___x_632_;
}
}
}
else
{
lean_object* v_a_636_; lean_object* v___x_638_; uint8_t v_isShared_639_; uint8_t v_isSharedCheck_643_; 
lean_dec_ref(v_subgoals_591_);
v_a_636_ = lean_ctor_get(v___x_627_, 0);
v_isSharedCheck_643_ = !lean_is_exclusive(v___x_627_);
if (v_isSharedCheck_643_ == 0)
{
v___x_638_ = v___x_627_;
v_isShared_639_ = v_isSharedCheck_643_;
goto v_resetjp_637_;
}
else
{
lean_inc(v_a_636_);
lean_dec(v___x_627_);
v___x_638_ = lean_box(0);
v_isShared_639_ = v_isSharedCheck_643_;
goto v_resetjp_637_;
}
v_resetjp_637_:
{
lean_object* v___x_641_; 
if (v_isShared_639_ == 0)
{
v___x_641_ = v___x_638_;
goto v_reusejp_640_;
}
else
{
lean_object* v_reuseFailAlloc_642_; 
v_reuseFailAlloc_642_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_642_, 0, v_a_636_);
v___x_641_ = v_reuseFailAlloc_642_;
goto v_reusejp_640_;
}
v_reusejp_640_:
{
return v___x_641_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_646_; lean_object* v___x_648_; uint8_t v_isShared_649_; uint8_t v_isSharedCheck_653_; 
lean_dec_ref(v_subgoals_591_);
v_a_646_ = lean_ctor_get(v___x_602_, 0);
v_isSharedCheck_653_ = !lean_is_exclusive(v___x_602_);
if (v_isSharedCheck_653_ == 0)
{
v___x_648_ = v___x_602_;
v_isShared_649_ = v_isSharedCheck_653_;
goto v_resetjp_647_;
}
else
{
lean_inc(v_a_646_);
lean_dec(v___x_602_);
v___x_648_ = lean_box(0);
v_isShared_649_ = v_isSharedCheck_653_;
goto v_resetjp_647_;
}
v_resetjp_647_:
{
lean_object* v___x_651_; 
if (v_isShared_649_ == 0)
{
v___x_651_ = v___x_648_;
goto v_reusejp_650_;
}
else
{
lean_object* v_reuseFailAlloc_652_; 
v_reuseFailAlloc_652_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_652_, 0, v_a_646_);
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
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___boxed(lean_object** _args){
lean_object* v_mvarId_1004_ = _args[0];
lean_object* v_givenNames_1005_ = _args[1];
lean_object* v_recursorInfo_1006_ = _args[2];
lean_object* v_reverted_1007_ = _args[3];
lean_object* v_major_1008_ = _args[4];
lean_object* v_indices_1009_ = _args[5];
lean_object* v_baseSubst_1010_ = _args[6];
lean_object* v_initialArity_1011_ = _args[7];
lean_object* v_numMinors_1012_ = _args[8];
lean_object* v_pos_1013_ = _args[9];
lean_object* v_minorIdx_1014_ = _args[10];
lean_object* v_recursor_1015_ = _args[11];
lean_object* v_recursorType_1016_ = _args[12];
lean_object* v_consumedMajor_1017_ = _args[13];
lean_object* v_subgoals_1018_ = _args[14];
lean_object* v_a_1019_ = _args[15];
lean_object* v_a_1020_ = _args[16];
lean_object* v_a_1021_ = _args[17];
lean_object* v_a_1022_ = _args[18];
lean_object* v_a_1023_ = _args[19];
_start:
{
uint8_t v_consumedMajor_boxed_1024_; lean_object* v_res_1025_; 
v_consumedMajor_boxed_1024_ = lean_unbox(v_consumedMajor_1017_);
v_res_1025_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop(v_mvarId_1004_, v_givenNames_1005_, v_recursorInfo_1006_, v_reverted_1007_, v_major_1008_, v_indices_1009_, v_baseSubst_1010_, v_initialArity_1011_, v_numMinors_1012_, v_pos_1013_, v_minorIdx_1014_, v_recursor_1015_, v_recursorType_1016_, v_consumedMajor_boxed_1024_, v_subgoals_1018_, v_a_1019_, v_a_1020_, v_a_1021_, v_a_1022_);
lean_dec(v_a_1022_);
lean_dec_ref(v_a_1021_);
lean_dec(v_a_1020_);
lean_dec_ref(v_a_1019_);
lean_dec(v_numMinors_1012_);
lean_dec(v_initialArity_1011_);
lean_dec_ref(v_indices_1009_);
lean_dec_ref(v_reverted_1007_);
lean_dec_ref(v_recursorInfo_1006_);
lean_dec_ref(v_givenNames_1005_);
return v_res_1025_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0(lean_object* v_mvarId_1026_, lean_object* v_val_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_){
_start:
{
lean_object* v___x_1033_; 
v___x_1033_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0___redArg(v_mvarId_1026_, v_val_1027_, v___y_1029_);
return v___x_1033_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0___boxed(lean_object* v_mvarId_1034_, lean_object* v_val_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_){
_start:
{
lean_object* v_res_1041_; 
v_res_1041_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0(v_mvarId_1034_, v_val_1035_, v___y_1036_, v___y_1037_, v___y_1038_, v___y_1039_);
lean_dec(v___y_1039_);
lean_dec_ref(v___y_1038_);
lean_dec(v___y_1037_);
lean_dec_ref(v___y_1036_);
return v_res_1041_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__2(lean_object* v___x_1042_, lean_object* v_reverted_1043_, lean_object* v_fst_1044_, lean_object* v_n_1045_, lean_object* v_j_1046_, lean_object* v_a_1047_, lean_object* v_a_1048_){
_start:
{
lean_object* v___x_1049_; 
v___x_1049_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__2___redArg(v___x_1042_, v_reverted_1043_, v_fst_1044_, v_n_1045_, v_j_1046_, v_a_1048_);
return v___x_1049_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__2___boxed(lean_object* v___x_1050_, lean_object* v_reverted_1051_, lean_object* v_fst_1052_, lean_object* v_n_1053_, lean_object* v_j_1054_, lean_object* v_a_1055_, lean_object* v_a_1056_){
_start:
{
lean_object* v_res_1057_; 
v_res_1057_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__2(v___x_1050_, v_reverted_1051_, v_fst_1052_, v_n_1053_, v_j_1054_, v_a_1055_, v_a_1056_);
lean_dec(v_n_1053_);
lean_dec_ref(v_fst_1052_);
lean_dec_ref(v_reverted_1051_);
lean_dec(v___x_1050_);
return v_res_1057_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0(lean_object* v_00_u03b2_1058_, lean_object* v_x_1059_, lean_object* v_x_1060_, lean_object* v_x_1061_){
_start:
{
lean_object* v___x_1062_; 
v___x_1062_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0___redArg(v_x_1059_, v_x_1060_, v_x_1061_);
return v___x_1062_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1063_, lean_object* v_x_1064_, size_t v_x_1065_, size_t v_x_1066_, lean_object* v_x_1067_, lean_object* v_x_1068_){
_start:
{
lean_object* v___x_1069_; 
v___x_1069_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg(v_x_1064_, v_x_1065_, v_x_1066_, v_x_1067_, v_x_1068_);
return v___x_1069_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1070_, lean_object* v_x_1071_, lean_object* v_x_1072_, lean_object* v_x_1073_, lean_object* v_x_1074_, lean_object* v_x_1075_){
_start:
{
size_t v_x_8774__boxed_1076_; size_t v_x_8775__boxed_1077_; lean_object* v_res_1078_; 
v_x_8774__boxed_1076_ = lean_unbox_usize(v_x_1072_);
lean_dec(v_x_1072_);
v_x_8775__boxed_1077_ = lean_unbox_usize(v_x_1073_);
lean_dec(v_x_1073_);
v_res_1078_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2(v_00_u03b2_1070_, v_x_1071_, v_x_8774__boxed_1076_, v_x_8775__boxed_1077_, v_x_1074_, v_x_1075_);
return v_res_1078_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__8(lean_object* v_00_u03b2_1079_, lean_object* v_n_1080_, lean_object* v_k_1081_, lean_object* v_v_1082_){
_start:
{
lean_object* v___x_1083_; 
v___x_1083_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__8___redArg(v_n_1080_, v_k_1081_, v_v_1082_);
return v___x_1083_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__9(lean_object* v_00_u03b2_1084_, size_t v_depth_1085_, lean_object* v_keys_1086_, lean_object* v_vals_1087_, lean_object* v_heq_1088_, lean_object* v_i_1089_, lean_object* v_entries_1090_){
_start:
{
lean_object* v___x_1091_; 
v___x_1091_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__9___redArg(v_depth_1085_, v_keys_1086_, v_vals_1087_, v_i_1089_, v_entries_1090_);
return v___x_1091_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__9___boxed(lean_object* v_00_u03b2_1092_, lean_object* v_depth_1093_, lean_object* v_keys_1094_, lean_object* v_vals_1095_, lean_object* v_heq_1096_, lean_object* v_i_1097_, lean_object* v_entries_1098_){
_start:
{
size_t v_depth_boxed_1099_; lean_object* v_res_1100_; 
v_depth_boxed_1099_ = lean_unbox_usize(v_depth_1093_);
lean_dec(v_depth_1093_);
v_res_1100_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__9(v_00_u03b2_1092_, v_depth_boxed_1099_, v_keys_1094_, v_vals_1095_, v_heq_1096_, v_i_1097_, v_entries_1098_);
lean_dec_ref(v_vals_1095_);
lean_dec_ref(v_keys_1094_);
return v_res_1100_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__8_spec__9(lean_object* v_00_u03b2_1101_, lean_object* v_x_1102_, lean_object* v_x_1103_, lean_object* v_x_1104_, lean_object* v_x_1105_){
_start:
{
lean_object* v___x_1106_; 
v___x_1106_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__8_spec__9___redArg(v_x_1102_, v_x_1103_, v_x_1104_, v_x_1105_);
return v___x_1106_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize(lean_object* v_mvarId_1109_, lean_object* v_givenNames_1110_, lean_object* v_recursorInfo_1111_, lean_object* v_reverted_1112_, lean_object* v_major_1113_, lean_object* v_indices_1114_, lean_object* v_baseSubst_1115_, lean_object* v_recursor_1116_, lean_object* v_a_1117_, lean_object* v_a_1118_, lean_object* v_a_1119_, lean_object* v_a_1120_){
_start:
{
lean_object* v___x_1122_; 
lean_inc(v_mvarId_1109_);
v___x_1122_ = l_Lean_MVarId_getType(v_mvarId_1109_, v_a_1117_, v_a_1118_, v_a_1119_, v_a_1120_);
if (lean_ptr_tag(v___x_1122_) == 0)
{
lean_object* v_a_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; 
v_a_1123_ = lean_ctor_get(v___x_1122_, 0);
lean_inc(v_a_1123_);
lean_dec_ref_known(v___x_1122_, 1);
v___x_1124_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTargetArity(v_a_1123_);
lean_inc_ref(v_recursor_1116_);
v___x_1125_ = lean_infer_type(v_recursor_1116_, v_a_1117_, v_a_1118_, v_a_1119_, v_a_1120_);
if (lean_ptr_tag(v___x_1125_) == 0)
{
lean_object* v_a_1126_; lean_object* v_paramsPos_1127_; lean_object* v_produceMotive_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; uint8_t v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; 
v_a_1126_ = lean_ctor_get(v___x_1125_, 0);
lean_inc(v_a_1126_);
lean_dec_ref_known(v___x_1125_, 1);
v_paramsPos_1127_ = lean_ctor_get(v_recursorInfo_1111_, 5);
v_produceMotive_1128_ = lean_ctor_get(v_recursorInfo_1111_, 7);
v___x_1129_ = l_List_lengthTR___redArg(v_produceMotive_1128_);
v___x_1130_ = l_List_lengthTR___redArg(v_paramsPos_1127_);
v___x_1131_ = lean_unsigned_to_nat(1u);
v___x_1132_ = lean_nat_add(v___x_1130_, v___x_1131_);
lean_dec(v___x_1130_);
v___x_1133_ = lean_unsigned_to_nat(0u);
v___x_1134_ = 0;
v___x_1135_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize___closed__0));
v___x_1136_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop(v_mvarId_1109_, v_givenNames_1110_, v_recursorInfo_1111_, v_reverted_1112_, v_major_1113_, v_indices_1114_, v_baseSubst_1115_, v___x_1124_, v___x_1129_, v___x_1132_, v___x_1133_, v_recursor_1116_, v_a_1126_, v___x_1134_, v___x_1135_, v_a_1117_, v_a_1118_, v_a_1119_, v_a_1120_);
lean_dec(v___x_1129_);
lean_dec(v___x_1124_);
return v___x_1136_;
}
else
{
lean_object* v_a_1137_; lean_object* v___x_1139_; uint8_t v_isShared_1140_; uint8_t v_isSharedCheck_1144_; 
lean_dec(v___x_1124_);
lean_dec_ref(v_recursor_1116_);
lean_dec(v_baseSubst_1115_);
lean_dec_ref(v_major_1113_);
lean_dec(v_mvarId_1109_);
v_a_1137_ = lean_ctor_get(v___x_1125_, 0);
v_isSharedCheck_1144_ = !lean_is_exclusive(v___x_1125_);
if (v_isSharedCheck_1144_ == 0)
{
v___x_1139_ = v___x_1125_;
v_isShared_1140_ = v_isSharedCheck_1144_;
goto v_resetjp_1138_;
}
else
{
lean_inc(v_a_1137_);
lean_dec(v___x_1125_);
v___x_1139_ = lean_box(0);
v_isShared_1140_ = v_isSharedCheck_1144_;
goto v_resetjp_1138_;
}
v_resetjp_1138_:
{
lean_object* v___x_1142_; 
if (v_isShared_1140_ == 0)
{
v___x_1142_ = v___x_1139_;
goto v_reusejp_1141_;
}
else
{
lean_object* v_reuseFailAlloc_1143_; 
v_reuseFailAlloc_1143_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1143_, 0, v_a_1137_);
v___x_1142_ = v_reuseFailAlloc_1143_;
goto v_reusejp_1141_;
}
v_reusejp_1141_:
{
return v___x_1142_;
}
}
}
}
else
{
lean_object* v_a_1145_; lean_object* v___x_1147_; uint8_t v_isShared_1148_; uint8_t v_isSharedCheck_1152_; 
lean_dec_ref(v_recursor_1116_);
lean_dec(v_baseSubst_1115_);
lean_dec_ref(v_major_1113_);
lean_dec(v_mvarId_1109_);
v_a_1145_ = lean_ctor_get(v___x_1122_, 0);
v_isSharedCheck_1152_ = !lean_is_exclusive(v___x_1122_);
if (v_isSharedCheck_1152_ == 0)
{
v___x_1147_ = v___x_1122_;
v_isShared_1148_ = v_isSharedCheck_1152_;
goto v_resetjp_1146_;
}
else
{
lean_inc(v_a_1145_);
lean_dec(v___x_1122_);
v___x_1147_ = lean_box(0);
v_isShared_1148_ = v_isSharedCheck_1152_;
goto v_resetjp_1146_;
}
v_resetjp_1146_:
{
lean_object* v___x_1150_; 
if (v_isShared_1148_ == 0)
{
v___x_1150_ = v___x_1147_;
goto v_reusejp_1149_;
}
else
{
lean_object* v_reuseFailAlloc_1151_; 
v_reuseFailAlloc_1151_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1151_, 0, v_a_1145_);
v___x_1150_ = v_reuseFailAlloc_1151_;
goto v_reusejp_1149_;
}
v_reusejp_1149_:
{
return v___x_1150_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize___boxed(lean_object* v_mvarId_1153_, lean_object* v_givenNames_1154_, lean_object* v_recursorInfo_1155_, lean_object* v_reverted_1156_, lean_object* v_major_1157_, lean_object* v_indices_1158_, lean_object* v_baseSubst_1159_, lean_object* v_recursor_1160_, lean_object* v_a_1161_, lean_object* v_a_1162_, lean_object* v_a_1163_, lean_object* v_a_1164_, lean_object* v_a_1165_){
_start:
{
lean_object* v_res_1166_; 
v_res_1166_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize(v_mvarId_1153_, v_givenNames_1154_, v_recursorInfo_1155_, v_reverted_1156_, v_major_1157_, v_indices_1158_, v_baseSubst_1159_, v_recursor_1160_, v_a_1161_, v_a_1162_, v_a_1163_, v_a_1164_);
lean_dec(v_a_1164_);
lean_dec_ref(v_a_1163_);
lean_dec(v_a_1162_);
lean_dec_ref(v_a_1161_);
lean_dec_ref(v_indices_1158_);
lean_dec_ref(v_reverted_1156_);
lean_dec_ref(v_recursorInfo_1155_);
lean_dec_ref(v_givenNames_1154_);
return v_res_1166_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg___closed__1(void){
_start:
{
lean_object* v___x_1168_; lean_object* v___x_1169_; 
v___x_1168_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg___closed__0));
v___x_1169_ = l_Lean_stringToMessageData(v___x_1168_);
return v___x_1169_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg(lean_object* v_tacticName_1170_, lean_object* v_mvarId_1171_, lean_object* v_majorType_1172_, lean_object* v_a_1173_, lean_object* v_a_1174_, lean_object* v_a_1175_, lean_object* v_a_1176_){
_start:
{
lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; 
v___x_1178_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1178_, 0, v_mvarId_1171_);
v___x_1179_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg___closed__1, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg___closed__1);
v___x_1180_ = l_Lean_indentExpr(v_majorType_1172_);
v___x_1181_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1181_, 0, v___x_1179_);
lean_ctor_set(v___x_1181_, 1, v___x_1180_);
v___x_1182_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1182_, 0, v___x_1181_);
v___x_1183_ = l_Lean_Meta_throwTacticEx___redArg(v_tacticName_1170_, v___x_1178_, v___x_1182_, v_a_1173_, v_a_1174_, v_a_1175_, v_a_1176_);
lean_dec_ref_known(v___x_1182_, 1);
return v___x_1183_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg___boxed(lean_object* v_tacticName_1184_, lean_object* v_mvarId_1185_, lean_object* v_majorType_1186_, lean_object* v_a_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_){
_start:
{
lean_object* v_res_1192_; 
v_res_1192_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg(v_tacticName_1184_, v_mvarId_1185_, v_majorType_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_);
lean_dec(v_a_1190_);
lean_dec_ref(v_a_1189_);
lean_dec(v_a_1188_);
lean_dec_ref(v_a_1187_);
return v_res_1192_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType(lean_object* v_00_u03b1_1193_, lean_object* v_tacticName_1194_, lean_object* v_mvarId_1195_, lean_object* v_majorType_1196_, lean_object* v_a_1197_, lean_object* v_a_1198_, lean_object* v_a_1199_, lean_object* v_a_1200_){
_start:
{
lean_object* v___x_1202_; 
v___x_1202_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg(v_tacticName_1194_, v_mvarId_1195_, v_majorType_1196_, v_a_1197_, v_a_1198_, v_a_1199_, v_a_1200_);
return v___x_1202_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___boxed(lean_object* v_00_u03b1_1203_, lean_object* v_tacticName_1204_, lean_object* v_mvarId_1205_, lean_object* v_majorType_1206_, lean_object* v_a_1207_, lean_object* v_a_1208_, lean_object* v_a_1209_, lean_object* v_a_1210_, lean_object* v_a_1211_){
_start:
{
lean_object* v_res_1212_; 
v_res_1212_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType(v_00_u03b1_1203_, v_tacticName_1204_, v_mvarId_1205_, v_majorType_1206_, v_a_1207_, v_a_1208_, v_a_1209_, v_a_1210_);
lean_dec(v_a_1210_);
lean_dec_ref(v_a_1209_);
lean_dec(v_a_1208_);
lean_dec_ref(v_a_1207_);
return v_res_1212_;
}
}
LEAN_EXPORT uint8_t l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___lam__0(lean_object* v_fvarId_1213_, lean_object* v_x_1214_){
_start:
{
uint8_t v___x_1215_; 
v___x_1215_ = l_Lean_instBEqFVarId_beq(v_fvarId_1213_, v_x_1214_);
return v___x_1215_;
}
}
LEAN_EXPORT lean_object* l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___lam__0___boxed(lean_object* v_fvarId_1216_, lean_object* v_x_1217_){
_start:
{
uint8_t v_res_1218_; lean_object* v_r_1219_; 
v_res_1218_ = l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___lam__0(v_fvarId_1216_, v_x_1217_);
lean_dec(v_x_1217_);
lean_dec(v_fvarId_1216_);
v_r_1219_ = lean_box(v_res_1218_);
return v_r_1219_;
}
}
LEAN_EXPORT uint8_t l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___lam__1(lean_object* v_x_1220_){
_start:
{
uint8_t v___x_1221_; 
v___x_1221_ = 0;
return v___x_1221_;
}
}
LEAN_EXPORT lean_object* l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___lam__1___boxed(lean_object* v_x_1222_){
_start:
{
uint8_t v_res_1223_; lean_object* v_r_1224_; 
v_res_1223_ = l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___lam__1(v_x_1222_);
lean_dec(v_x_1222_);
v_r_1224_ = lean_box(v_res_1223_);
return v_r_1224_;
}
}
static lean_object* _init_l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; 
v___x_1226_ = lean_box(0);
v___x_1227_ = lean_unsigned_to_nat(16u);
v___x_1228_ = lean_mk_array(v___x_1227_, v___x_1226_);
return v___x_1228_;
}
}
static lean_object* _init_l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2(void){
_start:
{
lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; 
v___x_1229_ = lean_obj_once(&l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__1, &l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__1_once, _init_l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__1);
v___x_1230_ = lean_unsigned_to_nat(0u);
v___x_1231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1231_, 0, v___x_1230_);
lean_ctor_set(v___x_1231_, 1, v___x_1229_);
return v___x_1231_;
}
}
LEAN_EXPORT lean_object* l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg(lean_object* v_localDecl_1232_, lean_object* v_fvarId_1233_, uint8_t v_generalizeNondepLet_1234_, lean_object* v___y_1235_){
_start:
{
uint8_t v_fst_1238_; lean_object* v_snd_1239_; lean_object* v___y_1258_; lean_object* v___f_1262_; lean_object* v___f_1263_; 
v___f_1262_ = lean_alloc_closure((void*)(l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1262_, 0, v_fvarId_1233_);
v___f_1263_ = ((lean_object*)(l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__0));
if (lean_ptr_tag(v_localDecl_1232_) == 0)
{
lean_object* v_type_1264_; lean_object* v___x_1265_; uint8_t v_fst_1267_; lean_object* v_mctx_1268_; lean_object* v___y_1286_; lean_object* v_mctx_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; uint8_t v___x_1294_; 
v_type_1264_ = lean_ctor_get(v_localDecl_1232_, 3);
lean_inc_ref(v_type_1264_);
lean_dec_ref_known(v_localDecl_1232_, 4);
v___x_1265_ = lean_st_ref_get(v___y_1235_);
v_mctx_1291_ = lean_ctor_get(v___x_1265_, 0);
lean_inc_ref_n(v_mctx_1291_, 2);
lean_dec(v___x_1265_);
v___x_1292_ = lean_obj_once(&l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2, &l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2_once, _init_l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2);
v___x_1293_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1293_, 0, v___x_1292_);
lean_ctor_set(v___x_1293_, 1, v_mctx_1291_);
v___x_1294_ = l_Lean_Expr_hasFVar(v_type_1264_);
if (v___x_1294_ == 0)
{
uint8_t v___x_1295_; 
v___x_1295_ = l_Lean_Expr_hasMVar(v_type_1264_);
if (v___x_1295_ == 0)
{
lean_dec_ref_known(v___x_1293_, 2);
lean_dec_ref(v_type_1264_);
lean_dec_ref(v___f_1262_);
v_fst_1267_ = v___x_1295_;
v_mctx_1268_ = v_mctx_1291_;
goto v___jp_1266_;
}
else
{
lean_object* v___x_1296_; 
lean_dec_ref(v_mctx_1291_);
v___x_1296_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1262_, v___f_1263_, v_type_1264_, v___x_1293_);
v___y_1286_ = v___x_1296_;
goto v___jp_1285_;
}
}
else
{
lean_object* v___x_1297_; 
lean_dec_ref(v_mctx_1291_);
v___x_1297_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1262_, v___f_1263_, v_type_1264_, v___x_1293_);
v___y_1286_ = v___x_1297_;
goto v___jp_1285_;
}
v___jp_1266_:
{
lean_object* v___x_1269_; lean_object* v_cache_1270_; lean_object* v_zetaDeltaFVarIds_1271_; lean_object* v_postponed_1272_; lean_object* v_diag_1273_; lean_object* v___x_1275_; uint8_t v_isShared_1276_; uint8_t v_isSharedCheck_1283_; 
v___x_1269_ = lean_st_ref_take(v___y_1235_);
v_cache_1270_ = lean_ctor_get(v___x_1269_, 1);
v_zetaDeltaFVarIds_1271_ = lean_ctor_get(v___x_1269_, 2);
v_postponed_1272_ = lean_ctor_get(v___x_1269_, 3);
v_diag_1273_ = lean_ctor_get(v___x_1269_, 4);
v_isSharedCheck_1283_ = !lean_is_exclusive(v___x_1269_);
if (v_isSharedCheck_1283_ == 0)
{
lean_object* v_unused_1284_; 
v_unused_1284_ = lean_ctor_get(v___x_1269_, 0);
lean_dec(v_unused_1284_);
v___x_1275_ = v___x_1269_;
v_isShared_1276_ = v_isSharedCheck_1283_;
goto v_resetjp_1274_;
}
else
{
lean_inc(v_diag_1273_);
lean_inc(v_postponed_1272_);
lean_inc(v_zetaDeltaFVarIds_1271_);
lean_inc(v_cache_1270_);
lean_dec(v___x_1269_);
v___x_1275_ = lean_box(0);
v_isShared_1276_ = v_isSharedCheck_1283_;
goto v_resetjp_1274_;
}
v_resetjp_1274_:
{
lean_object* v___x_1278_; 
if (v_isShared_1276_ == 0)
{
lean_ctor_set(v___x_1275_, 0, v_mctx_1268_);
v___x_1278_ = v___x_1275_;
goto v_reusejp_1277_;
}
else
{
lean_object* v_reuseFailAlloc_1282_; 
v_reuseFailAlloc_1282_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1282_, 0, v_mctx_1268_);
lean_ctor_set(v_reuseFailAlloc_1282_, 1, v_cache_1270_);
lean_ctor_set(v_reuseFailAlloc_1282_, 2, v_zetaDeltaFVarIds_1271_);
lean_ctor_set(v_reuseFailAlloc_1282_, 3, v_postponed_1272_);
lean_ctor_set(v_reuseFailAlloc_1282_, 4, v_diag_1273_);
v___x_1278_ = v_reuseFailAlloc_1282_;
goto v_reusejp_1277_;
}
v_reusejp_1277_:
{
lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; 
v___x_1279_ = lean_st_ref_put(v___y_1235_, v___x_1278_);
v___x_1280_ = lean_box(v_fst_1267_);
v___x_1281_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1281_, 0, v___x_1280_);
return v___x_1281_;
}
}
}
v___jp_1285_:
{
lean_object* v_snd_1287_; lean_object* v_fst_1288_; lean_object* v_mctx_1289_; uint8_t v___x_1290_; 
v_snd_1287_ = lean_ctor_get(v___y_1286_, 1);
lean_inc(v_snd_1287_);
v_fst_1288_ = lean_ctor_get(v___y_1286_, 0);
lean_inc(v_fst_1288_);
lean_dec_ref(v___y_1286_);
v_mctx_1289_ = lean_ctor_get(v_snd_1287_, 1);
lean_inc_ref(v_mctx_1289_);
lean_dec(v_snd_1287_);
v___x_1290_ = lean_unbox(v_fst_1288_);
lean_dec(v_fst_1288_);
v_fst_1267_ = v___x_1290_;
v_mctx_1268_ = v_mctx_1289_;
goto v___jp_1266_;
}
}
else
{
lean_object* v_type_1298_; lean_object* v_value_1299_; uint8_t v_nondep_1300_; lean_object* v_snd_1302_; lean_object* v___y_1308_; 
v_type_1298_ = lean_ctor_get(v_localDecl_1232_, 3);
lean_inc_ref(v_type_1298_);
v_value_1299_ = lean_ctor_get(v_localDecl_1232_, 4);
lean_inc_ref(v_value_1299_);
v_nondep_1300_ = lean_ctor_get_uint8(v_localDecl_1232_, sizeof(void*)*5);
lean_dec_ref_known(v_localDecl_1232_, 5);
if (v_generalizeNondepLet_1234_ == 0)
{
goto v___jp_1314_;
}
else
{
if (v_nondep_1300_ == 0)
{
goto v___jp_1314_;
}
else
{
lean_object* v___x_1323_; uint8_t v_fst_1325_; lean_object* v_mctx_1326_; lean_object* v___y_1344_; lean_object* v_mctx_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; uint8_t v___x_1352_; 
lean_dec_ref(v_value_1299_);
v___x_1323_ = lean_st_ref_get(v___y_1235_);
v_mctx_1349_ = lean_ctor_get(v___x_1323_, 0);
lean_inc_ref_n(v_mctx_1349_, 2);
lean_dec(v___x_1323_);
v___x_1350_ = lean_obj_once(&l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2, &l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2_once, _init_l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2);
v___x_1351_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1351_, 0, v___x_1350_);
lean_ctor_set(v___x_1351_, 1, v_mctx_1349_);
v___x_1352_ = l_Lean_Expr_hasFVar(v_type_1298_);
if (v___x_1352_ == 0)
{
uint8_t v___x_1353_; 
v___x_1353_ = l_Lean_Expr_hasMVar(v_type_1298_);
if (v___x_1353_ == 0)
{
lean_dec_ref_known(v___x_1351_, 2);
lean_dec_ref(v_type_1298_);
lean_dec_ref(v___f_1262_);
v_fst_1325_ = v___x_1353_;
v_mctx_1326_ = v_mctx_1349_;
goto v___jp_1324_;
}
else
{
lean_object* v___x_1354_; 
lean_dec_ref(v_mctx_1349_);
v___x_1354_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1262_, v___f_1263_, v_type_1298_, v___x_1351_);
v___y_1344_ = v___x_1354_;
goto v___jp_1343_;
}
}
else
{
lean_object* v___x_1355_; 
lean_dec_ref(v_mctx_1349_);
v___x_1355_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1262_, v___f_1263_, v_type_1298_, v___x_1351_);
v___y_1344_ = v___x_1355_;
goto v___jp_1343_;
}
v___jp_1324_:
{
lean_object* v___x_1327_; lean_object* v_cache_1328_; lean_object* v_zetaDeltaFVarIds_1329_; lean_object* v_postponed_1330_; lean_object* v_diag_1331_; lean_object* v___x_1333_; uint8_t v_isShared_1334_; uint8_t v_isSharedCheck_1341_; 
v___x_1327_ = lean_st_ref_take(v___y_1235_);
v_cache_1328_ = lean_ctor_get(v___x_1327_, 1);
v_zetaDeltaFVarIds_1329_ = lean_ctor_get(v___x_1327_, 2);
v_postponed_1330_ = lean_ctor_get(v___x_1327_, 3);
v_diag_1331_ = lean_ctor_get(v___x_1327_, 4);
v_isSharedCheck_1341_ = !lean_is_exclusive(v___x_1327_);
if (v_isSharedCheck_1341_ == 0)
{
lean_object* v_unused_1342_; 
v_unused_1342_ = lean_ctor_get(v___x_1327_, 0);
lean_dec(v_unused_1342_);
v___x_1333_ = v___x_1327_;
v_isShared_1334_ = v_isSharedCheck_1341_;
goto v_resetjp_1332_;
}
else
{
lean_inc(v_diag_1331_);
lean_inc(v_postponed_1330_);
lean_inc(v_zetaDeltaFVarIds_1329_);
lean_inc(v_cache_1328_);
lean_dec(v___x_1327_);
v___x_1333_ = lean_box(0);
v_isShared_1334_ = v_isSharedCheck_1341_;
goto v_resetjp_1332_;
}
v_resetjp_1332_:
{
lean_object* v___x_1336_; 
if (v_isShared_1334_ == 0)
{
lean_ctor_set(v___x_1333_, 0, v_mctx_1326_);
v___x_1336_ = v___x_1333_;
goto v_reusejp_1335_;
}
else
{
lean_object* v_reuseFailAlloc_1340_; 
v_reuseFailAlloc_1340_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1340_, 0, v_mctx_1326_);
lean_ctor_set(v_reuseFailAlloc_1340_, 1, v_cache_1328_);
lean_ctor_set(v_reuseFailAlloc_1340_, 2, v_zetaDeltaFVarIds_1329_);
lean_ctor_set(v_reuseFailAlloc_1340_, 3, v_postponed_1330_);
lean_ctor_set(v_reuseFailAlloc_1340_, 4, v_diag_1331_);
v___x_1336_ = v_reuseFailAlloc_1340_;
goto v_reusejp_1335_;
}
v_reusejp_1335_:
{
lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; 
v___x_1337_ = lean_st_ref_put(v___y_1235_, v___x_1336_);
v___x_1338_ = lean_box(v_fst_1325_);
v___x_1339_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1339_, 0, v___x_1338_);
return v___x_1339_;
}
}
}
v___jp_1343_:
{
lean_object* v_snd_1345_; lean_object* v_fst_1346_; lean_object* v_mctx_1347_; uint8_t v___x_1348_; 
v_snd_1345_ = lean_ctor_get(v___y_1344_, 1);
lean_inc(v_snd_1345_);
v_fst_1346_ = lean_ctor_get(v___y_1344_, 0);
lean_inc(v_fst_1346_);
lean_dec_ref(v___y_1344_);
v_mctx_1347_ = lean_ctor_get(v_snd_1345_, 1);
lean_inc_ref(v_mctx_1347_);
lean_dec(v_snd_1345_);
v___x_1348_ = lean_unbox(v_fst_1346_);
lean_dec(v_fst_1346_);
v_fst_1325_ = v___x_1348_;
v_mctx_1326_ = v_mctx_1347_;
goto v___jp_1324_;
}
}
}
v___jp_1301_:
{
uint8_t v___x_1303_; 
v___x_1303_ = l_Lean_Expr_hasFVar(v_value_1299_);
if (v___x_1303_ == 0)
{
uint8_t v___x_1304_; 
v___x_1304_ = l_Lean_Expr_hasMVar(v_value_1299_);
if (v___x_1304_ == 0)
{
lean_dec_ref(v_value_1299_);
lean_dec_ref(v___f_1262_);
v_fst_1238_ = v___x_1304_;
v_snd_1239_ = v_snd_1302_;
goto v___jp_1237_;
}
else
{
lean_object* v___x_1305_; 
v___x_1305_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1262_, v___f_1263_, v_value_1299_, v_snd_1302_);
v___y_1258_ = v___x_1305_;
goto v___jp_1257_;
}
}
else
{
lean_object* v___x_1306_; 
v___x_1306_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1262_, v___f_1263_, v_value_1299_, v_snd_1302_);
v___y_1258_ = v___x_1306_;
goto v___jp_1257_;
}
}
v___jp_1307_:
{
lean_object* v_fst_1309_; uint8_t v___x_1310_; 
v_fst_1309_ = lean_ctor_get(v___y_1308_, 0);
v___x_1310_ = lean_unbox(v_fst_1309_);
if (v___x_1310_ == 0)
{
lean_object* v_snd_1311_; 
v_snd_1311_ = lean_ctor_get(v___y_1308_, 1);
lean_inc(v_snd_1311_);
lean_dec_ref(v___y_1308_);
v_snd_1302_ = v_snd_1311_;
goto v___jp_1301_;
}
else
{
lean_object* v_snd_1312_; uint8_t v___x_1313_; 
lean_inc(v_fst_1309_);
lean_dec_ref(v_value_1299_);
lean_dec_ref(v___f_1262_);
v_snd_1312_ = lean_ctor_get(v___y_1308_, 1);
lean_inc(v_snd_1312_);
lean_dec_ref(v___y_1308_);
v___x_1313_ = lean_unbox(v_fst_1309_);
lean_dec(v_fst_1309_);
v_fst_1238_ = v___x_1313_;
v_snd_1239_ = v_snd_1312_;
goto v___jp_1237_;
}
}
v___jp_1314_:
{
lean_object* v___x_1315_; lean_object* v_mctx_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; uint8_t v___x_1319_; 
v___x_1315_ = lean_st_ref_get(v___y_1235_);
v_mctx_1316_ = lean_ctor_get(v___x_1315_, 0);
lean_inc_ref(v_mctx_1316_);
lean_dec(v___x_1315_);
v___x_1317_ = lean_obj_once(&l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2, &l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2_once, _init_l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2);
v___x_1318_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1318_, 0, v___x_1317_);
lean_ctor_set(v___x_1318_, 1, v_mctx_1316_);
v___x_1319_ = l_Lean_Expr_hasFVar(v_type_1298_);
if (v___x_1319_ == 0)
{
uint8_t v___x_1320_; 
v___x_1320_ = l_Lean_Expr_hasMVar(v_type_1298_);
if (v___x_1320_ == 0)
{
lean_dec_ref(v_type_1298_);
v_snd_1302_ = v___x_1318_;
goto v___jp_1301_;
}
else
{
lean_object* v___x_1321_; 
lean_inc_ref(v___f_1262_);
v___x_1321_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1262_, v___f_1263_, v_type_1298_, v___x_1318_);
v___y_1308_ = v___x_1321_;
goto v___jp_1307_;
}
}
else
{
lean_object* v___x_1322_; 
lean_inc_ref(v___f_1262_);
v___x_1322_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1262_, v___f_1263_, v_type_1298_, v___x_1318_);
v___y_1308_ = v___x_1322_;
goto v___jp_1307_;
}
}
}
v___jp_1237_:
{
lean_object* v_mctx_1240_; lean_object* v___x_1241_; lean_object* v_cache_1242_; lean_object* v_zetaDeltaFVarIds_1243_; lean_object* v_postponed_1244_; lean_object* v_diag_1245_; lean_object* v___x_1247_; uint8_t v_isShared_1248_; uint8_t v_isSharedCheck_1255_; 
v_mctx_1240_ = lean_ctor_get(v_snd_1239_, 1);
lean_inc_ref(v_mctx_1240_);
lean_dec_ref(v_snd_1239_);
v___x_1241_ = lean_st_ref_take(v___y_1235_);
v_cache_1242_ = lean_ctor_get(v___x_1241_, 1);
v_zetaDeltaFVarIds_1243_ = lean_ctor_get(v___x_1241_, 2);
v_postponed_1244_ = lean_ctor_get(v___x_1241_, 3);
v_diag_1245_ = lean_ctor_get(v___x_1241_, 4);
v_isSharedCheck_1255_ = !lean_is_exclusive(v___x_1241_);
if (v_isSharedCheck_1255_ == 0)
{
lean_object* v_unused_1256_; 
v_unused_1256_ = lean_ctor_get(v___x_1241_, 0);
lean_dec(v_unused_1256_);
v___x_1247_ = v___x_1241_;
v_isShared_1248_ = v_isSharedCheck_1255_;
goto v_resetjp_1246_;
}
else
{
lean_inc(v_diag_1245_);
lean_inc(v_postponed_1244_);
lean_inc(v_zetaDeltaFVarIds_1243_);
lean_inc(v_cache_1242_);
lean_dec(v___x_1241_);
v___x_1247_ = lean_box(0);
v_isShared_1248_ = v_isSharedCheck_1255_;
goto v_resetjp_1246_;
}
v_resetjp_1246_:
{
lean_object* v___x_1250_; 
if (v_isShared_1248_ == 0)
{
lean_ctor_set(v___x_1247_, 0, v_mctx_1240_);
v___x_1250_ = v___x_1247_;
goto v_reusejp_1249_;
}
else
{
lean_object* v_reuseFailAlloc_1254_; 
v_reuseFailAlloc_1254_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1254_, 0, v_mctx_1240_);
lean_ctor_set(v_reuseFailAlloc_1254_, 1, v_cache_1242_);
lean_ctor_set(v_reuseFailAlloc_1254_, 2, v_zetaDeltaFVarIds_1243_);
lean_ctor_set(v_reuseFailAlloc_1254_, 3, v_postponed_1244_);
lean_ctor_set(v_reuseFailAlloc_1254_, 4, v_diag_1245_);
v___x_1250_ = v_reuseFailAlloc_1254_;
goto v_reusejp_1249_;
}
v_reusejp_1249_:
{
lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; 
v___x_1251_ = lean_st_ref_put(v___y_1235_, v___x_1250_);
v___x_1252_ = lean_box(v_fst_1238_);
v___x_1253_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1253_, 0, v___x_1252_);
return v___x_1253_;
}
}
}
v___jp_1257_:
{
lean_object* v_fst_1259_; lean_object* v_snd_1260_; uint8_t v___x_1261_; 
v_fst_1259_ = lean_ctor_get(v___y_1258_, 0);
lean_inc(v_fst_1259_);
v_snd_1260_ = lean_ctor_get(v___y_1258_, 1);
lean_inc(v_snd_1260_);
lean_dec_ref(v___y_1258_);
v___x_1261_ = lean_unbox(v_fst_1259_);
lean_dec(v_fst_1259_);
v_fst_1238_ = v___x_1261_;
v_snd_1239_ = v_snd_1260_;
goto v___jp_1237_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___boxed(lean_object* v_localDecl_1356_, lean_object* v_fvarId_1357_, lean_object* v_generalizeNondepLet_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_){
_start:
{
uint8_t v_generalizeNondepLet_boxed_1361_; lean_object* v_res_1362_; 
v_generalizeNondepLet_boxed_1361_ = lean_unbox(v_generalizeNondepLet_1358_);
v_res_1362_ = l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg(v_localDecl_1356_, v_fvarId_1357_, v_generalizeNondepLet_boxed_1361_, v___y_1359_);
lean_dec(v___y_1359_);
return v_res_1362_;
}
}
LEAN_EXPORT lean_object* l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1(lean_object* v_localDecl_1363_, lean_object* v_fvarId_1364_, uint8_t v_generalizeNondepLet_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_){
_start:
{
lean_object* v___x_1371_; 
v___x_1371_ = l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg(v_localDecl_1363_, v_fvarId_1364_, v_generalizeNondepLet_1365_, v___y_1367_);
return v___x_1371_;
}
}
LEAN_EXPORT lean_object* l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___boxed(lean_object* v_localDecl_1372_, lean_object* v_fvarId_1373_, lean_object* v_generalizeNondepLet_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_){
_start:
{
uint8_t v_generalizeNondepLet_boxed_1380_; lean_object* v_res_1381_; 
v_generalizeNondepLet_boxed_1380_ = lean_unbox(v_generalizeNondepLet_1374_);
v_res_1381_ = l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1(v_localDecl_1372_, v_fvarId_1373_, v_generalizeNondepLet_boxed_1380_, v___y_1375_, v___y_1376_, v___y_1377_, v___y_1378_);
lean_dec(v___y_1378_);
lean_dec_ref(v___y_1377_);
lean_dec(v___y_1376_);
lean_dec_ref(v___y_1375_);
return v_res_1381_;
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2___redArg(lean_object* v_e_1382_, lean_object* v_fvarId_1383_, lean_object* v___y_1384_){
_start:
{
lean_object* v___f_1386_; lean_object* v___f_1387_; lean_object* v___x_1388_; uint8_t v_fst_1390_; lean_object* v_mctx_1391_; lean_object* v___y_1409_; lean_object* v_mctx_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; uint8_t v___x_1417_; 
v___f_1386_ = ((lean_object*)(l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__0));
v___f_1387_ = lean_alloc_closure((void*)(l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1387_, 0, v_fvarId_1383_);
v___x_1388_ = lean_st_ref_get(v___y_1384_);
v_mctx_1414_ = lean_ctor_get(v___x_1388_, 0);
lean_inc_ref_n(v_mctx_1414_, 2);
lean_dec(v___x_1388_);
v___x_1415_ = lean_obj_once(&l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2, &l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2_once, _init_l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2);
v___x_1416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1416_, 0, v___x_1415_);
lean_ctor_set(v___x_1416_, 1, v_mctx_1414_);
v___x_1417_ = l_Lean_Expr_hasFVar(v_e_1382_);
if (v___x_1417_ == 0)
{
uint8_t v___x_1418_; 
v___x_1418_ = l_Lean_Expr_hasMVar(v_e_1382_);
if (v___x_1418_ == 0)
{
lean_dec_ref_known(v___x_1416_, 2);
lean_dec_ref(v___f_1387_);
lean_dec_ref(v_e_1382_);
v_fst_1390_ = v___x_1418_;
v_mctx_1391_ = v_mctx_1414_;
goto v___jp_1389_;
}
else
{
lean_object* v___x_1419_; 
lean_dec_ref(v_mctx_1414_);
v___x_1419_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1387_, v___f_1386_, v_e_1382_, v___x_1416_);
v___y_1409_ = v___x_1419_;
goto v___jp_1408_;
}
}
else
{
lean_object* v___x_1420_; 
lean_dec_ref(v_mctx_1414_);
v___x_1420_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1387_, v___f_1386_, v_e_1382_, v___x_1416_);
v___y_1409_ = v___x_1420_;
goto v___jp_1408_;
}
v___jp_1389_:
{
lean_object* v___x_1392_; lean_object* v_cache_1393_; lean_object* v_zetaDeltaFVarIds_1394_; lean_object* v_postponed_1395_; lean_object* v_diag_1396_; lean_object* v___x_1398_; uint8_t v_isShared_1399_; uint8_t v_isSharedCheck_1406_; 
v___x_1392_ = lean_st_ref_take(v___y_1384_);
v_cache_1393_ = lean_ctor_get(v___x_1392_, 1);
v_zetaDeltaFVarIds_1394_ = lean_ctor_get(v___x_1392_, 2);
v_postponed_1395_ = lean_ctor_get(v___x_1392_, 3);
v_diag_1396_ = lean_ctor_get(v___x_1392_, 4);
v_isSharedCheck_1406_ = !lean_is_exclusive(v___x_1392_);
if (v_isSharedCheck_1406_ == 0)
{
lean_object* v_unused_1407_; 
v_unused_1407_ = lean_ctor_get(v___x_1392_, 0);
lean_dec(v_unused_1407_);
v___x_1398_ = v___x_1392_;
v_isShared_1399_ = v_isSharedCheck_1406_;
goto v_resetjp_1397_;
}
else
{
lean_inc(v_diag_1396_);
lean_inc(v_postponed_1395_);
lean_inc(v_zetaDeltaFVarIds_1394_);
lean_inc(v_cache_1393_);
lean_dec(v___x_1392_);
v___x_1398_ = lean_box(0);
v_isShared_1399_ = v_isSharedCheck_1406_;
goto v_resetjp_1397_;
}
v_resetjp_1397_:
{
lean_object* v___x_1401_; 
if (v_isShared_1399_ == 0)
{
lean_ctor_set(v___x_1398_, 0, v_mctx_1391_);
v___x_1401_ = v___x_1398_;
goto v_reusejp_1400_;
}
else
{
lean_object* v_reuseFailAlloc_1405_; 
v_reuseFailAlloc_1405_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1405_, 0, v_mctx_1391_);
lean_ctor_set(v_reuseFailAlloc_1405_, 1, v_cache_1393_);
lean_ctor_set(v_reuseFailAlloc_1405_, 2, v_zetaDeltaFVarIds_1394_);
lean_ctor_set(v_reuseFailAlloc_1405_, 3, v_postponed_1395_);
lean_ctor_set(v_reuseFailAlloc_1405_, 4, v_diag_1396_);
v___x_1401_ = v_reuseFailAlloc_1405_;
goto v_reusejp_1400_;
}
v_reusejp_1400_:
{
lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; 
v___x_1402_ = lean_st_ref_put(v___y_1384_, v___x_1401_);
v___x_1403_ = lean_box(v_fst_1390_);
v___x_1404_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1404_, 0, v___x_1403_);
return v___x_1404_;
}
}
}
v___jp_1408_:
{
lean_object* v_snd_1410_; lean_object* v_fst_1411_; lean_object* v_mctx_1412_; uint8_t v___x_1413_; 
v_snd_1410_ = lean_ctor_get(v___y_1409_, 1);
lean_inc(v_snd_1410_);
v_fst_1411_ = lean_ctor_get(v___y_1409_, 0);
lean_inc(v_fst_1411_);
lean_dec_ref(v___y_1409_);
v_mctx_1412_ = lean_ctor_get(v_snd_1410_, 1);
lean_inc_ref(v_mctx_1412_);
lean_dec(v_snd_1410_);
v___x_1413_ = lean_unbox(v_fst_1411_);
lean_dec(v_fst_1411_);
v_fst_1390_ = v___x_1413_;
v_mctx_1391_ = v_mctx_1412_;
goto v___jp_1389_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2___redArg___boxed(lean_object* v_e_1421_, lean_object* v_fvarId_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_){
_start:
{
lean_object* v_res_1425_; 
v_res_1425_ = l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2___redArg(v_e_1421_, v_fvarId_1422_, v___y_1423_);
lean_dec(v___y_1423_);
return v_res_1425_;
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2(lean_object* v_e_1426_, lean_object* v_fvarId_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_, lean_object* v___y_1431_){
_start:
{
lean_object* v___x_1433_; 
v___x_1433_ = l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2___redArg(v_e_1426_, v_fvarId_1427_, v___y_1429_);
return v___x_1433_;
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2___boxed(lean_object* v_e_1434_, lean_object* v_fvarId_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_, lean_object* v___y_1438_, lean_object* v___y_1439_, lean_object* v___y_1440_){
_start:
{
lean_object* v_res_1441_; 
v_res_1441_ = l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2(v_e_1434_, v_fvarId_1435_, v___y_1436_, v___y_1437_, v___y_1438_, v___y_1439_);
lean_dec(v___y_1439_);
lean_dec_ref(v___y_1438_);
lean_dec(v___y_1437_);
lean_dec_ref(v___y_1436_);
return v_res_1441_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Meta_getMajorTypeIndices_spec__0(lean_object* v_a_1442_, lean_object* v_x_1443_){
_start:
{
if (!lean_is_scalar(v_x_1443_))
{
lean_object* v_head_1445_; lean_object* v_tail_1446_; uint8_t v___x_1447_; 
v_head_1445_ = lean_ctor_get(v_x_1443_, 0);
v_tail_1446_ = lean_ctor_get(v_x_1443_, 1);
v___x_1447_ = lean_nat_dec_eq(v_a_1442_, v_head_1445_);
if (v___x_1447_ == 0)
{
v_x_1443_ = v_tail_1446_;
goto _start;
}
else
{
return v___x_1447_;
}
}
else
{
uint8_t v___x_1444_; 
v___x_1444_ = 0;
return v___x_1444_;
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Meta_getMajorTypeIndices_spec__0___boxed(lean_object* v_a_1449_, lean_object* v_x_1450_){
_start:
{
uint8_t v_res_1451_; lean_object* v_r_1452_; 
v_res_1451_ = l_List_elem___at___00Lean_Meta_getMajorTypeIndices_spec__0(v_a_1449_, v_x_1450_);
lean_dec(v_x_1450_);
lean_dec(v_a_1449_);
v_r_1452_ = lean_box(v_res_1451_);
return v_r_1452_;
}
}
static lean_object* _init_l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_1454_; lean_object* v___x_1455_; 
v___x_1454_ = ((lean_object*)(l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__0));
v___x_1455_ = l_Lean_stringToMessageData(v___x_1454_);
return v___x_1455_;
}
}
static lean_object* _init_l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__3(void){
_start:
{
lean_object* v___x_1457_; lean_object* v___x_1458_; 
v___x_1457_ = ((lean_object*)(l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__2));
v___x_1458_ = l_Lean_stringToMessageData(v___x_1457_);
return v___x_1458_;
}
}
static lean_object* _init_l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__5(void){
_start:
{
lean_object* v___x_1460_; lean_object* v___x_1461_; 
v___x_1460_ = ((lean_object*)(l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__4));
v___x_1461_ = l_Lean_stringToMessageData(v___x_1460_);
return v___x_1461_;
}
}
static lean_object* _init_l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__7(void){
_start:
{
lean_object* v___x_1463_; lean_object* v___x_1464_; 
v___x_1463_ = ((lean_object*)(l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__6));
v___x_1464_ = l_Lean_stringToMessageData(v___x_1463_);
return v___x_1464_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg(lean_object* v___y_1465_, lean_object* v_idxPos_1466_, lean_object* v_recursorInfo_1467_, lean_object* v_idx_1468_, lean_object* v_mvarId_1469_, lean_object* v_tacticName_1470_, lean_object* v_majorType_1471_, lean_object* v_n_1472_, lean_object* v_i_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_){
_start:
{
lean_object* v_zero_1479_; uint8_t v_isZero_1480_; 
v_zero_1479_ = lean_unsigned_to_nat(0u);
v_isZero_1480_ = lean_nat_dec_eq(v_i_1473_, v_zero_1479_);
if (v_isZero_1480_ == 1)
{
lean_object* v___x_1481_; lean_object* v___x_1482_; 
lean_dec(v_i_1473_);
lean_dec_ref(v_majorType_1471_);
lean_dec(v_tacticName_1470_);
lean_dec(v_mvarId_1469_);
lean_dec_ref(v_idx_1468_);
v___x_1481_ = lean_box(0);
v___x_1482_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1482_, 0, v___x_1481_);
return v___x_1482_;
}
else
{
lean_object* v_one_1483_; lean_object* v_n_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v_arg_1487_; lean_object* v___y_1489_; lean_object* v___y_1490_; lean_object* v___y_1491_; lean_object* v___y_1492_; lean_object* v___y_1537_; lean_object* v___y_1538_; lean_object* v___y_1539_; lean_object* v___y_1540_; uint8_t v___x_1562_; 
v_one_1483_ = lean_unsigned_to_nat(1u);
v_n_1484_ = lean_nat_sub(v_i_1473_, v_one_1483_);
lean_dec(v_i_1473_);
v___x_1485_ = lean_nat_sub(v_n_1472_, v_n_1484_);
v___x_1486_ = lean_nat_sub(v___x_1485_, v_one_1483_);
lean_dec(v___x_1485_);
v_arg_1487_ = lean_array_fget_borrowed(v___y_1465_, v___x_1486_);
v___x_1562_ = lean_nat_dec_eq(v___x_1486_, v_idxPos_1466_);
if (v___x_1562_ == 0)
{
uint8_t v___x_1563_; 
v___x_1563_ = lean_expr_eqv(v_arg_1487_, v_idx_1468_);
if (v___x_1563_ == 0)
{
v___y_1537_ = v___y_1474_;
v___y_1538_ = v___y_1475_;
v___y_1539_ = v___y_1476_;
v___y_1540_ = v___y_1477_;
goto v___jp_1536_;
}
else
{
lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; 
lean_inc(v_mvarId_1469_);
v___x_1564_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1564_, 0, v_mvarId_1469_);
v___x_1565_ = lean_obj_once(&l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1, &l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1_once, _init_l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1);
lean_inc_ref(v_idx_1468_);
v___x_1566_ = l_Lean_MessageData_ofExpr(v_idx_1468_);
v___x_1567_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1567_, 0, v___x_1565_);
lean_ctor_set(v___x_1567_, 1, v___x_1566_);
v___x_1568_ = lean_obj_once(&l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__7, &l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__7_once, _init_l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__7);
v___x_1569_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1569_, 0, v___x_1567_);
lean_ctor_set(v___x_1569_, 1, v___x_1568_);
lean_inc_ref(v_majorType_1471_);
v___x_1570_ = l_Lean_indentExpr(v_majorType_1471_);
v___x_1571_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1571_, 0, v___x_1569_);
lean_ctor_set(v___x_1571_, 1, v___x_1570_);
v___x_1572_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1572_, 0, v___x_1571_);
lean_inc(v_tacticName_1470_);
v___x_1573_ = l_Lean_Meta_throwTacticEx___redArg(v_tacticName_1470_, v___x_1564_, v___x_1572_, v___y_1474_, v___y_1475_, v___y_1476_, v___y_1477_);
lean_dec_ref_known(v___x_1572_, 1);
if (lean_ptr_tag(v___x_1573_) == 0)
{
lean_dec_ref_known(v___x_1573_, 1);
v___y_1537_ = v___y_1474_;
v___y_1538_ = v___y_1475_;
v___y_1539_ = v___y_1476_;
v___y_1540_ = v___y_1477_;
goto v___jp_1536_;
}
else
{
lean_dec(v___x_1486_);
lean_dec(v_n_1484_);
lean_dec_ref(v_majorType_1471_);
lean_dec(v_tacticName_1470_);
lean_dec(v_mvarId_1469_);
lean_dec_ref(v_idx_1468_);
return v___x_1573_;
}
}
}
else
{
v___y_1537_ = v___y_1474_;
v___y_1538_ = v___y_1475_;
v___y_1539_ = v___y_1476_;
v___y_1540_ = v___y_1477_;
goto v___jp_1536_;
}
v___jp_1488_:
{
uint8_t v___x_1493_; 
v___x_1493_ = lean_nat_dec_lt(v_idxPos_1466_, v___x_1486_);
if (v___x_1493_ == 0)
{
lean_dec(v___x_1486_);
v_i_1473_ = v_n_1484_;
goto _start;
}
else
{
lean_object* v_indicesPos_1495_; uint8_t v___x_1496_; 
v_indicesPos_1495_ = lean_ctor_get(v_recursorInfo_1467_, 6);
v___x_1496_ = l_List_elem___at___00Lean_Meta_getMajorTypeIndices_spec__0(v___x_1486_, v_indicesPos_1495_);
if (v___x_1496_ == 0)
{
lean_dec(v___x_1486_);
v_i_1473_ = v_n_1484_;
goto _start;
}
else
{
uint8_t v___x_1498_; 
v___x_1498_ = l_Lean_Expr_isFVar(v_arg_1487_);
if (v___x_1498_ == 0)
{
lean_dec(v___x_1486_);
v_i_1473_ = v_n_1484_;
goto _start;
}
else
{
lean_object* v___x_1500_; lean_object* v___x_1501_; 
v___x_1500_ = l_Lean_Expr_fvarId_x21(v_idx_1468_);
v___x_1501_ = l_Lean_FVarId_getDecl___redArg(v___x_1500_, v___y_1489_, v___y_1491_, v___y_1492_);
if (lean_ptr_tag(v___x_1501_) == 0)
{
lean_object* v_a_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v_a_1505_; lean_object* v___x_1507_; uint8_t v_isShared_1508_; uint8_t v_isSharedCheck_1527_; 
v_a_1502_ = lean_ctor_get(v___x_1501_, 0);
lean_inc(v_a_1502_);
lean_dec_ref_known(v___x_1501_, 1);
v___x_1503_ = l_Lean_Expr_fvarId_x21(v_arg_1487_);
v___x_1504_ = l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg(v_a_1502_, v___x_1503_, v___x_1496_, v___y_1490_);
v_a_1505_ = lean_ctor_get(v___x_1504_, 0);
v_isSharedCheck_1527_ = !lean_is_exclusive(v___x_1504_);
if (v_isSharedCheck_1527_ == 0)
{
v___x_1507_ = v___x_1504_;
v_isShared_1508_ = v_isSharedCheck_1527_;
goto v_resetjp_1506_;
}
else
{
lean_inc(v_a_1505_);
lean_dec(v___x_1504_);
v___x_1507_ = lean_box(0);
v_isShared_1508_ = v_isSharedCheck_1527_;
goto v_resetjp_1506_;
}
v_resetjp_1506_:
{
uint8_t v___x_1509_; 
v___x_1509_ = lean_unbox(v_a_1505_);
lean_dec(v_a_1505_);
if (v___x_1509_ == 0)
{
lean_del_object(v___x_1507_);
lean_dec(v___x_1486_);
v_i_1473_ = v_n_1484_;
goto _start;
}
else
{
lean_object* v___x_1512_; 
lean_inc(v_mvarId_1469_);
if (v_isShared_1508_ == 0)
{
lean_ctor_set_tag(v___x_1507_, 1);
lean_ctor_set(v___x_1507_, 0, v_mvarId_1469_);
v___x_1512_ = v___x_1507_;
goto v_reusejp_1511_;
}
else
{
lean_object* v_reuseFailAlloc_1526_; 
v_reuseFailAlloc_1526_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1526_, 0, v_mvarId_1469_);
v___x_1512_ = v_reuseFailAlloc_1526_;
goto v_reusejp_1511_;
}
v_reusejp_1511_:
{
lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; 
v___x_1513_ = lean_obj_once(&l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1, &l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1_once, _init_l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1);
lean_inc_ref(v_idx_1468_);
v___x_1514_ = l_Lean_MessageData_ofExpr(v_idx_1468_);
v___x_1515_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1515_, 0, v___x_1513_);
lean_ctor_set(v___x_1515_, 1, v___x_1514_);
v___x_1516_ = lean_obj_once(&l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__3, &l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__3_once, _init_l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__3);
v___x_1517_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1517_, 0, v___x_1515_);
lean_ctor_set(v___x_1517_, 1, v___x_1516_);
v___x_1518_ = lean_nat_add(v___x_1486_, v_one_1483_);
lean_dec(v___x_1486_);
v___x_1519_ = l_Nat_reprFast(v___x_1518_);
lean_dec(v___x_1518_);
v___x_1520_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1520_, 0, v___x_1519_);
v___x_1521_ = l_Lean_MessageData_ofFormat(v___x_1520_);
v___x_1522_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1522_, 0, v___x_1517_);
lean_ctor_set(v___x_1522_, 1, v___x_1521_);
v___x_1523_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1523_, 0, v___x_1522_);
lean_inc(v_tacticName_1470_);
v___x_1524_ = l_Lean_Meta_throwTacticEx___redArg(v_tacticName_1470_, v___x_1512_, v___x_1523_, v___y_1489_, v___y_1490_, v___y_1491_, v___y_1492_);
lean_dec_ref_known(v___x_1523_, 1);
if (lean_ptr_tag(v___x_1524_) == 0)
{
lean_dec_ref_known(v___x_1524_, 1);
v_i_1473_ = v_n_1484_;
goto _start;
}
else
{
lean_dec(v_n_1484_);
lean_dec_ref(v_majorType_1471_);
lean_dec(v_tacticName_1470_);
lean_dec(v_mvarId_1469_);
lean_dec_ref(v_idx_1468_);
return v___x_1524_;
}
}
}
}
}
else
{
lean_object* v_a_1528_; lean_object* v___x_1530_; uint8_t v_isShared_1531_; uint8_t v_isSharedCheck_1535_; 
lean_dec(v___x_1486_);
lean_dec(v_n_1484_);
lean_dec_ref(v_majorType_1471_);
lean_dec(v_tacticName_1470_);
lean_dec(v_mvarId_1469_);
lean_dec_ref(v_idx_1468_);
v_a_1528_ = lean_ctor_get(v___x_1501_, 0);
v_isSharedCheck_1535_ = !lean_is_exclusive(v___x_1501_);
if (v_isSharedCheck_1535_ == 0)
{
v___x_1530_ = v___x_1501_;
v_isShared_1531_ = v_isSharedCheck_1535_;
goto v_resetjp_1529_;
}
else
{
lean_inc(v_a_1528_);
lean_dec(v___x_1501_);
v___x_1530_ = lean_box(0);
v_isShared_1531_ = v_isSharedCheck_1535_;
goto v_resetjp_1529_;
}
v_resetjp_1529_:
{
lean_object* v___x_1533_; 
if (v_isShared_1531_ == 0)
{
v___x_1533_ = v___x_1530_;
goto v_reusejp_1532_;
}
else
{
lean_object* v_reuseFailAlloc_1534_; 
v_reuseFailAlloc_1534_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1534_, 0, v_a_1528_);
v___x_1533_ = v_reuseFailAlloc_1534_;
goto v_reusejp_1532_;
}
v_reusejp_1532_:
{
return v___x_1533_;
}
}
}
}
}
}
}
v___jp_1536_:
{
uint8_t v___x_1541_; 
v___x_1541_ = lean_nat_dec_lt(v___x_1486_, v_idxPos_1466_);
if (v___x_1541_ == 0)
{
v___y_1489_ = v___y_1537_;
v___y_1490_ = v___y_1538_;
v___y_1491_ = v___y_1539_;
v___y_1492_ = v___y_1540_;
goto v___jp_1488_;
}
else
{
lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v_a_1544_; lean_object* v___x_1546_; uint8_t v_isShared_1547_; uint8_t v_isSharedCheck_1561_; 
v___x_1542_ = l_Lean_Expr_fvarId_x21(v_idx_1468_);
lean_inc(v_arg_1487_);
v___x_1543_ = l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2___redArg(v_arg_1487_, v___x_1542_, v___y_1538_);
v_a_1544_ = lean_ctor_get(v___x_1543_, 0);
v_isSharedCheck_1561_ = !lean_is_exclusive(v___x_1543_);
if (v_isSharedCheck_1561_ == 0)
{
v___x_1546_ = v___x_1543_;
v_isShared_1547_ = v_isSharedCheck_1561_;
goto v_resetjp_1545_;
}
else
{
lean_inc(v_a_1544_);
lean_dec(v___x_1543_);
v___x_1546_ = lean_box(0);
v_isShared_1547_ = v_isSharedCheck_1561_;
goto v_resetjp_1545_;
}
v_resetjp_1545_:
{
uint8_t v___x_1548_; 
v___x_1548_ = lean_unbox(v_a_1544_);
lean_dec(v_a_1544_);
if (v___x_1548_ == 0)
{
lean_del_object(v___x_1546_);
v___y_1489_ = v___y_1537_;
v___y_1490_ = v___y_1538_;
v___y_1491_ = v___y_1539_;
v___y_1492_ = v___y_1540_;
goto v___jp_1488_;
}
else
{
lean_object* v___x_1550_; 
lean_inc(v_mvarId_1469_);
if (v_isShared_1547_ == 0)
{
lean_ctor_set_tag(v___x_1546_, 1);
lean_ctor_set(v___x_1546_, 0, v_mvarId_1469_);
v___x_1550_ = v___x_1546_;
goto v_reusejp_1549_;
}
else
{
lean_object* v_reuseFailAlloc_1560_; 
v_reuseFailAlloc_1560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1560_, 0, v_mvarId_1469_);
v___x_1550_ = v_reuseFailAlloc_1560_;
goto v_reusejp_1549_;
}
v_reusejp_1549_:
{
lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; 
v___x_1551_ = lean_obj_once(&l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1, &l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1_once, _init_l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1);
lean_inc_ref(v_idx_1468_);
v___x_1552_ = l_Lean_MessageData_ofExpr(v_idx_1468_);
v___x_1553_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1553_, 0, v___x_1551_);
lean_ctor_set(v___x_1553_, 1, v___x_1552_);
v___x_1554_ = lean_obj_once(&l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__5, &l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__5_once, _init_l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__5);
v___x_1555_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1555_, 0, v___x_1553_);
lean_ctor_set(v___x_1555_, 1, v___x_1554_);
lean_inc_ref(v_majorType_1471_);
v___x_1556_ = l_Lean_indentExpr(v_majorType_1471_);
v___x_1557_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1557_, 0, v___x_1555_);
lean_ctor_set(v___x_1557_, 1, v___x_1556_);
v___x_1558_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1558_, 0, v___x_1557_);
lean_inc(v_tacticName_1470_);
v___x_1559_ = l_Lean_Meta_throwTacticEx___redArg(v_tacticName_1470_, v___x_1550_, v___x_1558_, v___y_1537_, v___y_1538_, v___y_1539_, v___y_1540_);
lean_dec_ref_known(v___x_1558_, 1);
if (lean_ptr_tag(v___x_1559_) == 0)
{
lean_dec_ref_known(v___x_1559_, 1);
v___y_1489_ = v___y_1537_;
v___y_1490_ = v___y_1538_;
v___y_1491_ = v___y_1539_;
v___y_1492_ = v___y_1540_;
goto v___jp_1488_;
}
else
{
lean_dec(v___x_1486_);
lean_dec(v_n_1484_);
lean_dec_ref(v_majorType_1471_);
lean_dec(v_tacticName_1470_);
lean_dec(v_mvarId_1469_);
lean_dec_ref(v_idx_1468_);
return v___x_1559_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___boxed(lean_object* v___y_1574_, lean_object* v_idxPos_1575_, lean_object* v_recursorInfo_1576_, lean_object* v_idx_1577_, lean_object* v_mvarId_1578_, lean_object* v_tacticName_1579_, lean_object* v_majorType_1580_, lean_object* v_n_1581_, lean_object* v_i_1582_, lean_object* v___y_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_){
_start:
{
lean_object* v_res_1588_; 
v_res_1588_ = l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg(v___y_1574_, v_idxPos_1575_, v_recursorInfo_1576_, v_idx_1577_, v_mvarId_1578_, v_tacticName_1579_, v_majorType_1580_, v_n_1581_, v_i_1582_, v___y_1583_, v___y_1584_, v___y_1585_, v___y_1586_);
lean_dec(v___y_1586_);
lean_dec_ref(v___y_1585_);
lean_dec(v___y_1584_);
lean_dec_ref(v___y_1583_);
lean_dec(v_n_1581_);
lean_dec_ref(v_recursorInfo_1576_);
lean_dec(v_idxPos_1575_);
lean_dec_ref(v___y_1574_);
return v_res_1588_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__1(void){
_start:
{
lean_object* v___x_1590_; lean_object* v___x_1591_; 
v___x_1590_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__0));
v___x_1591_ = l_Lean_stringToMessageData(v___x_1590_);
return v___x_1591_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__3(void){
_start:
{
lean_object* v___x_1593_; lean_object* v___x_1594_; 
v___x_1593_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__2));
v___x_1594_ = l_Lean_stringToMessageData(v___x_1593_);
return v___x_1594_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__5(void){
_start:
{
lean_object* v___x_1596_; lean_object* v___x_1597_; 
v___x_1596_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__4));
v___x_1597_ = l_Lean_stringToMessageData(v___x_1596_);
return v___x_1597_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4(lean_object* v___y_1598_, lean_object* v_recursorInfo_1599_, lean_object* v_mvarId_1600_, lean_object* v_tacticName_1601_, lean_object* v_majorType_1602_, size_t v_sz_1603_, size_t v_i_1604_, lean_object* v_bs_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_, lean_object* v___y_1609_){
_start:
{
uint8_t v___x_1611_; 
v___x_1611_ = lean_usize_dec_lt(v_i_1604_, v_sz_1603_);
if (v___x_1611_ == 0)
{
lean_object* v___x_1612_; 
lean_dec_ref(v_majorType_1602_);
lean_dec(v_tacticName_1601_);
lean_dec(v_mvarId_1600_);
v___x_1612_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1612_, 0, v_bs_1605_);
return v___x_1612_;
}
else
{
lean_object* v_v_1613_; lean_object* v___x_1614_; lean_object* v_bs_x27_1615_; lean_object* v_a_1617_; lean_object* v___x_1622_; uint8_t v___x_1623_; 
v_v_1613_ = lean_array_uget(v_bs_1605_, v_i_1604_);
v___x_1614_ = lean_unsigned_to_nat(0u);
v_bs_x27_1615_ = lean_array_uset(v_bs_1605_, v_i_1604_, v___x_1614_);
v___x_1622_ = lean_array_get_size(v___y_1598_);
v___x_1623_ = lean_nat_dec_le(v___x_1622_, v_v_1613_);
if (v___x_1623_ == 0)
{
lean_object* v_idx_1624_; lean_object* v___y_1626_; lean_object* v___y_1627_; lean_object* v___y_1628_; lean_object* v___y_1629_; uint8_t v___x_1639_; 
v_idx_1624_ = lean_array_fget_borrowed(v___y_1598_, v_v_1613_);
v___x_1639_ = l_Lean_Expr_isFVar(v_idx_1624_);
if (v___x_1639_ == 0)
{
lean_object* v___x_1640_; lean_object* v___x_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; 
lean_inc(v_mvarId_1600_);
v___x_1640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1640_, 0, v_mvarId_1600_);
v___x_1641_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__1);
lean_inc(v_idx_1624_);
v___x_1642_ = l_Lean_MessageData_ofExpr(v_idx_1624_);
v___x_1643_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1643_, 0, v___x_1641_);
lean_ctor_set(v___x_1643_, 1, v___x_1642_);
v___x_1644_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__3, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__3);
v___x_1645_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1645_, 0, v___x_1643_);
lean_ctor_set(v___x_1645_, 1, v___x_1644_);
lean_inc_ref(v_majorType_1602_);
v___x_1646_ = l_Lean_indentExpr(v_majorType_1602_);
v___x_1647_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1647_, 0, v___x_1645_);
lean_ctor_set(v___x_1647_, 1, v___x_1646_);
v___x_1648_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1648_, 0, v___x_1647_);
lean_inc(v_tacticName_1601_);
v___x_1649_ = l_Lean_Meta_throwTacticEx___redArg(v_tacticName_1601_, v___x_1640_, v___x_1648_, v___y_1606_, v___y_1607_, v___y_1608_, v___y_1609_);
lean_dec_ref_known(v___x_1648_, 1);
if (lean_ptr_tag(v___x_1649_) == 0)
{
lean_dec_ref_known(v___x_1649_, 1);
v___y_1626_ = v___y_1606_;
v___y_1627_ = v___y_1607_;
v___y_1628_ = v___y_1608_;
v___y_1629_ = v___y_1609_;
goto v___jp_1625_;
}
else
{
lean_object* v_a_1650_; lean_object* v___x_1652_; uint8_t v_isShared_1653_; uint8_t v_isSharedCheck_1657_; 
lean_dec_ref(v_bs_x27_1615_);
lean_dec(v_v_1613_);
lean_dec_ref(v_majorType_1602_);
lean_dec(v_tacticName_1601_);
lean_dec(v_mvarId_1600_);
v_a_1650_ = lean_ctor_get(v___x_1649_, 0);
v_isSharedCheck_1657_ = !lean_is_exclusive(v___x_1649_);
if (v_isSharedCheck_1657_ == 0)
{
v___x_1652_ = v___x_1649_;
v_isShared_1653_ = v_isSharedCheck_1657_;
goto v_resetjp_1651_;
}
else
{
lean_inc(v_a_1650_);
lean_dec(v___x_1649_);
v___x_1652_ = lean_box(0);
v_isShared_1653_ = v_isSharedCheck_1657_;
goto v_resetjp_1651_;
}
v_resetjp_1651_:
{
lean_object* v___x_1655_; 
if (v_isShared_1653_ == 0)
{
v___x_1655_ = v___x_1652_;
goto v_reusejp_1654_;
}
else
{
lean_object* v_reuseFailAlloc_1656_; 
v_reuseFailAlloc_1656_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1656_, 0, v_a_1650_);
v___x_1655_ = v_reuseFailAlloc_1656_;
goto v_reusejp_1654_;
}
v_reusejp_1654_:
{
return v___x_1655_;
}
}
}
}
else
{
v___y_1626_ = v___y_1606_;
v___y_1627_ = v___y_1607_;
v___y_1628_ = v___y_1608_;
v___y_1629_ = v___y_1609_;
goto v___jp_1625_;
}
v___jp_1625_:
{
lean_object* v___x_1630_; 
lean_inc_ref(v_majorType_1602_);
lean_inc(v_tacticName_1601_);
lean_inc(v_mvarId_1600_);
lean_inc(v_idx_1624_);
v___x_1630_ = l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg(v___y_1598_, v_v_1613_, v_recursorInfo_1599_, v_idx_1624_, v_mvarId_1600_, v_tacticName_1601_, v_majorType_1602_, v___x_1622_, v___x_1622_, v___y_1626_, v___y_1627_, v___y_1628_, v___y_1629_);
lean_dec(v_v_1613_);
if (lean_ptr_tag(v___x_1630_) == 0)
{
lean_dec_ref_known(v___x_1630_, 1);
lean_inc(v_idx_1624_);
v_a_1617_ = v_idx_1624_;
goto v___jp_1616_;
}
else
{
lean_object* v_a_1631_; lean_object* v___x_1633_; uint8_t v_isShared_1634_; uint8_t v_isSharedCheck_1638_; 
lean_dec_ref(v_bs_x27_1615_);
lean_dec_ref(v_majorType_1602_);
lean_dec(v_tacticName_1601_);
lean_dec(v_mvarId_1600_);
v_a_1631_ = lean_ctor_get(v___x_1630_, 0);
v_isSharedCheck_1638_ = !lean_is_exclusive(v___x_1630_);
if (v_isSharedCheck_1638_ == 0)
{
v___x_1633_ = v___x_1630_;
v_isShared_1634_ = v_isSharedCheck_1638_;
goto v_resetjp_1632_;
}
else
{
lean_inc(v_a_1631_);
lean_dec(v___x_1630_);
v___x_1633_ = lean_box(0);
v_isShared_1634_ = v_isSharedCheck_1638_;
goto v_resetjp_1632_;
}
v_resetjp_1632_:
{
lean_object* v___x_1636_; 
if (v_isShared_1634_ == 0)
{
v___x_1636_ = v___x_1633_;
goto v_reusejp_1635_;
}
else
{
lean_object* v_reuseFailAlloc_1637_; 
v_reuseFailAlloc_1637_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1637_, 0, v_a_1631_);
v___x_1636_ = v_reuseFailAlloc_1637_;
goto v_reusejp_1635_;
}
v_reusejp_1635_:
{
return v___x_1636_;
}
}
}
}
}
else
{
lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; 
lean_dec(v_v_1613_);
lean_inc(v_mvarId_1600_);
v___x_1658_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1658_, 0, v_mvarId_1600_);
v___x_1659_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__5, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__5);
lean_inc_ref(v_majorType_1602_);
v___x_1660_ = l_Lean_indentExpr(v_majorType_1602_);
v___x_1661_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1661_, 0, v___x_1659_);
lean_ctor_set(v___x_1661_, 1, v___x_1660_);
v___x_1662_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1662_, 0, v___x_1661_);
lean_inc(v_tacticName_1601_);
v___x_1663_ = l_Lean_Meta_throwTacticEx___redArg(v_tacticName_1601_, v___x_1658_, v___x_1662_, v___y_1606_, v___y_1607_, v___y_1608_, v___y_1609_);
lean_dec_ref_known(v___x_1662_, 1);
if (lean_ptr_tag(v___x_1663_) == 0)
{
lean_object* v_a_1664_; 
v_a_1664_ = lean_ctor_get(v___x_1663_, 0);
lean_inc(v_a_1664_);
lean_dec_ref_known(v___x_1663_, 1);
v_a_1617_ = v_a_1664_;
goto v___jp_1616_;
}
else
{
lean_object* v_a_1665_; lean_object* v___x_1667_; uint8_t v_isShared_1668_; uint8_t v_isSharedCheck_1672_; 
lean_dec_ref(v_bs_x27_1615_);
lean_dec_ref(v_majorType_1602_);
lean_dec(v_tacticName_1601_);
lean_dec(v_mvarId_1600_);
v_a_1665_ = lean_ctor_get(v___x_1663_, 0);
v_isSharedCheck_1672_ = !lean_is_exclusive(v___x_1663_);
if (v_isSharedCheck_1672_ == 0)
{
v___x_1667_ = v___x_1663_;
v_isShared_1668_ = v_isSharedCheck_1672_;
goto v_resetjp_1666_;
}
else
{
lean_inc(v_a_1665_);
lean_dec(v___x_1663_);
v___x_1667_ = lean_box(0);
v_isShared_1668_ = v_isSharedCheck_1672_;
goto v_resetjp_1666_;
}
v_resetjp_1666_:
{
lean_object* v___x_1670_; 
if (v_isShared_1668_ == 0)
{
v___x_1670_ = v___x_1667_;
goto v_reusejp_1669_;
}
else
{
lean_object* v_reuseFailAlloc_1671_; 
v_reuseFailAlloc_1671_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1671_, 0, v_a_1665_);
v___x_1670_ = v_reuseFailAlloc_1671_;
goto v_reusejp_1669_;
}
v_reusejp_1669_:
{
return v___x_1670_;
}
}
}
}
v___jp_1616_:
{
size_t v___x_1618_; size_t v___x_1619_; lean_object* v___x_1620_; 
v___x_1618_ = ((size_t)1ULL);
v___x_1619_ = lean_usize_add(v_i_1604_, v___x_1618_);
v___x_1620_ = lean_array_uset(v_bs_x27_1615_, v_i_1604_, v_a_1617_);
v_i_1604_ = v___x_1619_;
v_bs_1605_ = v___x_1620_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___boxed(lean_object* v___y_1673_, lean_object* v_recursorInfo_1674_, lean_object* v_mvarId_1675_, lean_object* v_tacticName_1676_, lean_object* v_majorType_1677_, lean_object* v_sz_1678_, lean_object* v_i_1679_, lean_object* v_bs_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_){
_start:
{
size_t v_sz_boxed_1686_; size_t v_i_boxed_1687_; lean_object* v_res_1688_; 
v_sz_boxed_1686_ = lean_unbox_usize(v_sz_1678_);
lean_dec(v_sz_1678_);
v_i_boxed_1687_ = lean_unbox_usize(v_i_1679_);
lean_dec(v_i_1679_);
v_res_1688_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4(v___y_1673_, v_recursorInfo_1674_, v_mvarId_1675_, v_tacticName_1676_, v_majorType_1677_, v_sz_boxed_1686_, v_i_boxed_1687_, v_bs_1680_, v___y_1681_, v___y_1682_, v___y_1683_, v___y_1684_);
lean_dec(v___y_1684_);
lean_dec_ref(v___y_1683_);
lean_dec(v___y_1682_);
lean_dec_ref(v___y_1681_);
lean_dec_ref(v_recursorInfo_1674_);
lean_dec_ref(v___y_1673_);
return v_res_1688_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMajorTypeIndices(lean_object* v_mvarId_1689_, lean_object* v_tacticName_1690_, lean_object* v_recursorInfo_1691_, lean_object* v_majorType_1692_, lean_object* v_a_1693_, lean_object* v_a_1694_, lean_object* v_a_1695_, lean_object* v_a_1696_){
_start:
{
lean_object* v___y_1699_; uint8_t v___x_1705_; 
v___x_1705_ = l_Lean_Expr_isApp(v_majorType_1692_);
if (v___x_1705_ == 0)
{
lean_object* v___x_1706_; 
v___x_1706_ = ((lean_object*)(l_Lean_Meta_instInhabitedInductionSubgoal_default___closed__0));
v___y_1699_ = v___x_1706_;
goto v___jp_1698_;
}
else
{
lean_object* v___x_1707_; lean_object* v___x_1708_; 
v___x_1707_ = l_Lean_Expr_getAppNumArgs(v_majorType_1692_);
v___x_1708_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1707_, v_majorType_1692_);
lean_dec(v___x_1707_);
v___y_1699_ = v___x_1708_;
goto v___jp_1698_;
}
v___jp_1698_:
{
lean_object* v_indicesPos_1700_; lean_object* v___x_1701_; size_t v_sz_1702_; size_t v___x_1703_; lean_object* v___x_1704_; 
v_indicesPos_1700_ = lean_ctor_get(v_recursorInfo_1691_, 6);
lean_inc(v_indicesPos_1700_);
v___x_1701_ = lean_array_mk(v_indicesPos_1700_);
v_sz_1702_ = lean_array_size(v___x_1701_);
v___x_1703_ = ((size_t)0ULL);
v___x_1704_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4(v___y_1699_, v_recursorInfo_1691_, v_mvarId_1689_, v_tacticName_1690_, v_majorType_1692_, v_sz_1702_, v___x_1703_, v___x_1701_, v_a_1693_, v_a_1694_, v_a_1695_, v_a_1696_);
lean_dec_ref(v_recursorInfo_1691_);
lean_dec_ref(v___y_1699_);
return v___x_1704_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMajorTypeIndices___boxed(lean_object* v_mvarId_1709_, lean_object* v_tacticName_1710_, lean_object* v_recursorInfo_1711_, lean_object* v_majorType_1712_, lean_object* v_a_1713_, lean_object* v_a_1714_, lean_object* v_a_1715_, lean_object* v_a_1716_, lean_object* v_a_1717_){
_start:
{
lean_object* v_res_1718_; 
v_res_1718_ = l_Lean_Meta_getMajorTypeIndices(v_mvarId_1709_, v_tacticName_1710_, v_recursorInfo_1711_, v_majorType_1712_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_);
lean_dec(v_a_1716_);
lean_dec_ref(v_a_1715_);
lean_dec(v_a_1714_);
lean_dec_ref(v_a_1713_);
return v_res_1718_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3(lean_object* v___y_1719_, lean_object* v_idxPos_1720_, lean_object* v_recursorInfo_1721_, lean_object* v_idx_1722_, lean_object* v_mvarId_1723_, lean_object* v_tacticName_1724_, lean_object* v_majorType_1725_, lean_object* v_n_1726_, lean_object* v_i_1727_, lean_object* v_a_1728_, lean_object* v___y_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_, lean_object* v___y_1732_){
_start:
{
lean_object* v___x_1734_; 
v___x_1734_ = l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg(v___y_1719_, v_idxPos_1720_, v_recursorInfo_1721_, v_idx_1722_, v_mvarId_1723_, v_tacticName_1724_, v_majorType_1725_, v_n_1726_, v_i_1727_, v___y_1729_, v___y_1730_, v___y_1731_, v___y_1732_);
return v___x_1734_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___boxed(lean_object* v___y_1735_, lean_object* v_idxPos_1736_, lean_object* v_recursorInfo_1737_, lean_object* v_idx_1738_, lean_object* v_mvarId_1739_, lean_object* v_tacticName_1740_, lean_object* v_majorType_1741_, lean_object* v_n_1742_, lean_object* v_i_1743_, lean_object* v_a_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_){
_start:
{
lean_object* v_res_1750_; 
v_res_1750_ = l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3(v___y_1735_, v_idxPos_1736_, v_recursorInfo_1737_, v_idx_1738_, v_mvarId_1739_, v_tacticName_1740_, v_majorType_1741_, v_n_1742_, v_i_1743_, v_a_1744_, v___y_1745_, v___y_1746_, v___y_1747_, v___y_1748_);
lean_dec(v___y_1748_);
lean_dec_ref(v___y_1747_);
lean_dec(v___y_1746_);
lean_dec_ref(v___y_1745_);
lean_dec(v_n_1742_);
lean_dec_ref(v_recursorInfo_1737_);
lean_dec(v_idxPos_1736_);
lean_dec_ref(v___y_1735_);
return v_res_1750_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1___redArg(lean_object* v_name_1751_, lean_object* v_msg_1752_, lean_object* v___y_1753_, lean_object* v___y_1754_, lean_object* v___y_1755_, lean_object* v___y_1756_){
_start:
{
lean_object* v_ref_1758_; lean_object* v_msg_1759_; lean_object* v___x_1760_; lean_object* v_a_1761_; lean_object* v___x_1763_; uint8_t v_isShared_1764_; uint8_t v_isSharedCheck_1769_; 
v_ref_1758_ = lean_ctor_get(v___y_1755_, 2);
v_msg_1759_ = l_Lean_MessageData_tagWithErrorName(v_msg_1752_, v_name_1751_);
v___x_1760_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1_spec__2(v_msg_1759_, v___y_1753_, v___y_1754_, v___y_1755_, v___y_1756_);
v_a_1761_ = lean_ctor_get(v___x_1760_, 0);
v_isSharedCheck_1769_ = !lean_is_exclusive(v___x_1760_);
if (v_isSharedCheck_1769_ == 0)
{
v___x_1763_ = v___x_1760_;
v_isShared_1764_ = v_isSharedCheck_1769_;
goto v_resetjp_1762_;
}
else
{
lean_inc(v_a_1761_);
lean_dec(v___x_1760_);
v___x_1763_ = lean_box(0);
v_isShared_1764_ = v_isSharedCheck_1769_;
goto v_resetjp_1762_;
}
v_resetjp_1762_:
{
lean_object* v___x_1765_; lean_object* v___x_1767_; 
lean_inc(v_ref_1758_);
v___x_1765_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1765_, 0, v_ref_1758_);
lean_ctor_set(v___x_1765_, 1, v_a_1761_);
if (v_isShared_1764_ == 0)
{
lean_ctor_set_tag(v___x_1763_, 1);
lean_ctor_set(v___x_1763_, 0, v___x_1765_);
v___x_1767_ = v___x_1763_;
goto v_reusejp_1766_;
}
else
{
lean_object* v_reuseFailAlloc_1768_; 
v_reuseFailAlloc_1768_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1768_, 0, v___x_1765_);
v___x_1767_ = v_reuseFailAlloc_1768_;
goto v_reusejp_1766_;
}
v_reusejp_1766_:
{
return v___x_1767_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1___redArg___boxed(lean_object* v_name_1770_, lean_object* v_msg_1771_, lean_object* v___y_1772_, lean_object* v___y_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_){
_start:
{
lean_object* v_res_1777_; 
v_res_1777_ = l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1___redArg(v_name_1770_, v_msg_1771_, v___y_1772_, v___y_1773_, v___y_1774_, v___y_1775_);
lean_dec(v___y_1775_);
lean_dec_ref(v___y_1774_);
lean_dec(v___y_1773_);
lean_dec_ref(v___y_1772_);
return v_res_1777_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Meta_mkRecursorAppPrefix_spec__0(lean_object* v_a_1778_, lean_object* v___x_1779_, lean_object* v_mvarId_1780_, lean_object* v_tacticName_1781_, lean_object* v_x_1782_, lean_object* v_x_1783_, lean_object* v___y_1784_, lean_object* v___y_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_){
_start:
{
if (!lean_is_scalar(v_x_1783_))
{
lean_object* v_head_1790_; 
v_head_1790_ = lean_ctor_get(v_x_1783_, 0);
lean_inc(v_head_1790_);
if (!lean_is_scalar(v_head_1790_))
{
lean_object* v_tail_1805_; lean_object* v_fst_1806_; lean_object* v_snd_1807_; lean_object* v___x_1809_; uint8_t v_isShared_1810_; uint8_t v_isSharedCheck_1831_; 
v_tail_1805_ = lean_ctor_get(v_x_1783_, 1);
lean_inc(v_tail_1805_);
lean_dec_ref_known(v_x_1783_, 2);
v_fst_1806_ = lean_ctor_get(v_x_1782_, 0);
v_snd_1807_ = lean_ctor_get(v_x_1782_, 1);
v_isSharedCheck_1831_ = !lean_is_exclusive(v_x_1782_);
if (v_isSharedCheck_1831_ == 0)
{
v___x_1809_ = v_x_1782_;
v_isShared_1810_ = v_isSharedCheck_1831_;
goto v_resetjp_1808_;
}
else
{
lean_inc(v_snd_1807_);
lean_inc(v_fst_1806_);
lean_dec(v_x_1782_);
v___x_1809_ = lean_box(0);
v_isShared_1810_ = v_isSharedCheck_1831_;
goto v_resetjp_1808_;
}
v_resetjp_1808_:
{
lean_object* v_idx_1811_; lean_object* v___x_1813_; uint8_t v_isShared_1814_; uint8_t v_isSharedCheck_1830_; 
v_idx_1811_ = lean_ctor_get(v_head_1790_, 0);
v_isSharedCheck_1830_ = !lean_is_exclusive(v_head_1790_);
if (v_isSharedCheck_1830_ == 0)
{
v___x_1813_ = v_head_1790_;
v_isShared_1814_ = v_isSharedCheck_1830_;
goto v_resetjp_1812_;
}
else
{
lean_inc(v_idx_1811_);
lean_dec(v_head_1790_);
v___x_1813_ = lean_box(0);
v_isShared_1814_ = v_isSharedCheck_1830_;
goto v_resetjp_1812_;
}
v_resetjp_1812_:
{
lean_object* v___x_1815_; uint8_t v___x_1816_; 
v___x_1815_ = lean_array_get_size(v___x_1779_);
v___x_1816_ = lean_nat_dec_le(v___x_1815_, v_idx_1811_);
if (v___x_1816_ == 0)
{
lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v___x_1820_; 
lean_del_object(v___x_1813_);
v___x_1817_ = lean_array_fget_borrowed(v___x_1779_, v_idx_1811_);
lean_dec(v_idx_1811_);
lean_inc(v___x_1817_);
v___x_1818_ = lean_array_push(v_fst_1806_, v___x_1817_);
if (v_isShared_1810_ == 0)
{
lean_ctor_set(v___x_1809_, 0, v___x_1818_);
v___x_1820_ = v___x_1809_;
goto v_reusejp_1819_;
}
else
{
lean_object* v_reuseFailAlloc_1822_; 
v_reuseFailAlloc_1822_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1822_, 0, v___x_1818_);
lean_ctor_set(v_reuseFailAlloc_1822_, 1, v_snd_1807_);
v___x_1820_ = v_reuseFailAlloc_1822_;
goto v_reusejp_1819_;
}
v_reusejp_1819_:
{
v_x_1782_ = v___x_1820_;
v_x_1783_ = v_tail_1805_;
goto _start;
}
}
else
{
lean_object* v___x_1824_; 
lean_dec(v_idx_1811_);
lean_del_object(v___x_1809_);
lean_dec(v_snd_1807_);
lean_dec(v_fst_1806_);
lean_inc(v_mvarId_1780_);
if (v_isShared_1814_ == 0)
{
lean_ctor_set(v___x_1813_, 0, v_mvarId_1780_);
v___x_1824_ = v___x_1813_;
goto v_reusejp_1823_;
}
else
{
lean_object* v_reuseFailAlloc_1829_; 
v_reuseFailAlloc_1829_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1829_, 0, v_mvarId_1780_);
v___x_1824_ = v_reuseFailAlloc_1829_;
goto v_reusejp_1823_;
}
v_reusejp_1823_:
{
lean_object* v___x_1825_; lean_object* v___x_1826_; 
v___x_1825_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9);
lean_inc(v_tacticName_1781_);
v___x_1826_ = l_Lean_Meta_throwTacticEx___redArg(v_tacticName_1781_, v___x_1824_, v___x_1825_, v___y_1784_, v___y_1785_, v___y_1786_, v___y_1787_);
if (lean_ptr_tag(v___x_1826_) == 0)
{
lean_object* v_a_1827_; 
v_a_1827_ = lean_ctor_get(v___x_1826_, 0);
lean_inc(v_a_1827_);
lean_dec_ref_known(v___x_1826_, 1);
v_x_1782_ = v_a_1827_;
v_x_1783_ = v_tail_1805_;
goto _start;
}
else
{
lean_dec(v_tail_1805_);
lean_dec(v_tacticName_1781_);
lean_dec(v_mvarId_1780_);
lean_dec(v_a_1778_);
return v___x_1826_;
}
}
}
}
}
}
else
{
lean_object* v_tail_1791_; lean_object* v_fst_1792_; lean_object* v___x_1794_; uint8_t v_isShared_1795_; uint8_t v_isSharedCheck_1803_; 
v_tail_1791_ = lean_ctor_get(v_x_1783_, 1);
lean_inc(v_tail_1791_);
lean_dec_ref_known(v_x_1783_, 2);
v_fst_1792_ = lean_ctor_get(v_x_1782_, 0);
v_isSharedCheck_1803_ = !lean_is_exclusive(v_x_1782_);
if (v_isSharedCheck_1803_ == 0)
{
lean_object* v_unused_1804_; 
v_unused_1804_ = lean_ctor_get(v_x_1782_, 1);
lean_dec(v_unused_1804_);
v___x_1794_ = v_x_1782_;
v_isShared_1795_ = v_isSharedCheck_1803_;
goto v_resetjp_1793_;
}
else
{
lean_inc(v_fst_1792_);
lean_dec(v_x_1782_);
v___x_1794_ = lean_box(0);
v_isShared_1795_ = v_isSharedCheck_1803_;
goto v_resetjp_1793_;
}
v_resetjp_1793_:
{
lean_object* v___x_1796_; uint8_t v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1800_; 
lean_inc(v_a_1778_);
v___x_1796_ = lean_array_push(v_fst_1792_, v_a_1778_);
v___x_1797_ = 1;
v___x_1798_ = lean_box(v___x_1797_);
if (v_isShared_1795_ == 0)
{
lean_ctor_set(v___x_1794_, 1, v___x_1798_);
lean_ctor_set(v___x_1794_, 0, v___x_1796_);
v___x_1800_ = v___x_1794_;
goto v_reusejp_1799_;
}
else
{
lean_object* v_reuseFailAlloc_1802_; 
v_reuseFailAlloc_1802_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1802_, 0, v___x_1796_);
lean_ctor_set(v_reuseFailAlloc_1802_, 1, v___x_1798_);
v___x_1800_ = v_reuseFailAlloc_1802_;
goto v_reusejp_1799_;
}
v_reusejp_1799_:
{
v_x_1782_ = v___x_1800_;
v_x_1783_ = v_tail_1791_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_1789_; 
lean_dec(v_tacticName_1781_);
lean_dec(v_mvarId_1780_);
lean_dec(v_a_1778_);
v___x_1789_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1789_, 0, v_x_1782_);
return v___x_1789_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Meta_mkRecursorAppPrefix_spec__0___boxed(lean_object* v_a_1832_, lean_object* v___x_1833_, lean_object* v_mvarId_1834_, lean_object* v_tacticName_1835_, lean_object* v_x_1836_, lean_object* v_x_1837_, lean_object* v___y_1838_, lean_object* v___y_1839_, lean_object* v___y_1840_, lean_object* v___y_1841_, lean_object* v___y_1842_){
_start:
{
lean_object* v_res_1843_; 
v_res_1843_ = l_List_foldlM___at___00Lean_Meta_mkRecursorAppPrefix_spec__0(v_a_1832_, v___x_1833_, v_mvarId_1834_, v_tacticName_1835_, v_x_1836_, v_x_1837_, v___y_1838_, v___y_1839_, v___y_1840_, v___y_1841_);
lean_dec(v___y_1841_);
lean_dec_ref(v___y_1840_);
lean_dec(v___y_1839_);
lean_dec_ref(v___y_1838_);
lean_dec_ref(v___x_1833_);
return v_res_1843_;
}
}
static lean_object* _init_l_Lean_Meta_mkRecursorAppPrefix___closed__8(void){
_start:
{
lean_object* v___x_1859_; lean_object* v___x_1860_; 
v___x_1859_ = ((lean_object*)(l_Lean_Meta_mkRecursorAppPrefix___closed__7));
v___x_1860_ = l_Lean_stringToMessageData(v___x_1859_);
return v___x_1860_;
}
}
static lean_object* _init_l_Lean_Meta_mkRecursorAppPrefix___closed__10(void){
_start:
{
lean_object* v___x_1862_; lean_object* v___x_1863_; 
v___x_1862_ = ((lean_object*)(l_Lean_Meta_mkRecursorAppPrefix___closed__9));
v___x_1863_ = l_Lean_stringToMessageData(v___x_1862_);
return v___x_1863_;
}
}
static lean_object* _init_l_Lean_Meta_mkRecursorAppPrefix___closed__13(void){
_start:
{
lean_object* v___x_1867_; lean_object* v___x_1868_; 
v___x_1867_ = ((lean_object*)(l_Lean_Meta_mkRecursorAppPrefix___closed__12));
v___x_1868_ = l_Lean_MessageData_ofFormat(v___x_1867_);
return v___x_1868_;
}
}
static lean_object* _init_l_Lean_Meta_mkRecursorAppPrefix___closed__14(void){
_start:
{
lean_object* v___x_1869_; lean_object* v___x_1870_; 
v___x_1869_ = lean_obj_once(&l_Lean_Meta_mkRecursorAppPrefix___closed__13, &l_Lean_Meta_mkRecursorAppPrefix___closed__13_once, _init_l_Lean_Meta_mkRecursorAppPrefix___closed__13);
v___x_1870_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1870_, 0, v___x_1869_);
return v___x_1870_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkRecursorAppPrefix(lean_object* v_mvarId_1871_, lean_object* v_tacticName_1872_, lean_object* v_majorFVarId_1873_, lean_object* v_recursorInfo_1874_, lean_object* v_indices_1875_, lean_object* v_a_1876_, lean_object* v_a_1877_, lean_object* v_a_1878_, lean_object* v_a_1879_){
_start:
{
lean_object* v___y_1882_; uint8_t v___y_1883_; lean_object* v_motive_1884_; lean_object* v___y_1885_; lean_object* v___y_1886_; lean_object* v___y_1887_; lean_object* v___y_1888_; lean_object* v_major_1901_; lean_object* v___x_1902_; 
lean_inc(v_majorFVarId_1873_);
v_major_1901_ = l_Lean_mkFVar(v_majorFVarId_1873_);
lean_inc(v_mvarId_1871_);
v___x_1902_ = l_Lean_MVarId_getType(v_mvarId_1871_, v_a_1876_, v_a_1877_, v_a_1878_, v_a_1879_);
if (lean_ptr_tag(v___x_1902_) == 0)
{
lean_object* v_a_1903_; lean_object* v___x_1905_; uint8_t v_isShared_1906_; uint8_t v_isSharedCheck_2044_; 
v_a_1903_ = lean_ctor_get(v___x_1902_, 0);
v_isSharedCheck_2044_ = !lean_is_exclusive(v___x_1902_);
if (v_isSharedCheck_2044_ == 0)
{
v___x_1905_ = v___x_1902_;
v_isShared_1906_ = v_isSharedCheck_2044_;
goto v_resetjp_1904_;
}
else
{
lean_inc(v_a_1903_);
lean_dec(v___x_1902_);
v___x_1905_ = lean_box(0);
v_isShared_1906_ = v_isSharedCheck_2044_;
goto v_resetjp_1904_;
}
v_resetjp_1904_:
{
lean_object* v___y_1908_; lean_object* v___y_1909_; lean_object* v___y_1910_; lean_object* v___y_1911_; uint8_t v___y_1912_; uint8_t v___y_1913_; lean_object* v___y_1914_; lean_object* v___y_1915_; lean_object* v___y_1916_; lean_object* v___y_1917_; lean_object* v___x_1933_; 
lean_inc(v_a_1903_);
v___x_1933_ = l_Lean_Meta_getLevel(v_a_1903_, v_a_1876_, v_a_1877_, v_a_1878_, v_a_1879_);
if (lean_ptr_tag(v___x_1933_) == 0)
{
lean_object* v_a_1934_; lean_object* v___x_1935_; 
v_a_1934_ = lean_ctor_get(v___x_1933_, 0);
lean_inc(v_a_1934_);
lean_dec_ref_known(v___x_1933_, 1);
v___x_1935_ = l_Lean_Meta_normalizeLevel(v_a_1934_, v_a_1876_, v_a_1877_, v_a_1878_, v_a_1879_);
if (lean_ptr_tag(v___x_1935_) == 0)
{
lean_object* v_a_1936_; lean_object* v_majorTypeFn_1938_; lean_object* v_majorTypeArgs_1939_; lean_object* v___y_1940_; lean_object* v___y_1941_; lean_object* v___y_1942_; lean_object* v___y_1943_; lean_object* v___x_1999_; 
v_a_1936_ = lean_ctor_get(v___x_1935_, 0);
lean_inc(v_a_1936_);
lean_dec_ref_known(v___x_1935_, 1);
v___x_1999_ = l_Lean_FVarId_getDecl___redArg(v_majorFVarId_1873_, v_a_1876_, v_a_1878_, v_a_1879_);
if (lean_ptr_tag(v___x_1999_) == 0)
{
lean_object* v_a_2000_; lean_object* v_typeName_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; 
v_a_2000_ = lean_ctor_get(v___x_1999_, 0);
lean_inc(v_a_2000_);
lean_dec_ref_known(v___x_1999_, 1);
v_typeName_2001_ = lean_ctor_get(v_recursorInfo_1874_, 1);
v___x_2002_ = l_Lean_LocalDecl_type(v_a_2000_);
lean_dec(v_a_2000_);
lean_inc_ref(v___x_2002_);
v___x_2003_ = l_Lean_Meta_whnfUntil(v___x_2002_, v_typeName_2001_, v_a_1876_, v_a_1877_, v_a_1878_, v_a_1879_);
if (lean_ptr_tag(v___x_2003_) == 0)
{
lean_object* v_a_2004_; 
v_a_2004_ = lean_ctor_get(v___x_2003_, 0);
lean_inc(v_a_2004_);
lean_dec_ref_known(v___x_2003_, 1);
if (lean_obj_tag(v_a_2004_) == 1)
{
lean_object* v_val_2005_; lean_object* v___x_2006_; uint8_t v___x_2007_; 
lean_dec_ref(v___x_2002_);
v_val_2005_ = lean_ctor_get(v_a_2004_, 0);
lean_inc(v_val_2005_);
lean_dec_ref_known(v_a_2004_, 1);
v___x_2006_ = l_Lean_Expr_getAppFn(v_val_2005_);
v___x_2007_ = l_Lean_Expr_isApp(v_val_2005_);
if (v___x_2007_ == 0)
{
lean_object* v___x_2008_; 
lean_dec(v_val_2005_);
v___x_2008_ = ((lean_object*)(l_Lean_Meta_instInhabitedInductionSubgoal_default___closed__0));
v_majorTypeFn_1938_ = v___x_2006_;
v_majorTypeArgs_1939_ = v___x_2008_;
v___y_1940_ = v_a_1876_;
v___y_1941_ = v_a_1877_;
v___y_1942_ = v_a_1878_;
v___y_1943_ = v_a_1879_;
goto v___jp_1937_;
}
else
{
lean_object* v___x_2009_; lean_object* v___x_2010_; 
v___x_2009_ = l_Lean_Expr_getAppNumArgs(v_val_2005_);
v___x_2010_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2009_, v_val_2005_);
lean_dec(v_val_2005_);
lean_dec(v___x_2009_);
v_majorTypeFn_1938_ = v___x_2006_;
v_majorTypeArgs_1939_ = v___x_2010_;
v___y_1940_ = v_a_1876_;
v___y_1941_ = v_a_1877_;
v___y_1942_ = v_a_1878_;
v___y_1943_ = v_a_1879_;
goto v___jp_1937_;
}
}
else
{
lean_object* v___x_2011_; 
lean_dec(v_a_2004_);
lean_dec(v_a_1936_);
lean_del_object(v___x_1905_);
lean_dec(v_a_1903_);
lean_dec_ref(v_major_1901_);
lean_dec_ref(v_recursorInfo_1874_);
v___x_2011_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg(v_tacticName_1872_, v_mvarId_1871_, v___x_2002_, v_a_1876_, v_a_1877_, v_a_1878_, v_a_1879_);
return v___x_2011_;
}
}
else
{
lean_object* v_a_2012_; lean_object* v___x_2014_; uint8_t v_isShared_2015_; uint8_t v_isSharedCheck_2019_; 
lean_dec_ref(v___x_2002_);
lean_dec(v_a_1936_);
lean_del_object(v___x_1905_);
lean_dec(v_a_1903_);
lean_dec_ref(v_major_1901_);
lean_dec_ref(v_recursorInfo_1874_);
lean_dec(v_tacticName_1872_);
lean_dec(v_mvarId_1871_);
v_a_2012_ = lean_ctor_get(v___x_2003_, 0);
v_isSharedCheck_2019_ = !lean_is_exclusive(v___x_2003_);
if (v_isSharedCheck_2019_ == 0)
{
v___x_2014_ = v___x_2003_;
v_isShared_2015_ = v_isSharedCheck_2019_;
goto v_resetjp_2013_;
}
else
{
lean_inc(v_a_2012_);
lean_dec(v___x_2003_);
v___x_2014_ = lean_box(0);
v_isShared_2015_ = v_isSharedCheck_2019_;
goto v_resetjp_2013_;
}
v_resetjp_2013_:
{
lean_object* v___x_2017_; 
if (v_isShared_2015_ == 0)
{
v___x_2017_ = v___x_2014_;
goto v_reusejp_2016_;
}
else
{
lean_object* v_reuseFailAlloc_2018_; 
v_reuseFailAlloc_2018_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2018_, 0, v_a_2012_);
v___x_2017_ = v_reuseFailAlloc_2018_;
goto v_reusejp_2016_;
}
v_reusejp_2016_:
{
return v___x_2017_;
}
}
}
}
else
{
lean_object* v_a_2020_; lean_object* v___x_2022_; uint8_t v_isShared_2023_; uint8_t v_isSharedCheck_2027_; 
lean_dec(v_a_1936_);
lean_del_object(v___x_1905_);
lean_dec(v_a_1903_);
lean_dec_ref(v_major_1901_);
lean_dec_ref(v_recursorInfo_1874_);
lean_dec(v_tacticName_1872_);
lean_dec(v_mvarId_1871_);
v_a_2020_ = lean_ctor_get(v___x_1999_, 0);
v_isSharedCheck_2027_ = !lean_is_exclusive(v___x_1999_);
if (v_isSharedCheck_2027_ == 0)
{
v___x_2022_ = v___x_1999_;
v_isShared_2023_ = v_isSharedCheck_2027_;
goto v_resetjp_2021_;
}
else
{
lean_inc(v_a_2020_);
lean_dec(v___x_1999_);
v___x_2022_ = lean_box(0);
v_isShared_2023_ = v_isSharedCheck_2027_;
goto v_resetjp_2021_;
}
v_resetjp_2021_:
{
lean_object* v___x_2025_; 
if (v_isShared_2023_ == 0)
{
v___x_2025_ = v___x_2022_;
goto v_reusejp_2024_;
}
else
{
lean_object* v_reuseFailAlloc_2026_; 
v_reuseFailAlloc_2026_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2026_, 0, v_a_2020_);
v___x_2025_ = v_reuseFailAlloc_2026_;
goto v_reusejp_2024_;
}
v_reusejp_2024_:
{
return v___x_2025_;
}
}
}
v___jp_1937_:
{
if (lean_ptr_tag(v_majorTypeFn_1938_) == 4)
{
lean_object* v_us_1944_; lean_object* v_recursorName_1945_; lean_object* v_univLevelPos_1946_; uint8_t v_depElim_1947_; lean_object* v_paramsPos_1948_; lean_object* v___x_1949_; uint8_t v___x_1950_; lean_object* v___x_1951_; lean_object* v___x_1952_; 
v_us_1944_ = lean_ctor_get(v_majorTypeFn_1938_, 1);
lean_inc(v_us_1944_);
lean_dec_ref_known(v_majorTypeFn_1938_, 2);
v_recursorName_1945_ = lean_ctor_get(v_recursorInfo_1874_, 0);
lean_inc(v_recursorName_1945_);
v_univLevelPos_1946_ = lean_ctor_get(v_recursorInfo_1874_, 2);
lean_inc(v_univLevelPos_1946_);
v_depElim_1947_ = lean_ctor_get_uint8(v_recursorInfo_1874_, sizeof(void*)*8);
v_paramsPos_1948_ = lean_ctor_get(v_recursorInfo_1874_, 5);
lean_inc(v_paramsPos_1948_);
lean_dec_ref(v_recursorInfo_1874_);
v___x_1949_ = lean_array_mk(v_us_1944_);
v___x_1950_ = 0;
v___x_1951_ = ((lean_object*)(l_Lean_Meta_mkRecursorAppPrefix___closed__3));
lean_inc(v_tacticName_1872_);
lean_inc(v_mvarId_1871_);
lean_inc(v_a_1936_);
v___x_1952_ = l_List_foldlM___at___00Lean_Meta_mkRecursorAppPrefix_spec__0(v_a_1936_, v___x_1949_, v_mvarId_1871_, v_tacticName_1872_, v___x_1951_, v_univLevelPos_1946_, v___y_1940_, v___y_1941_, v___y_1942_, v___y_1943_);
lean_dec_ref(v___x_1949_);
if (lean_ptr_tag(v___x_1952_) == 0)
{
lean_object* v_a_1953_; lean_object* v_snd_1954_; uint8_t v___x_1955_; 
v_a_1953_ = lean_ctor_get(v___x_1952_, 0);
lean_inc(v_a_1953_);
lean_dec_ref_known(v___x_1952_, 1);
v_snd_1954_ = lean_ctor_get(v_a_1953_, 1);
v___x_1955_ = lean_unbox(v_snd_1954_);
if (v___x_1955_ == 0)
{
lean_object* v_fst_1956_; lean_object* v___x_1958_; uint8_t v_isShared_1959_; uint8_t v_isSharedCheck_1983_; 
v_fst_1956_ = lean_ctor_get(v_a_1953_, 0);
v_isSharedCheck_1983_ = !lean_is_exclusive(v_a_1953_);
if (v_isSharedCheck_1983_ == 0)
{
lean_object* v_unused_1984_; 
v_unused_1984_ = lean_ctor_get(v_a_1953_, 1);
lean_dec(v_unused_1984_);
v___x_1958_ = v_a_1953_;
v_isShared_1959_ = v_isSharedCheck_1983_;
goto v_resetjp_1957_;
}
else
{
lean_inc(v_fst_1956_);
lean_dec(v_a_1953_);
v___x_1958_ = lean_box(0);
v_isShared_1959_ = v_isSharedCheck_1983_;
goto v_resetjp_1957_;
}
v_resetjp_1957_:
{
uint8_t v___x_1960_; 
v___x_1960_ = l_Lean_Level_isZero(v_a_1936_);
lean_dec(v_a_1936_);
if (v___x_1960_ == 0)
{
lean_object* v___x_1961_; lean_object* v___x_1963_; 
lean_dec(v_fst_1956_);
lean_dec(v_paramsPos_1948_);
lean_dec_ref(v_majorTypeArgs_1939_);
lean_dec(v_a_1903_);
lean_dec_ref(v_major_1901_);
v___x_1961_ = ((lean_object*)(l_Lean_Meta_mkRecursorAppPrefix___closed__6));
if (v_isShared_1906_ == 0)
{
lean_ctor_set_tag(v___x_1905_, 1);
lean_ctor_set(v___x_1905_, 0, v_mvarId_1871_);
v___x_1963_ = v___x_1905_;
goto v_reusejp_1962_;
}
else
{
lean_object* v_reuseFailAlloc_1982_; 
v_reuseFailAlloc_1982_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1982_, 0, v_mvarId_1871_);
v___x_1963_ = v_reuseFailAlloc_1982_;
goto v_reusejp_1962_;
}
v_reusejp_1962_:
{
lean_object* v___x_1964_; lean_object* v___x_1965_; lean_object* v___x_1967_; 
v___x_1964_ = lean_obj_once(&l_Lean_Meta_mkRecursorAppPrefix___closed__8, &l_Lean_Meta_mkRecursorAppPrefix___closed__8_once, _init_l_Lean_Meta_mkRecursorAppPrefix___closed__8);
v___x_1965_ = l_Lean_MessageData_ofName(v_recursorName_1945_);
if (v_isShared_1959_ == 0)
{
lean_ctor_set_tag(v___x_1958_, 7);
lean_ctor_set(v___x_1958_, 1, v___x_1965_);
lean_ctor_set(v___x_1958_, 0, v___x_1964_);
v___x_1967_ = v___x_1958_;
goto v_reusejp_1966_;
}
else
{
lean_object* v_reuseFailAlloc_1981_; 
v_reuseFailAlloc_1981_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1981_, 0, v___x_1964_);
lean_ctor_set(v_reuseFailAlloc_1981_, 1, v___x_1965_);
v___x_1967_ = v_reuseFailAlloc_1981_;
goto v_reusejp_1966_;
}
v_reusejp_1966_:
{
lean_object* v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; lean_object* v_a_1973_; lean_object* v___x_1975_; uint8_t v_isShared_1976_; uint8_t v_isSharedCheck_1980_; 
v___x_1968_ = lean_obj_once(&l_Lean_Meta_mkRecursorAppPrefix___closed__10, &l_Lean_Meta_mkRecursorAppPrefix___closed__10_once, _init_l_Lean_Meta_mkRecursorAppPrefix___closed__10);
v___x_1969_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1969_, 0, v___x_1967_);
lean_ctor_set(v___x_1969_, 1, v___x_1968_);
v___x_1970_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1970_, 0, v___x_1969_);
v___x_1971_ = l_Lean_Meta_mkTacticExMsg(v_tacticName_1872_, v___x_1963_, v___x_1970_);
lean_dec_ref_known(v___x_1970_, 1);
v___x_1972_ = l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1___redArg(v___x_1961_, v___x_1971_, v___y_1940_, v___y_1941_, v___y_1942_, v___y_1943_);
v_a_1973_ = lean_ctor_get(v___x_1972_, 0);
v_isSharedCheck_1980_ = !lean_is_exclusive(v___x_1972_);
if (v_isSharedCheck_1980_ == 0)
{
v___x_1975_ = v___x_1972_;
v_isShared_1976_ = v_isSharedCheck_1980_;
goto v_resetjp_1974_;
}
else
{
lean_inc(v_a_1973_);
lean_dec(v___x_1972_);
v___x_1975_ = lean_box(0);
v_isShared_1976_ = v_isSharedCheck_1980_;
goto v_resetjp_1974_;
}
v_resetjp_1974_:
{
lean_object* v___x_1978_; 
if (v_isShared_1976_ == 0)
{
v___x_1978_ = v___x_1975_;
goto v_reusejp_1977_;
}
else
{
lean_object* v_reuseFailAlloc_1979_; 
v_reuseFailAlloc_1979_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1979_, 0, v_a_1973_);
v___x_1978_ = v_reuseFailAlloc_1979_;
goto v_reusejp_1977_;
}
v_reusejp_1977_:
{
return v___x_1978_;
}
}
}
}
}
else
{
lean_del_object(v___x_1958_);
lean_del_object(v___x_1905_);
lean_dec(v_tacticName_1872_);
v___y_1908_ = v_recursorName_1945_;
v___y_1909_ = v_majorTypeArgs_1939_;
v___y_1910_ = v_paramsPos_1948_;
v___y_1911_ = v_fst_1956_;
v___y_1912_ = v___x_1950_;
v___y_1913_ = v_depElim_1947_;
v___y_1914_ = v___y_1940_;
v___y_1915_ = v___y_1941_;
v___y_1916_ = v___y_1942_;
v___y_1917_ = v___y_1943_;
goto v___jp_1907_;
}
}
}
else
{
lean_object* v_fst_1985_; 
lean_dec(v_a_1936_);
lean_del_object(v___x_1905_);
lean_dec(v_tacticName_1872_);
v_fst_1985_ = lean_ctor_get(v_a_1953_, 0);
lean_inc(v_fst_1985_);
lean_dec(v_a_1953_);
v___y_1908_ = v_recursorName_1945_;
v___y_1909_ = v_majorTypeArgs_1939_;
v___y_1910_ = v_paramsPos_1948_;
v___y_1911_ = v_fst_1985_;
v___y_1912_ = v___x_1950_;
v___y_1913_ = v_depElim_1947_;
v___y_1914_ = v___y_1940_;
v___y_1915_ = v___y_1941_;
v___y_1916_ = v___y_1942_;
v___y_1917_ = v___y_1943_;
goto v___jp_1907_;
}
}
else
{
lean_object* v_a_1986_; lean_object* v___x_1988_; uint8_t v_isShared_1989_; uint8_t v_isSharedCheck_1993_; 
lean_dec(v_paramsPos_1948_);
lean_dec(v_recursorName_1945_);
lean_dec_ref(v_majorTypeArgs_1939_);
lean_dec(v_a_1936_);
lean_del_object(v___x_1905_);
lean_dec(v_a_1903_);
lean_dec_ref(v_major_1901_);
lean_dec(v_tacticName_1872_);
lean_dec(v_mvarId_1871_);
v_a_1986_ = lean_ctor_get(v___x_1952_, 0);
v_isSharedCheck_1993_ = !lean_is_exclusive(v___x_1952_);
if (v_isSharedCheck_1993_ == 0)
{
v___x_1988_ = v___x_1952_;
v_isShared_1989_ = v_isSharedCheck_1993_;
goto v_resetjp_1987_;
}
else
{
lean_inc(v_a_1986_);
lean_dec(v___x_1952_);
v___x_1988_ = lean_box(0);
v_isShared_1989_ = v_isSharedCheck_1993_;
goto v_resetjp_1987_;
}
v_resetjp_1987_:
{
lean_object* v___x_1991_; 
if (v_isShared_1989_ == 0)
{
v___x_1991_ = v___x_1988_;
goto v_reusejp_1990_;
}
else
{
lean_object* v_reuseFailAlloc_1992_; 
v_reuseFailAlloc_1992_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1992_, 0, v_a_1986_);
v___x_1991_ = v_reuseFailAlloc_1992_;
goto v_reusejp_1990_;
}
v_reusejp_1990_:
{
return v___x_1991_;
}
}
}
}
else
{
lean_object* v___x_1995_; 
lean_dec_ref(v_majorTypeArgs_1939_);
lean_dec_ref(v_majorTypeFn_1938_);
lean_dec(v_a_1936_);
lean_dec(v_a_1903_);
lean_dec_ref(v_major_1901_);
lean_dec_ref(v_recursorInfo_1874_);
if (v_isShared_1906_ == 0)
{
lean_ctor_set_tag(v___x_1905_, 1);
lean_ctor_set(v___x_1905_, 0, v_mvarId_1871_);
v___x_1995_ = v___x_1905_;
goto v_reusejp_1994_;
}
else
{
lean_object* v_reuseFailAlloc_1998_; 
v_reuseFailAlloc_1998_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1998_, 0, v_mvarId_1871_);
v___x_1995_ = v_reuseFailAlloc_1998_;
goto v_reusejp_1994_;
}
v_reusejp_1994_:
{
lean_object* v___x_1996_; lean_object* v___x_1997_; 
v___x_1996_ = lean_obj_once(&l_Lean_Meta_mkRecursorAppPrefix___closed__14, &l_Lean_Meta_mkRecursorAppPrefix___closed__14_once, _init_l_Lean_Meta_mkRecursorAppPrefix___closed__14);
v___x_1997_ = l_Lean_Meta_throwTacticEx___redArg(v_tacticName_1872_, v___x_1995_, v___x_1996_, v___y_1940_, v___y_1941_, v___y_1942_, v___y_1943_);
return v___x_1997_;
}
}
}
}
else
{
lean_object* v_a_2028_; lean_object* v___x_2030_; uint8_t v_isShared_2031_; uint8_t v_isSharedCheck_2035_; 
lean_del_object(v___x_1905_);
lean_dec(v_a_1903_);
lean_dec_ref(v_major_1901_);
lean_dec_ref(v_recursorInfo_1874_);
lean_dec(v_majorFVarId_1873_);
lean_dec(v_tacticName_1872_);
lean_dec(v_mvarId_1871_);
v_a_2028_ = lean_ctor_get(v___x_1935_, 0);
v_isSharedCheck_2035_ = !lean_is_exclusive(v___x_1935_);
if (v_isSharedCheck_2035_ == 0)
{
v___x_2030_ = v___x_1935_;
v_isShared_2031_ = v_isSharedCheck_2035_;
goto v_resetjp_2029_;
}
else
{
lean_inc(v_a_2028_);
lean_dec(v___x_1935_);
v___x_2030_ = lean_box(0);
v_isShared_2031_ = v_isSharedCheck_2035_;
goto v_resetjp_2029_;
}
v_resetjp_2029_:
{
lean_object* v___x_2033_; 
if (v_isShared_2031_ == 0)
{
v___x_2033_ = v___x_2030_;
goto v_reusejp_2032_;
}
else
{
lean_object* v_reuseFailAlloc_2034_; 
v_reuseFailAlloc_2034_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2034_, 0, v_a_2028_);
v___x_2033_ = v_reuseFailAlloc_2034_;
goto v_reusejp_2032_;
}
v_reusejp_2032_:
{
return v___x_2033_;
}
}
}
}
else
{
lean_object* v_a_2036_; lean_object* v___x_2038_; uint8_t v_isShared_2039_; uint8_t v_isSharedCheck_2043_; 
lean_del_object(v___x_1905_);
lean_dec(v_a_1903_);
lean_dec_ref(v_major_1901_);
lean_dec_ref(v_recursorInfo_1874_);
lean_dec(v_majorFVarId_1873_);
lean_dec(v_tacticName_1872_);
lean_dec(v_mvarId_1871_);
v_a_2036_ = lean_ctor_get(v___x_1933_, 0);
v_isSharedCheck_2043_ = !lean_is_exclusive(v___x_1933_);
if (v_isSharedCheck_2043_ == 0)
{
v___x_2038_ = v___x_1933_;
v_isShared_2039_ = v_isSharedCheck_2043_;
goto v_resetjp_2037_;
}
else
{
lean_inc(v_a_2036_);
lean_dec(v___x_1933_);
v___x_2038_ = lean_box(0);
v_isShared_2039_ = v_isSharedCheck_2043_;
goto v_resetjp_2037_;
}
v_resetjp_2037_:
{
lean_object* v___x_2041_; 
if (v_isShared_2039_ == 0)
{
v___x_2041_ = v___x_2038_;
goto v_reusejp_2040_;
}
else
{
lean_object* v_reuseFailAlloc_2042_; 
v_reuseFailAlloc_2042_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2042_, 0, v_a_2036_);
v___x_2041_ = v_reuseFailAlloc_2042_;
goto v_reusejp_2040_;
}
v_reusejp_2040_:
{
return v___x_2041_;
}
}
}
v___jp_1907_:
{
lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; 
v___x_1918_ = lean_array_to_list(v___y_1911_);
v___x_1919_ = l_Lean_mkConst(v___y_1908_, v___x_1918_);
v___x_1920_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams(v_mvarId_1871_, v___y_1909_, v___y_1910_, v___x_1919_, v___y_1914_, v___y_1915_, v___y_1916_, v___y_1917_);
lean_dec_ref(v___y_1909_);
if (lean_ptr_tag(v___x_1920_) == 0)
{
if (v___y_1913_ == 0)
{
lean_object* v_a_1921_; 
lean_dec_ref(v_major_1901_);
v_a_1921_ = lean_ctor_get(v___x_1920_, 0);
lean_inc(v_a_1921_);
lean_dec_ref_known(v___x_1920_, 1);
v___y_1882_ = v_a_1921_;
v___y_1883_ = v___y_1912_;
v_motive_1884_ = v_a_1903_;
v___y_1885_ = v___y_1914_;
v___y_1886_ = v___y_1915_;
v___y_1887_ = v___y_1916_;
v___y_1888_ = v___y_1917_;
goto v___jp_1881_;
}
else
{
lean_object* v_a_1922_; lean_object* v___x_1923_; 
v_a_1922_ = lean_ctor_get(v___x_1920_, 0);
lean_inc(v_a_1922_);
lean_dec_ref_known(v___x_1920_, 1);
lean_inc_ref(v_major_1901_);
v___x_1923_ = lean_infer_type(v_major_1901_, v___y_1914_, v___y_1915_, v___y_1916_, v___y_1917_);
if (lean_ptr_tag(v___x_1923_) == 0)
{
lean_object* v_a_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; 
v_a_1924_ = lean_ctor_get(v___x_1923_, 0);
lean_inc(v_a_1924_);
lean_dec_ref_known(v___x_1923_, 1);
v___x_1925_ = lean_unsigned_to_nat(1u);
v___x_1926_ = lean_mk_empty_array_with_capacity(v___x_1925_);
v___x_1927_ = lean_array_push(v___x_1926_, v_major_1901_);
v___x_1928_ = l_Lean_Expr_abstractM(v_a_1903_, v___x_1927_, v___y_1914_, v___y_1915_, v___y_1916_, v___y_1917_);
lean_dec_ref(v___x_1927_);
if (lean_ptr_tag(v___x_1928_) == 0)
{
lean_object* v_a_1929_; lean_object* v___x_1930_; uint8_t v___x_1931_; lean_object* v___x_1932_; 
v_a_1929_ = lean_ctor_get(v___x_1928_, 0);
lean_inc(v_a_1929_);
lean_dec_ref_known(v___x_1928_, 1);
v___x_1930_ = ((lean_object*)(l_Lean_Meta_mkRecursorAppPrefix___closed__1));
v___x_1931_ = 0;
v___x_1932_ = l_Lean_mkLambda(v___x_1930_, v___x_1931_, v_a_1924_, v_a_1929_);
v___y_1882_ = v_a_1922_;
v___y_1883_ = v___y_1912_;
v_motive_1884_ = v___x_1932_;
v___y_1885_ = v___y_1914_;
v___y_1886_ = v___y_1915_;
v___y_1887_ = v___y_1916_;
v___y_1888_ = v___y_1917_;
goto v___jp_1881_;
}
else
{
lean_dec(v_a_1924_);
lean_dec(v_a_1922_);
return v___x_1928_;
}
}
else
{
lean_dec(v_a_1922_);
lean_dec(v_a_1903_);
lean_dec_ref(v_major_1901_);
return v___x_1923_;
}
}
}
else
{
lean_dec(v_a_1903_);
lean_dec_ref(v_major_1901_);
return v___x_1920_;
}
}
}
}
else
{
lean_dec_ref(v_major_1901_);
lean_dec_ref(v_recursorInfo_1874_);
lean_dec(v_majorFVarId_1873_);
lean_dec(v_tacticName_1872_);
lean_dec(v_mvarId_1871_);
return v___x_1902_;
}
v___jp_1881_:
{
uint8_t v___x_1889_; uint8_t v___x_1890_; lean_object* v___x_1891_; 
v___x_1889_ = 1;
v___x_1890_ = 1;
v___x_1891_ = l_Lean_Meta_mkLambdaFVars(v_indices_1875_, v_motive_1884_, v___y_1883_, v___x_1889_, v___y_1883_, v___x_1889_, v___x_1890_, v___y_1885_, v___y_1886_, v___y_1887_, v___y_1888_);
if (lean_ptr_tag(v___x_1891_) == 0)
{
lean_object* v_a_1892_; lean_object* v___x_1894_; uint8_t v_isShared_1895_; uint8_t v_isSharedCheck_1900_; 
v_a_1892_ = lean_ctor_get(v___x_1891_, 0);
v_isSharedCheck_1900_ = !lean_is_exclusive(v___x_1891_);
if (v_isSharedCheck_1900_ == 0)
{
v___x_1894_ = v___x_1891_;
v_isShared_1895_ = v_isSharedCheck_1900_;
goto v_resetjp_1893_;
}
else
{
lean_inc(v_a_1892_);
lean_dec(v___x_1891_);
v___x_1894_ = lean_box(0);
v_isShared_1895_ = v_isSharedCheck_1900_;
goto v_resetjp_1893_;
}
v_resetjp_1893_:
{
lean_object* v___x_1896_; lean_object* v___x_1898_; 
v___x_1896_ = l_Lean_Expr_app___override(v___y_1882_, v_a_1892_);
if (v_isShared_1895_ == 0)
{
lean_ctor_set(v___x_1894_, 0, v___x_1896_);
v___x_1898_ = v___x_1894_;
goto v_reusejp_1897_;
}
else
{
lean_object* v_reuseFailAlloc_1899_; 
v_reuseFailAlloc_1899_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1899_, 0, v___x_1896_);
v___x_1898_ = v_reuseFailAlloc_1899_;
goto v_reusejp_1897_;
}
v_reusejp_1897_:
{
return v___x_1898_;
}
}
}
else
{
lean_dec_ref(v___y_1882_);
return v___x_1891_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkRecursorAppPrefix___boxed(lean_object* v_mvarId_2045_, lean_object* v_tacticName_2046_, lean_object* v_majorFVarId_2047_, lean_object* v_recursorInfo_2048_, lean_object* v_indices_2049_, lean_object* v_a_2050_, lean_object* v_a_2051_, lean_object* v_a_2052_, lean_object* v_a_2053_, lean_object* v_a_2054_){
_start:
{
lean_object* v_res_2055_; 
v_res_2055_ = l_Lean_Meta_mkRecursorAppPrefix(v_mvarId_2045_, v_tacticName_2046_, v_majorFVarId_2047_, v_recursorInfo_2048_, v_indices_2049_, v_a_2050_, v_a_2051_, v_a_2052_, v_a_2053_);
lean_dec(v_a_2053_);
lean_dec_ref(v_a_2052_);
lean_dec(v_a_2051_);
lean_dec_ref(v_a_2050_);
lean_dec_ref(v_indices_2049_);
return v_res_2055_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1(lean_object* v_00_u03b1_2056_, lean_object* v_name_2057_, lean_object* v_msg_2058_, lean_object* v___y_2059_, lean_object* v___y_2060_, lean_object* v___y_2061_, lean_object* v___y_2062_){
_start:
{
lean_object* v___x_2064_; 
v___x_2064_ = l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1___redArg(v_name_2057_, v_msg_2058_, v___y_2059_, v___y_2060_, v___y_2061_, v___y_2062_);
return v___x_2064_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1___boxed(lean_object* v_00_u03b1_2065_, lean_object* v_name_2066_, lean_object* v_msg_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_){
_start:
{
lean_object* v_res_2073_; 
v_res_2073_ = l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1(v_00_u03b1_2065_, v_name_2066_, v_msg_2067_, v___y_2068_, v___y_2069_, v___y_2070_, v___y_2071_);
lean_dec(v___y_2071_);
lean_dec_ref(v___y_2070_);
lean_dec(v___y_2069_);
lean_dec_ref(v___y_2068_);
return v_res_2073_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___redArg(lean_object* v_mvarId_2074_, lean_object* v_x_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_, lean_object* v___y_2078_, lean_object* v___y_2079_){
_start:
{
lean_object* v___x_2081_; 
v___x_2081_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_2074_, v_x_2075_, v___y_2076_, v___y_2077_, v___y_2078_, v___y_2079_);
if (lean_ptr_tag(v___x_2081_) == 0)
{
lean_object* v_a_2082_; lean_object* v___x_2084_; uint8_t v_isShared_2085_; uint8_t v_isSharedCheck_2089_; 
v_a_2082_ = lean_ctor_get(v___x_2081_, 0);
v_isSharedCheck_2089_ = !lean_is_exclusive(v___x_2081_);
if (v_isSharedCheck_2089_ == 0)
{
v___x_2084_ = v___x_2081_;
v_isShared_2085_ = v_isSharedCheck_2089_;
goto v_resetjp_2083_;
}
else
{
lean_inc(v_a_2082_);
lean_dec(v___x_2081_);
v___x_2084_ = lean_box(0);
v_isShared_2085_ = v_isSharedCheck_2089_;
goto v_resetjp_2083_;
}
v_resetjp_2083_:
{
lean_object* v___x_2087_; 
if (v_isShared_2085_ == 0)
{
v___x_2087_ = v___x_2084_;
goto v_reusejp_2086_;
}
else
{
lean_object* v_reuseFailAlloc_2088_; 
v_reuseFailAlloc_2088_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2088_, 0, v_a_2082_);
v___x_2087_ = v_reuseFailAlloc_2088_;
goto v_reusejp_2086_;
}
v_reusejp_2086_:
{
return v___x_2087_;
}
}
}
else
{
lean_object* v_a_2090_; lean_object* v___x_2092_; uint8_t v_isShared_2093_; uint8_t v_isSharedCheck_2097_; 
v_a_2090_ = lean_ctor_get(v___x_2081_, 0);
v_isSharedCheck_2097_ = !lean_is_exclusive(v___x_2081_);
if (v_isSharedCheck_2097_ == 0)
{
v___x_2092_ = v___x_2081_;
v_isShared_2093_ = v_isSharedCheck_2097_;
goto v_resetjp_2091_;
}
else
{
lean_inc(v_a_2090_);
lean_dec(v___x_2081_);
v___x_2092_ = lean_box(0);
v_isShared_2093_ = v_isSharedCheck_2097_;
goto v_resetjp_2091_;
}
v_resetjp_2091_:
{
lean_object* v___x_2095_; 
if (v_isShared_2093_ == 0)
{
v___x_2095_ = v___x_2092_;
goto v_reusejp_2094_;
}
else
{
lean_object* v_reuseFailAlloc_2096_; 
v_reuseFailAlloc_2096_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2096_, 0, v_a_2090_);
v___x_2095_ = v_reuseFailAlloc_2096_;
goto v_reusejp_2094_;
}
v_reusejp_2094_:
{
return v___x_2095_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___redArg___boxed(lean_object* v_mvarId_2098_, lean_object* v_x_2099_, lean_object* v___y_2100_, lean_object* v___y_2101_, lean_object* v___y_2102_, lean_object* v___y_2103_, lean_object* v___y_2104_){
_start:
{
lean_object* v_res_2105_; 
v_res_2105_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___redArg(v_mvarId_2098_, v_x_2099_, v___y_2100_, v___y_2101_, v___y_2102_, v___y_2103_);
lean_dec(v___y_2103_);
lean_dec_ref(v___y_2102_);
lean_dec(v___y_2101_);
lean_dec_ref(v___y_2100_);
return v_res_2105_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3(lean_object* v_00_u03b1_2106_, lean_object* v_mvarId_2107_, lean_object* v_x_2108_, lean_object* v___y_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_){
_start:
{
lean_object* v___x_2114_; 
v___x_2114_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___redArg(v_mvarId_2107_, v_x_2108_, v___y_2109_, v___y_2110_, v___y_2111_, v___y_2112_);
return v___x_2114_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___boxed(lean_object* v_00_u03b1_2115_, lean_object* v_mvarId_2116_, lean_object* v_x_2117_, lean_object* v___y_2118_, lean_object* v___y_2119_, lean_object* v___y_2120_, lean_object* v___y_2121_, lean_object* v___y_2122_){
_start:
{
lean_object* v_res_2123_; 
v_res_2123_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3(v_00_u03b1_2115_, v_mvarId_2116_, v_x_2117_, v___y_2118_, v___y_2119_, v___y_2120_, v___y_2121_);
lean_dec(v___y_2121_);
lean_dec_ref(v___y_2120_);
lean_dec(v___y_2119_);
lean_dec_ref(v___y_2118_);
return v_res_2123_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_induction___lam__0(lean_object* v_snd_2124_, lean_object* v___x_2125_, lean_object* v_fst_2126_, lean_object* v_a_2127_, lean_object* v___x_2128_, lean_object* v_givenNames_2129_, lean_object* v_fst_2130_, lean_object* v___x_2131_, lean_object* v_fst_2132_, lean_object* v___y_2133_, lean_object* v___y_2134_, lean_object* v___y_2135_, lean_object* v___y_2136_){
_start:
{
lean_object* v___x_2138_; 
lean_inc_ref(v_a_2127_);
lean_inc(v_snd_2124_);
v___x_2138_ = l_Lean_Meta_mkRecursorAppPrefix(v_snd_2124_, v___x_2125_, v_fst_2126_, v_a_2127_, v___x_2128_, v___y_2133_, v___y_2134_, v___y_2135_, v___y_2136_);
if (lean_ptr_tag(v___x_2138_) == 0)
{
lean_object* v_a_2139_; lean_object* v___x_2140_; 
v_a_2139_ = lean_ctor_get(v___x_2138_, 0);
lean_inc(v_a_2139_);
lean_dec_ref_known(v___x_2138_, 1);
v___x_2140_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize(v_snd_2124_, v_givenNames_2129_, v_a_2127_, v_fst_2130_, v___x_2131_, v___x_2128_, v_fst_2132_, v_a_2139_, v___y_2133_, v___y_2134_, v___y_2135_, v___y_2136_);
lean_dec_ref(v_a_2127_);
return v___x_2140_;
}
else
{
lean_object* v_a_2141_; lean_object* v___x_2143_; uint8_t v_isShared_2144_; uint8_t v_isSharedCheck_2148_; 
lean_dec(v_fst_2132_);
lean_dec_ref(v___x_2131_);
lean_dec_ref(v_a_2127_);
lean_dec(v_snd_2124_);
v_a_2141_ = lean_ctor_get(v___x_2138_, 0);
v_isSharedCheck_2148_ = !lean_is_exclusive(v___x_2138_);
if (v_isSharedCheck_2148_ == 0)
{
v___x_2143_ = v___x_2138_;
v_isShared_2144_ = v_isSharedCheck_2148_;
goto v_resetjp_2142_;
}
else
{
lean_inc(v_a_2141_);
lean_dec(v___x_2138_);
v___x_2143_ = lean_box(0);
v_isShared_2144_ = v_isSharedCheck_2148_;
goto v_resetjp_2142_;
}
v_resetjp_2142_:
{
lean_object* v___x_2146_; 
if (v_isShared_2144_ == 0)
{
v___x_2146_ = v___x_2143_;
goto v_reusejp_2145_;
}
else
{
lean_object* v_reuseFailAlloc_2147_; 
v_reuseFailAlloc_2147_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2147_, 0, v_a_2141_);
v___x_2146_ = v_reuseFailAlloc_2147_;
goto v_reusejp_2145_;
}
v_reusejp_2145_:
{
return v___x_2146_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_induction___lam__0___boxed(lean_object* v_snd_2149_, lean_object* v___x_2150_, lean_object* v_fst_2151_, lean_object* v_a_2152_, lean_object* v___x_2153_, lean_object* v_givenNames_2154_, lean_object* v_fst_2155_, lean_object* v___x_2156_, lean_object* v_fst_2157_, lean_object* v___y_2158_, lean_object* v___y_2159_, lean_object* v___y_2160_, lean_object* v___y_2161_, lean_object* v___y_2162_){
_start:
{
lean_object* v_res_2163_; 
v_res_2163_ = l_Lean_MVarId_induction___lam__0(v_snd_2149_, v___x_2150_, v_fst_2151_, v_a_2152_, v___x_2153_, v_givenNames_2154_, v_fst_2155_, v___x_2156_, v_fst_2157_, v___y_2158_, v___y_2159_, v___y_2160_, v___y_2161_);
lean_dec(v___y_2161_);
lean_dec_ref(v___y_2160_);
lean_dec(v___y_2159_);
lean_dec_ref(v___y_2158_);
lean_dec_ref(v_fst_2155_);
lean_dec_ref(v_givenNames_2154_);
lean_dec_ref(v___x_2153_);
return v_res_2163_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_induction_spec__2(lean_object* v_fst_2164_, lean_object* v_as_2165_, size_t v_sz_2166_, size_t v_i_2167_, lean_object* v_b_2168_){
_start:
{
uint8_t v___x_2169_; 
v___x_2169_ = lean_usize_dec_lt(v_i_2167_, v_sz_2166_);
if (v___x_2169_ == 0)
{
return v_b_2168_;
}
else
{
lean_object* v_fst_2170_; lean_object* v_snd_2171_; lean_object* v___x_2173_; uint8_t v_isShared_2174_; uint8_t v_isSharedCheck_2189_; 
v_fst_2170_ = lean_ctor_get(v_b_2168_, 0);
v_snd_2171_ = lean_ctor_get(v_b_2168_, 1);
v_isSharedCheck_2189_ = !lean_is_exclusive(v_b_2168_);
if (v_isSharedCheck_2189_ == 0)
{
v___x_2173_ = v_b_2168_;
v_isShared_2174_ = v_isSharedCheck_2189_;
goto v_resetjp_2172_;
}
else
{
lean_inc(v_snd_2171_);
lean_inc(v_fst_2170_);
lean_dec(v_b_2168_);
v___x_2173_ = lean_box(0);
v_isShared_2174_ = v_isSharedCheck_2189_;
goto v_resetjp_2172_;
}
v_resetjp_2172_:
{
lean_object* v___x_2175_; lean_object* v_a_2176_; lean_object* v___x_2177_; lean_object* v___x_2178_; lean_object* v___x_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; lean_object* v___x_2182_; lean_object* v___x_2184_; 
v___x_2175_ = lean_box(0);
v_a_2176_ = lean_array_uget_borrowed(v_as_2165_, v_i_2167_);
v___x_2177_ = l_Lean_Expr_fvarId_x21(v_a_2176_);
v___x_2178_ = lean_array_get_borrowed(v___x_2175_, v_fst_2164_, v_snd_2171_);
lean_inc(v___x_2178_);
v___x_2179_ = l_Lean_mkFVar(v___x_2178_);
v___x_2180_ = l_Lean_Meta_FVarSubst_insert(v_fst_2170_, v___x_2177_, v___x_2179_);
v___x_2181_ = lean_unsigned_to_nat(1u);
v___x_2182_ = lean_nat_add(v_snd_2171_, v___x_2181_);
lean_dec(v_snd_2171_);
if (v_isShared_2174_ == 0)
{
lean_ctor_set(v___x_2173_, 1, v___x_2182_);
lean_ctor_set(v___x_2173_, 0, v___x_2180_);
v___x_2184_ = v___x_2173_;
goto v_reusejp_2183_;
}
else
{
lean_object* v_reuseFailAlloc_2188_; 
v_reuseFailAlloc_2188_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2188_, 0, v___x_2180_);
lean_ctor_set(v_reuseFailAlloc_2188_, 1, v___x_2182_);
v___x_2184_ = v_reuseFailAlloc_2188_;
goto v_reusejp_2183_;
}
v_reusejp_2183_:
{
size_t v___x_2185_; size_t v___x_2186_; 
v___x_2185_ = ((size_t)1ULL);
v___x_2186_ = lean_usize_add(v_i_2167_, v___x_2185_);
v_i_2167_ = v___x_2186_;
v_b_2168_ = v___x_2184_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_induction_spec__2___boxed(lean_object* v_fst_2190_, lean_object* v_as_2191_, lean_object* v_sz_2192_, lean_object* v_i_2193_, lean_object* v_b_2194_){
_start:
{
size_t v_sz_boxed_2195_; size_t v_i_boxed_2196_; lean_object* v_res_2197_; 
v_sz_boxed_2195_ = lean_unbox_usize(v_sz_2192_);
lean_dec(v_sz_2192_);
v_i_boxed_2196_ = lean_unbox_usize(v_i_2193_);
lean_dec(v_i_2193_);
v_res_2197_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_induction_spec__2(v_fst_2190_, v_as_2191_, v_sz_boxed_2195_, v_i_boxed_2196_, v_b_2194_);
lean_dec_ref(v_as_2191_);
lean_dec_ref(v_fst_2190_);
return v_res_2197_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_induction_spec__1(size_t v_sz_2198_, size_t v_i_2199_, lean_object* v_bs_2200_){
_start:
{
uint8_t v___x_2201_; 
v___x_2201_ = lean_usize_dec_lt(v_i_2199_, v_sz_2198_);
if (v___x_2201_ == 0)
{
return v_bs_2200_;
}
else
{
lean_object* v_v_2202_; lean_object* v___x_2203_; lean_object* v_bs_x27_2204_; lean_object* v___x_2205_; size_t v___x_2206_; size_t v___x_2207_; lean_object* v___x_2208_; 
v_v_2202_ = lean_array_uget(v_bs_2200_, v_i_2199_);
v___x_2203_ = lean_unsigned_to_nat(0u);
v_bs_x27_2204_ = lean_array_uset(v_bs_2200_, v_i_2199_, v___x_2203_);
v___x_2205_ = l_Lean_Expr_fvarId_x21(v_v_2202_);
lean_dec(v_v_2202_);
v___x_2206_ = ((size_t)1ULL);
v___x_2207_ = lean_usize_add(v_i_2199_, v___x_2206_);
v___x_2208_ = lean_array_uset(v_bs_x27_2204_, v_i_2199_, v___x_2205_);
v_i_2199_ = v___x_2207_;
v_bs_2200_ = v___x_2208_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_induction_spec__1___boxed(lean_object* v_sz_2210_, lean_object* v_i_2211_, lean_object* v_bs_2212_){
_start:
{
size_t v_sz_boxed_2213_; size_t v_i_boxed_2214_; lean_object* v_res_2215_; 
v_sz_boxed_2213_ = lean_unbox_usize(v_sz_2210_);
lean_dec(v_sz_2210_);
v_i_boxed_2214_ = lean_unbox_usize(v_i_2211_);
lean_dec(v_i_2211_);
v_res_2215_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_induction_spec__1(v_sz_boxed_2213_, v_i_boxed_2214_, v_bs_2212_);
return v_res_2215_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_MVarId_induction_spec__0(lean_object* v_majorTypeArgs_2216_, lean_object* v_mvarId_2217_, lean_object* v_val_2218_, lean_object* v_as_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_, lean_object* v___y_2222_, lean_object* v___y_2223_){
_start:
{
if (!lean_is_scalar(v_as_2219_))
{
lean_object* v_head_2227_; 
v_head_2227_ = lean_ctor_get(v_as_2219_, 0);
lean_inc(v_head_2227_);
if (!lean_is_scalar(v_head_2227_))
{
lean_object* v_tail_2230_; lean_object* v___x_2232_; uint8_t v_isShared_2233_; uint8_t v_isSharedCheck_2254_; 
v_tail_2230_ = lean_ctor_get(v_as_2219_, 1);
v_isSharedCheck_2254_ = !lean_is_exclusive(v_as_2219_);
if (v_isSharedCheck_2254_ == 0)
{
lean_object* v_unused_2255_; 
v_unused_2255_ = lean_ctor_get(v_as_2219_, 0);
lean_dec(v_unused_2255_);
v___x_2232_ = v_as_2219_;
v_isShared_2233_ = v_isSharedCheck_2254_;
goto v_resetjp_2231_;
}
else
{
lean_inc(v_tail_2230_);
lean_dec(v_as_2219_);
v___x_2232_ = lean_box(0);
v_isShared_2233_ = v_isSharedCheck_2254_;
goto v_resetjp_2231_;
}
v_resetjp_2231_:
{
lean_object* v_val_2234_; lean_object* v___x_2236_; uint8_t v_isShared_2237_; uint8_t v_isSharedCheck_2253_; 
v_val_2234_ = lean_ctor_get(v_head_2227_, 0);
v_isSharedCheck_2253_ = !lean_is_exclusive(v_head_2227_);
if (v_isSharedCheck_2253_ == 0)
{
v___x_2236_ = v_head_2227_;
v_isShared_2237_ = v_isSharedCheck_2253_;
goto v_resetjp_2235_;
}
else
{
lean_inc(v_val_2234_);
lean_dec(v_head_2227_);
v___x_2236_ = lean_box(0);
v_isShared_2237_ = v_isSharedCheck_2253_;
goto v_resetjp_2235_;
}
v_resetjp_2235_:
{
lean_object* v___x_2238_; uint8_t v___x_2239_; 
v___x_2238_ = lean_array_get_size(v_majorTypeArgs_2216_);
v___x_2239_ = lean_nat_dec_le(v___x_2238_, v_val_2234_);
lean_dec(v_val_2234_);
if (v___x_2239_ == 0)
{
lean_del_object(v___x_2236_);
lean_del_object(v___x_2232_);
v_as_2219_ = v_tail_2230_;
goto _start;
}
else
{
lean_object* v___x_2241_; lean_object* v___x_2243_; 
v___x_2241_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__1));
lean_inc(v_mvarId_2217_);
if (v_isShared_2237_ == 0)
{
lean_ctor_set(v___x_2236_, 0, v_mvarId_2217_);
v___x_2243_ = v___x_2236_;
goto v_reusejp_2242_;
}
else
{
lean_object* v_reuseFailAlloc_2252_; 
v_reuseFailAlloc_2252_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2252_, 0, v_mvarId_2217_);
v___x_2243_ = v_reuseFailAlloc_2252_;
goto v_reusejp_2242_;
}
v_reusejp_2242_:
{
lean_object* v___x_2244_; lean_object* v___x_2245_; lean_object* v___x_2247_; 
v___x_2244_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__5, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__5);
lean_inc_ref(v_val_2218_);
v___x_2245_ = l_Lean_indentExpr(v_val_2218_);
if (v_isShared_2233_ == 0)
{
lean_ctor_set_tag(v___x_2232_, 7);
lean_ctor_set(v___x_2232_, 1, v___x_2245_);
lean_ctor_set(v___x_2232_, 0, v___x_2244_);
v___x_2247_ = v___x_2232_;
goto v_reusejp_2246_;
}
else
{
lean_object* v_reuseFailAlloc_2251_; 
v_reuseFailAlloc_2251_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2251_, 0, v___x_2244_);
lean_ctor_set(v_reuseFailAlloc_2251_, 1, v___x_2245_);
v___x_2247_ = v_reuseFailAlloc_2251_;
goto v_reusejp_2246_;
}
v_reusejp_2246_:
{
lean_object* v___x_2248_; lean_object* v___x_2249_; 
v___x_2248_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2248_, 0, v___x_2247_);
v___x_2249_ = l_Lean_Meta_throwTacticEx___redArg(v___x_2241_, v___x_2243_, v___x_2248_, v___y_2220_, v___y_2221_, v___y_2222_, v___y_2223_);
lean_dec_ref_known(v___x_2248_, 1);
if (lean_ptr_tag(v___x_2249_) == 0)
{
lean_dec_ref_known(v___x_2249_, 1);
v_as_2219_ = v_tail_2230_;
goto _start;
}
else
{
lean_dec(v_tail_2230_);
lean_dec_ref(v_val_2218_);
lean_dec(v_mvarId_2217_);
return v___x_2249_;
}
}
}
}
}
}
}
else
{
lean_object* v_tail_2228_; 
v_tail_2228_ = lean_ctor_get(v_as_2219_, 1);
lean_inc(v_tail_2228_);
lean_dec_ref_known(v_as_2219_, 2);
v_as_2219_ = v_tail_2228_;
goto _start;
}
}
else
{
lean_object* v___x_2225_; lean_object* v___x_2226_; 
lean_dec_ref(v_val_2218_);
lean_dec(v_mvarId_2217_);
v___x_2225_ = lean_box(0);
v___x_2226_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2226_, 0, v___x_2225_);
return v___x_2226_;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_MVarId_induction_spec__0___boxed(lean_object* v_majorTypeArgs_2256_, lean_object* v_mvarId_2257_, lean_object* v_val_2258_, lean_object* v_as_2259_, lean_object* v___y_2260_, lean_object* v___y_2261_, lean_object* v___y_2262_, lean_object* v___y_2263_, lean_object* v___y_2264_){
_start:
{
lean_object* v_res_2265_; 
v_res_2265_ = l_List_forM___at___00Lean_MVarId_induction_spec__0(v_majorTypeArgs_2256_, v_mvarId_2257_, v_val_2258_, v_as_2259_, v___y_2260_, v___y_2261_, v___y_2262_, v___y_2263_);
lean_dec(v___y_2263_);
lean_dec_ref(v___y_2262_);
lean_dec(v___y_2261_);
lean_dec_ref(v___y_2260_);
lean_dec_ref(v_majorTypeArgs_2256_);
return v_res_2265_;
}
}
static lean_object* _init_l_Lean_MVarId_induction___lam__1___closed__1(void){
_start:
{
lean_object* v___x_2267_; lean_object* v___x_2268_; 
v___x_2267_ = ((lean_object*)(l_Lean_MVarId_induction___lam__1___closed__0));
v___x_2268_ = l_Lean_stringToMessageData(v___x_2267_);
return v___x_2268_;
}
}
static lean_object* _init_l_Lean_MVarId_induction___lam__1___closed__3(void){
_start:
{
lean_object* v___x_2270_; lean_object* v___x_2271_; 
v___x_2270_ = ((lean_object*)(l_Lean_MVarId_induction___lam__1___closed__2));
v___x_2271_ = l_Lean_stringToMessageData(v___x_2270_);
return v___x_2271_;
}
}
static lean_object* _init_l_Lean_MVarId_induction___lam__1___closed__5(void){
_start:
{
lean_object* v___x_2273_; lean_object* v___x_2274_; 
v___x_2273_ = ((lean_object*)(l_Lean_MVarId_induction___lam__1___closed__4));
v___x_2274_ = l_Lean_stringToMessageData(v___x_2273_);
return v___x_2274_;
}
}
static lean_object* _init_l_Lean_MVarId_induction___lam__1___closed__7(void){
_start:
{
lean_object* v___x_2276_; lean_object* v___x_2277_; 
v___x_2276_ = ((lean_object*)(l_Lean_MVarId_induction___lam__1___closed__6));
v___x_2277_ = l_Lean_stringToMessageData(v___x_2276_);
return v___x_2277_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_induction___lam__1(lean_object* v___x_2278_, lean_object* v_mvarId_2279_, lean_object* v_majorFVarId_2280_, lean_object* v_recursorName_2281_, lean_object* v_givenNames_2282_, lean_object* v_cls_2283_, lean_object* v___y_2284_, lean_object* v___y_2285_, lean_object* v___y_2286_, lean_object* v___y_2287_){
_start:
{
lean_object* v___y_2290_; lean_object* v___y_2291_; lean_object* v___y_2292_; lean_object* v___y_2293_; lean_object* v___y_2294_; lean_object* v___y_2295_; lean_object* v___y_2296_; size_t v___y_2297_; lean_object* v___y_2298_; lean_object* v___y_2299_; lean_object* v___y_2300_; lean_object* v___y_2301_; lean_object* v___y_2302_; lean_object* v___y_2303_; lean_object* v___y_2309_; lean_object* v___y_2310_; lean_object* v___y_2311_; lean_object* v___y_2312_; lean_object* v___y_2313_; lean_object* v___y_2314_; lean_object* v___y_2315_; lean_object* v___y_2401_; uint8_t v___y_2402_; lean_object* v___y_2403_; lean_object* v___y_2404_; lean_object* v___y_2405_; lean_object* v___y_2406_; lean_object* v___y_2407_; lean_object* v_majorTypeArgs_2408_; lean_object* v___y_2409_; lean_object* v___y_2410_; lean_object* v___y_2411_; lean_object* v___y_2412_; lean_object* v___y_2468_; lean_object* v___y_2469_; lean_object* v___y_2470_; lean_object* v___y_2471_; lean_object* v_toCold_2523_; lean_object* v_options_2524_; uint8_t v_hasTrace_2525_; 
v_toCold_2523_ = lean_ctor_get(v___y_2286_, 0);
v_options_2524_ = lean_ctor_get(v_toCold_2523_, 2);
v_hasTrace_2525_ = lean_ctor_get_uint8(v_options_2524_, sizeof(void*)*1);
if (v_hasTrace_2525_ == 0)
{
v___y_2468_ = v___y_2284_;
v___y_2469_ = v___y_2285_;
v___y_2470_ = v___y_2286_;
v___y_2471_ = v___y_2287_;
goto v___jp_2467_;
}
else
{
lean_object* v_inheritedTraceOptions_2526_; lean_object* v___x_2527_; lean_object* v___x_2528_; uint8_t v___x_2529_; 
v_inheritedTraceOptions_2526_ = lean_ctor_get(v_toCold_2523_, 11);
v___x_2527_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__4));
lean_inc(v_cls_2283_);
v___x_2528_ = l_Lean_Name_append(v___x_2527_, v_cls_2283_);
v___x_2529_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2526_, v_options_2524_, v___x_2528_);
lean_dec(v___x_2528_);
if (v___x_2529_ == 0)
{
v___y_2468_ = v___y_2284_;
v___y_2469_ = v___y_2285_;
v___y_2470_ = v___y_2286_;
v___y_2471_ = v___y_2287_;
goto v___jp_2467_;
}
else
{
lean_object* v___x_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; lean_object* v___x_2533_; 
v___x_2530_ = lean_obj_once(&l_Lean_MVarId_induction___lam__1___closed__7, &l_Lean_MVarId_induction___lam__1___closed__7_once, _init_l_Lean_MVarId_induction___lam__1___closed__7);
lean_inc(v_mvarId_2279_);
v___x_2531_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2531_, 0, v_mvarId_2279_);
v___x_2532_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2532_, 0, v___x_2530_);
lean_ctor_set(v___x_2532_, 1, v___x_2531_);
lean_inc(v_cls_2283_);
v___x_2533_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1(v_cls_2283_, v___x_2532_, v___y_2284_, v___y_2285_, v___y_2286_, v___y_2287_);
if (lean_ptr_tag(v___x_2533_) == 0)
{
lean_dec_ref_known(v___x_2533_, 1);
v___y_2468_ = v___y_2284_;
v___y_2469_ = v___y_2285_;
v___y_2470_ = v___y_2286_;
v___y_2471_ = v___y_2287_;
goto v___jp_2467_;
}
else
{
lean_object* v_a_2534_; lean_object* v___x_2536_; uint8_t v_isShared_2537_; uint8_t v_isSharedCheck_2541_; 
lean_dec(v_cls_2283_);
lean_dec_ref(v_givenNames_2282_);
lean_dec(v_recursorName_2281_);
lean_dec(v_majorFVarId_2280_);
lean_dec(v_mvarId_2279_);
lean_dec_ref(v___x_2278_);
v_a_2534_ = lean_ctor_get(v___x_2533_, 0);
v_isSharedCheck_2541_ = !lean_is_exclusive(v___x_2533_);
if (v_isSharedCheck_2541_ == 0)
{
v___x_2536_ = v___x_2533_;
v_isShared_2537_ = v_isSharedCheck_2541_;
goto v_resetjp_2535_;
}
else
{
lean_inc(v_a_2534_);
lean_dec(v___x_2533_);
v___x_2536_ = lean_box(0);
v_isShared_2537_ = v_isSharedCheck_2541_;
goto v_resetjp_2535_;
}
v_resetjp_2535_:
{
lean_object* v___x_2539_; 
if (v_isShared_2537_ == 0)
{
v___x_2539_ = v___x_2536_;
goto v_reusejp_2538_;
}
else
{
lean_object* v_reuseFailAlloc_2540_; 
v_reuseFailAlloc_2540_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2540_, 0, v_a_2534_);
v___x_2539_ = v_reuseFailAlloc_2540_;
goto v_reusejp_2538_;
}
v_reusejp_2538_:
{
return v___x_2539_;
}
}
}
}
}
v___jp_2289_:
{
size_t v_sz_2304_; lean_object* v___x_2305_; lean_object* v___f_2306_; lean_object* v___x_2307_; 
v_sz_2304_ = lean_array_size(v___y_2299_);
v___x_2305_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__3(v_sz_2304_, v___y_2297_, v___y_2299_);
v___f_2306_ = lean_alloc_closure((void*)(l_Lean_MVarId_induction___lam__0___boxed), 14, 9);
lean_closure_set(v___f_2306_, 0, v___y_2290_);
lean_closure_set(v___f_2306_, 1, v___y_2291_);
lean_closure_set(v___f_2306_, 2, v___y_2295_);
lean_closure_set(v___f_2306_, 3, v___y_2294_);
lean_closure_set(v___f_2306_, 4, v___x_2305_);
lean_closure_set(v___f_2306_, 5, v_givenNames_2282_);
lean_closure_set(v___f_2306_, 6, v___y_2296_);
lean_closure_set(v___f_2306_, 7, v___y_2293_);
lean_closure_set(v___f_2306_, 8, v___y_2292_);
v___x_2307_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___redArg(v___y_2298_, v___f_2306_, v___y_2300_, v___y_2301_, v___y_2302_, v___y_2303_);
return v___x_2307_;
}
v___jp_2308_:
{
size_t v_sz_2316_; size_t v___x_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; uint8_t v___x_2320_; uint8_t v___x_2321_; lean_object* v___x_2322_; 
v_sz_2316_ = lean_array_size(v___y_2311_);
v___x_2317_ = ((size_t)0ULL);
lean_inc_ref(v___y_2311_);
v___x_2318_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_induction_spec__1(v_sz_2316_, v___x_2317_, v___y_2311_);
lean_inc(v_majorFVarId_2280_);
v___x_2319_ = lean_array_push(v___x_2318_, v_majorFVarId_2280_);
v___x_2320_ = 1;
v___x_2321_ = 0;
v___x_2322_ = l_Lean_MVarId_revert(v_mvarId_2279_, v___x_2319_, v___x_2320_, v___x_2321_, v___y_2312_, v___y_2313_, v___y_2314_, v___y_2315_);
if (lean_ptr_tag(v___x_2322_) == 0)
{
lean_object* v_a_2323_; lean_object* v_fst_2324_; lean_object* v_snd_2325_; lean_object* v___x_2326_; lean_object* v___x_2327_; lean_object* v___x_2328_; 
v_a_2323_ = lean_ctor_get(v___x_2322_, 0);
lean_inc(v_a_2323_);
lean_dec_ref_known(v___x_2322_, 1);
v_fst_2324_ = lean_ctor_get(v_a_2323_, 0);
lean_inc(v_fst_2324_);
v_snd_2325_ = lean_ctor_get(v_a_2323_, 1);
lean_inc(v_snd_2325_);
lean_dec(v_a_2323_);
v___x_2326_ = lean_array_get_size(v___y_2311_);
v___x_2327_ = lean_box(0);
v___x_2328_ = l_Lean_Meta_introNCore(v_snd_2325_, v___x_2326_, v___x_2327_, v___x_2321_, v___x_2320_, v___y_2312_, v___y_2313_, v___y_2314_, v___y_2315_);
if (lean_ptr_tag(v___x_2328_) == 0)
{
lean_object* v_a_2329_; lean_object* v_fst_2330_; lean_object* v_snd_2331_; lean_object* v___x_2332_; 
v_a_2329_ = lean_ctor_get(v___x_2328_, 0);
lean_inc(v_a_2329_);
lean_dec_ref_known(v___x_2328_, 1);
v_fst_2330_ = lean_ctor_get(v_a_2329_, 0);
lean_inc(v_fst_2330_);
v_snd_2331_ = lean_ctor_get(v_a_2329_, 1);
lean_inc(v_snd_2331_);
lean_dec(v_a_2329_);
v___x_2332_ = l_Lean_Meta_intro1Core(v_snd_2331_, v___x_2320_, v___y_2312_, v___y_2313_, v___y_2314_, v___y_2315_);
if (lean_ptr_tag(v___x_2332_) == 0)
{
lean_object* v_a_2333_; lean_object* v_fst_2334_; lean_object* v_snd_2335_; lean_object* v___x_2337_; uint8_t v_isShared_2338_; uint8_t v_isSharedCheck_2375_; 
v_a_2333_ = lean_ctor_get(v___x_2332_, 0);
lean_inc(v_a_2333_);
lean_dec_ref_known(v___x_2332_, 1);
v_fst_2334_ = lean_ctor_get(v_a_2333_, 0);
v_snd_2335_ = lean_ctor_get(v_a_2333_, 1);
v_isSharedCheck_2375_ = !lean_is_exclusive(v_a_2333_);
if (v_isSharedCheck_2375_ == 0)
{
v___x_2337_ = v_a_2333_;
v_isShared_2338_ = v_isSharedCheck_2375_;
goto v_resetjp_2336_;
}
else
{
lean_inc(v_snd_2335_);
lean_inc(v_fst_2334_);
lean_dec(v_a_2333_);
v___x_2337_ = lean_box(0);
v_isShared_2338_ = v_isSharedCheck_2375_;
goto v_resetjp_2336_;
}
v_resetjp_2336_:
{
lean_object* v___x_2339_; lean_object* v___x_2340_; lean_object* v___x_2341_; lean_object* v___x_2342_; lean_object* v___x_2344_; 
v___x_2339_ = lean_box(0);
lean_inc(v_fst_2334_);
v___x_2340_ = l_Lean_mkFVar(v_fst_2334_);
lean_inc_ref(v___x_2340_);
v___x_2341_ = l_Lean_Meta_FVarSubst_insert(v___x_2339_, v_majorFVarId_2280_, v___x_2340_);
v___x_2342_ = lean_unsigned_to_nat(0u);
if (v_isShared_2338_ == 0)
{
lean_ctor_set(v___x_2337_, 1, v___x_2342_);
lean_ctor_set(v___x_2337_, 0, v___x_2341_);
v___x_2344_ = v___x_2337_;
goto v_reusejp_2343_;
}
else
{
lean_object* v_reuseFailAlloc_2374_; 
v_reuseFailAlloc_2374_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2374_, 0, v___x_2341_);
lean_ctor_set(v_reuseFailAlloc_2374_, 1, v___x_2342_);
v___x_2344_ = v_reuseFailAlloc_2374_;
goto v_reusejp_2343_;
}
v_reusejp_2343_:
{
lean_object* v___x_2345_; lean_object* v_toCold_2346_; lean_object* v_options_2347_; uint8_t v_hasTrace_2348_; 
v___x_2345_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_induction_spec__2(v_fst_2330_, v___y_2311_, v_sz_2316_, v___x_2317_, v___x_2344_);
lean_dec_ref(v___y_2311_);
v_toCold_2346_ = lean_ctor_get(v___y_2314_, 0);
v_options_2347_ = lean_ctor_get(v_toCold_2346_, 2);
v_hasTrace_2348_ = lean_ctor_get_uint8(v_options_2347_, sizeof(void*)*1);
if (v_hasTrace_2348_ == 0)
{
lean_object* v_fst_2349_; 
lean_dec(v_cls_2283_);
v_fst_2349_ = lean_ctor_get(v___x_2345_, 0);
lean_inc(v_fst_2349_);
lean_dec_ref(v___x_2345_);
lean_inc(v_snd_2335_);
v___y_2290_ = v_snd_2335_;
v___y_2291_ = v___y_2309_;
v___y_2292_ = v_fst_2349_;
v___y_2293_ = v___x_2340_;
v___y_2294_ = v___y_2310_;
v___y_2295_ = v_fst_2334_;
v___y_2296_ = v_fst_2324_;
v___y_2297_ = v___x_2317_;
v___y_2298_ = v_snd_2335_;
v___y_2299_ = v_fst_2330_;
v___y_2300_ = v___y_2312_;
v___y_2301_ = v___y_2313_;
v___y_2302_ = v___y_2314_;
v___y_2303_ = v___y_2315_;
goto v___jp_2289_;
}
else
{
lean_object* v_fst_2350_; lean_object* v___x_2352_; uint8_t v_isShared_2353_; uint8_t v_isSharedCheck_2372_; 
v_fst_2350_ = lean_ctor_get(v___x_2345_, 0);
v_isSharedCheck_2372_ = !lean_is_exclusive(v___x_2345_);
if (v_isSharedCheck_2372_ == 0)
{
lean_object* v_unused_2373_; 
v_unused_2373_ = lean_ctor_get(v___x_2345_, 1);
lean_dec(v_unused_2373_);
v___x_2352_ = v___x_2345_;
v_isShared_2353_ = v_isSharedCheck_2372_;
goto v_resetjp_2351_;
}
else
{
lean_inc(v_fst_2350_);
lean_dec(v___x_2345_);
v___x_2352_ = lean_box(0);
v_isShared_2353_ = v_isSharedCheck_2372_;
goto v_resetjp_2351_;
}
v_resetjp_2351_:
{
lean_object* v_inheritedTraceOptions_2354_; lean_object* v___x_2355_; lean_object* v___x_2356_; uint8_t v___x_2357_; 
v_inheritedTraceOptions_2354_ = lean_ctor_get(v_toCold_2346_, 11);
v___x_2355_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__4));
lean_inc(v_cls_2283_);
v___x_2356_ = l_Lean_Name_append(v___x_2355_, v_cls_2283_);
v___x_2357_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2354_, v_options_2347_, v___x_2356_);
lean_dec(v___x_2356_);
if (v___x_2357_ == 0)
{
lean_del_object(v___x_2352_);
lean_dec(v_cls_2283_);
lean_inc(v_snd_2335_);
v___y_2290_ = v_snd_2335_;
v___y_2291_ = v___y_2309_;
v___y_2292_ = v_fst_2350_;
v___y_2293_ = v___x_2340_;
v___y_2294_ = v___y_2310_;
v___y_2295_ = v_fst_2334_;
v___y_2296_ = v_fst_2324_;
v___y_2297_ = v___x_2317_;
v___y_2298_ = v_snd_2335_;
v___y_2299_ = v_fst_2330_;
v___y_2300_ = v___y_2312_;
v___y_2301_ = v___y_2313_;
v___y_2302_ = v___y_2314_;
v___y_2303_ = v___y_2315_;
goto v___jp_2289_;
}
else
{
lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v___x_2361_; 
v___x_2358_ = lean_obj_once(&l_Lean_MVarId_induction___lam__1___closed__1, &l_Lean_MVarId_induction___lam__1___closed__1_once, _init_l_Lean_MVarId_induction___lam__1___closed__1);
lean_inc(v_snd_2335_);
v___x_2359_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2359_, 0, v_snd_2335_);
if (v_isShared_2353_ == 0)
{
lean_ctor_set_tag(v___x_2352_, 7);
lean_ctor_set(v___x_2352_, 1, v___x_2359_);
lean_ctor_set(v___x_2352_, 0, v___x_2358_);
v___x_2361_ = v___x_2352_;
goto v_reusejp_2360_;
}
else
{
lean_object* v_reuseFailAlloc_2371_; 
v_reuseFailAlloc_2371_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2371_, 0, v___x_2358_);
lean_ctor_set(v_reuseFailAlloc_2371_, 1, v___x_2359_);
v___x_2361_ = v_reuseFailAlloc_2371_;
goto v_reusejp_2360_;
}
v_reusejp_2360_:
{
lean_object* v___x_2362_; 
v___x_2362_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1(v_cls_2283_, v___x_2361_, v___y_2312_, v___y_2313_, v___y_2314_, v___y_2315_);
if (lean_ptr_tag(v___x_2362_) == 0)
{
lean_dec_ref_known(v___x_2362_, 1);
lean_inc(v_snd_2335_);
v___y_2290_ = v_snd_2335_;
v___y_2291_ = v___y_2309_;
v___y_2292_ = v_fst_2350_;
v___y_2293_ = v___x_2340_;
v___y_2294_ = v___y_2310_;
v___y_2295_ = v_fst_2334_;
v___y_2296_ = v_fst_2324_;
v___y_2297_ = v___x_2317_;
v___y_2298_ = v_snd_2335_;
v___y_2299_ = v_fst_2330_;
v___y_2300_ = v___y_2312_;
v___y_2301_ = v___y_2313_;
v___y_2302_ = v___y_2314_;
v___y_2303_ = v___y_2315_;
goto v___jp_2289_;
}
else
{
lean_object* v_a_2363_; lean_object* v___x_2365_; uint8_t v_isShared_2366_; uint8_t v_isSharedCheck_2370_; 
lean_dec(v_fst_2350_);
lean_dec_ref(v___x_2340_);
lean_dec(v_snd_2335_);
lean_dec(v_fst_2334_);
lean_dec(v_fst_2330_);
lean_dec(v_fst_2324_);
lean_dec_ref(v___y_2310_);
lean_dec(v___y_2309_);
lean_dec_ref(v_givenNames_2282_);
v_a_2363_ = lean_ctor_get(v___x_2362_, 0);
v_isSharedCheck_2370_ = !lean_is_exclusive(v___x_2362_);
if (v_isSharedCheck_2370_ == 0)
{
v___x_2365_ = v___x_2362_;
v_isShared_2366_ = v_isSharedCheck_2370_;
goto v_resetjp_2364_;
}
else
{
lean_inc(v_a_2363_);
lean_dec(v___x_2362_);
v___x_2365_ = lean_box(0);
v_isShared_2366_ = v_isSharedCheck_2370_;
goto v_resetjp_2364_;
}
v_resetjp_2364_:
{
lean_object* v___x_2368_; 
if (v_isShared_2366_ == 0)
{
v___x_2368_ = v___x_2365_;
goto v_reusejp_2367_;
}
else
{
lean_object* v_reuseFailAlloc_2369_; 
v_reuseFailAlloc_2369_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2369_, 0, v_a_2363_);
v___x_2368_ = v_reuseFailAlloc_2369_;
goto v_reusejp_2367_;
}
v_reusejp_2367_:
{
return v___x_2368_;
}
}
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
lean_object* v_a_2376_; lean_object* v___x_2378_; uint8_t v_isShared_2379_; uint8_t v_isSharedCheck_2383_; 
lean_dec(v_fst_2330_);
lean_dec(v_fst_2324_);
lean_dec_ref(v___y_2311_);
lean_dec_ref(v___y_2310_);
lean_dec(v___y_2309_);
lean_dec(v_cls_2283_);
lean_dec_ref(v_givenNames_2282_);
lean_dec(v_majorFVarId_2280_);
v_a_2376_ = lean_ctor_get(v___x_2332_, 0);
v_isSharedCheck_2383_ = !lean_is_exclusive(v___x_2332_);
if (v_isSharedCheck_2383_ == 0)
{
v___x_2378_ = v___x_2332_;
v_isShared_2379_ = v_isSharedCheck_2383_;
goto v_resetjp_2377_;
}
else
{
lean_inc(v_a_2376_);
lean_dec(v___x_2332_);
v___x_2378_ = lean_box(0);
v_isShared_2379_ = v_isSharedCheck_2383_;
goto v_resetjp_2377_;
}
v_resetjp_2377_:
{
lean_object* v___x_2381_; 
if (v_isShared_2379_ == 0)
{
v___x_2381_ = v___x_2378_;
goto v_reusejp_2380_;
}
else
{
lean_object* v_reuseFailAlloc_2382_; 
v_reuseFailAlloc_2382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2382_, 0, v_a_2376_);
v___x_2381_ = v_reuseFailAlloc_2382_;
goto v_reusejp_2380_;
}
v_reusejp_2380_:
{
return v___x_2381_;
}
}
}
}
else
{
lean_object* v_a_2384_; lean_object* v___x_2386_; uint8_t v_isShared_2387_; uint8_t v_isSharedCheck_2391_; 
lean_dec(v_fst_2324_);
lean_dec_ref(v___y_2311_);
lean_dec_ref(v___y_2310_);
lean_dec(v___y_2309_);
lean_dec(v_cls_2283_);
lean_dec_ref(v_givenNames_2282_);
lean_dec(v_majorFVarId_2280_);
v_a_2384_ = lean_ctor_get(v___x_2328_, 0);
v_isSharedCheck_2391_ = !lean_is_exclusive(v___x_2328_);
if (v_isSharedCheck_2391_ == 0)
{
v___x_2386_ = v___x_2328_;
v_isShared_2387_ = v_isSharedCheck_2391_;
goto v_resetjp_2385_;
}
else
{
lean_inc(v_a_2384_);
lean_dec(v___x_2328_);
v___x_2386_ = lean_box(0);
v_isShared_2387_ = v_isSharedCheck_2391_;
goto v_resetjp_2385_;
}
v_resetjp_2385_:
{
lean_object* v___x_2389_; 
if (v_isShared_2387_ == 0)
{
v___x_2389_ = v___x_2386_;
goto v_reusejp_2388_;
}
else
{
lean_object* v_reuseFailAlloc_2390_; 
v_reuseFailAlloc_2390_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2390_, 0, v_a_2384_);
v___x_2389_ = v_reuseFailAlloc_2390_;
goto v_reusejp_2388_;
}
v_reusejp_2388_:
{
return v___x_2389_;
}
}
}
}
else
{
lean_object* v_a_2392_; lean_object* v___x_2394_; uint8_t v_isShared_2395_; uint8_t v_isSharedCheck_2399_; 
lean_dec_ref(v___y_2311_);
lean_dec_ref(v___y_2310_);
lean_dec(v___y_2309_);
lean_dec(v_cls_2283_);
lean_dec_ref(v_givenNames_2282_);
lean_dec(v_majorFVarId_2280_);
v_a_2392_ = lean_ctor_get(v___x_2322_, 0);
v_isSharedCheck_2399_ = !lean_is_exclusive(v___x_2322_);
if (v_isSharedCheck_2399_ == 0)
{
v___x_2394_ = v___x_2322_;
v_isShared_2395_ = v_isSharedCheck_2399_;
goto v_resetjp_2393_;
}
else
{
lean_inc(v_a_2392_);
lean_dec(v___x_2322_);
v___x_2394_ = lean_box(0);
v_isShared_2395_ = v_isSharedCheck_2399_;
goto v_resetjp_2393_;
}
v_resetjp_2393_:
{
lean_object* v___x_2397_; 
if (v_isShared_2395_ == 0)
{
v___x_2397_ = v___x_2394_;
goto v_reusejp_2396_;
}
else
{
lean_object* v_reuseFailAlloc_2398_; 
v_reuseFailAlloc_2398_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2398_, 0, v_a_2392_);
v___x_2397_ = v_reuseFailAlloc_2398_;
goto v_reusejp_2396_;
}
v_reusejp_2396_:
{
return v___x_2397_;
}
}
}
}
v___jp_2400_:
{
lean_object* v___x_2413_; 
lean_inc_ref(v___y_2407_);
lean_inc(v_mvarId_2279_);
v___x_2413_ = l_List_forM___at___00Lean_MVarId_induction_spec__0(v_majorTypeArgs_2408_, v_mvarId_2279_, v___y_2407_, v___y_2404_, v___y_2409_, v___y_2410_, v___y_2411_, v___y_2412_);
lean_dec_ref(v_majorTypeArgs_2408_);
if (lean_ptr_tag(v___x_2413_) == 0)
{
lean_object* v___x_2414_; 
lean_dec_ref_known(v___x_2413_, 1);
lean_inc(v___y_2406_);
lean_inc(v_mvarId_2279_);
v___x_2414_ = l_Lean_Meta_getMajorTypeIndices(v_mvarId_2279_, v___y_2406_, v___y_2405_, v___y_2407_, v___y_2409_, v___y_2410_, v___y_2411_, v___y_2412_);
if (lean_ptr_tag(v___x_2414_) == 0)
{
lean_object* v_a_2415_; lean_object* v___x_2416_; 
v_a_2415_ = lean_ctor_get(v___x_2414_, 0);
lean_inc(v_a_2415_);
lean_dec_ref_known(v___x_2414_, 1);
lean_inc(v_mvarId_2279_);
v___x_2416_ = l_Lean_MVarId_getType(v_mvarId_2279_, v___y_2409_, v___y_2410_, v___y_2411_, v___y_2412_);
if (lean_ptr_tag(v___x_2416_) == 0)
{
if (v___y_2402_ == 0)
{
lean_object* v_a_2417_; lean_object* v___x_2418_; lean_object* v_a_2419_; lean_object* v___x_2421_; uint8_t v_isShared_2422_; uint8_t v_isSharedCheck_2442_; 
v_a_2417_ = lean_ctor_get(v___x_2416_, 0);
lean_inc(v_a_2417_);
lean_dec_ref_known(v___x_2416_, 1);
lean_inc(v_majorFVarId_2280_);
v___x_2418_ = l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2___redArg(v_a_2417_, v_majorFVarId_2280_, v___y_2410_);
v_a_2419_ = lean_ctor_get(v___x_2418_, 0);
v_isSharedCheck_2442_ = !lean_is_exclusive(v___x_2418_);
if (v_isSharedCheck_2442_ == 0)
{
v___x_2421_ = v___x_2418_;
v_isShared_2422_ = v_isSharedCheck_2442_;
goto v_resetjp_2420_;
}
else
{
lean_inc(v_a_2419_);
lean_dec(v___x_2418_);
v___x_2421_ = lean_box(0);
v_isShared_2422_ = v_isSharedCheck_2442_;
goto v_resetjp_2420_;
}
v_resetjp_2420_:
{
uint8_t v___x_2423_; 
v___x_2423_ = lean_unbox(v_a_2419_);
lean_dec(v_a_2419_);
if (v___x_2423_ == 0)
{
lean_del_object(v___x_2421_);
lean_dec(v___y_2406_);
lean_dec(v_recursorName_2281_);
v___y_2309_ = v___y_2401_;
v___y_2310_ = v___y_2403_;
v___y_2311_ = v_a_2415_;
v___y_2312_ = v___y_2409_;
v___y_2313_ = v___y_2410_;
v___y_2314_ = v___y_2411_;
v___y_2315_ = v___y_2412_;
goto v___jp_2308_;
}
else
{
lean_object* v___x_2425_; 
lean_inc(v_mvarId_2279_);
if (v_isShared_2422_ == 0)
{
lean_ctor_set_tag(v___x_2421_, 1);
lean_ctor_set(v___x_2421_, 0, v_mvarId_2279_);
v___x_2425_ = v___x_2421_;
goto v_reusejp_2424_;
}
else
{
lean_object* v_reuseFailAlloc_2441_; 
v_reuseFailAlloc_2441_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2441_, 0, v_mvarId_2279_);
v___x_2425_ = v_reuseFailAlloc_2441_;
goto v_reusejp_2424_;
}
v_reusejp_2424_:
{
lean_object* v___x_2426_; lean_object* v___x_2427_; lean_object* v___x_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; lean_object* v___x_2431_; lean_object* v___x_2432_; 
v___x_2426_ = lean_obj_once(&l_Lean_MVarId_induction___lam__1___closed__3, &l_Lean_MVarId_induction___lam__1___closed__3_once, _init_l_Lean_MVarId_induction___lam__1___closed__3);
v___x_2427_ = l_Lean_MessageData_ofName(v_recursorName_2281_);
v___x_2428_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2428_, 0, v___x_2426_);
lean_ctor_set(v___x_2428_, 1, v___x_2427_);
v___x_2429_ = lean_obj_once(&l_Lean_MVarId_induction___lam__1___closed__5, &l_Lean_MVarId_induction___lam__1___closed__5_once, _init_l_Lean_MVarId_induction___lam__1___closed__5);
v___x_2430_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2430_, 0, v___x_2428_);
lean_ctor_set(v___x_2430_, 1, v___x_2429_);
v___x_2431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2431_, 0, v___x_2430_);
v___x_2432_ = l_Lean_Meta_throwTacticEx___redArg(v___y_2406_, v___x_2425_, v___x_2431_, v___y_2409_, v___y_2410_, v___y_2411_, v___y_2412_);
lean_dec_ref_known(v___x_2431_, 1);
if (lean_ptr_tag(v___x_2432_) == 0)
{
lean_dec_ref_known(v___x_2432_, 1);
v___y_2309_ = v___y_2401_;
v___y_2310_ = v___y_2403_;
v___y_2311_ = v_a_2415_;
v___y_2312_ = v___y_2409_;
v___y_2313_ = v___y_2410_;
v___y_2314_ = v___y_2411_;
v___y_2315_ = v___y_2412_;
goto v___jp_2308_;
}
else
{
lean_object* v_a_2433_; lean_object* v___x_2435_; uint8_t v_isShared_2436_; uint8_t v_isSharedCheck_2440_; 
lean_dec(v_a_2415_);
lean_dec_ref(v___y_2403_);
lean_dec(v___y_2401_);
lean_dec(v_cls_2283_);
lean_dec_ref(v_givenNames_2282_);
lean_dec(v_majorFVarId_2280_);
lean_dec(v_mvarId_2279_);
v_a_2433_ = lean_ctor_get(v___x_2432_, 0);
v_isSharedCheck_2440_ = !lean_is_exclusive(v___x_2432_);
if (v_isSharedCheck_2440_ == 0)
{
v___x_2435_ = v___x_2432_;
v_isShared_2436_ = v_isSharedCheck_2440_;
goto v_resetjp_2434_;
}
else
{
lean_inc(v_a_2433_);
lean_dec(v___x_2432_);
v___x_2435_ = lean_box(0);
v_isShared_2436_ = v_isSharedCheck_2440_;
goto v_resetjp_2434_;
}
v_resetjp_2434_:
{
lean_object* v___x_2438_; 
if (v_isShared_2436_ == 0)
{
v___x_2438_ = v___x_2435_;
goto v_reusejp_2437_;
}
else
{
lean_object* v_reuseFailAlloc_2439_; 
v_reuseFailAlloc_2439_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2439_, 0, v_a_2433_);
v___x_2438_ = v_reuseFailAlloc_2439_;
goto v_reusejp_2437_;
}
v_reusejp_2437_:
{
return v___x_2438_;
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v___x_2416_, 1);
lean_dec(v___y_2406_);
lean_dec(v_recursorName_2281_);
v___y_2309_ = v___y_2401_;
v___y_2310_ = v___y_2403_;
v___y_2311_ = v_a_2415_;
v___y_2312_ = v___y_2409_;
v___y_2313_ = v___y_2410_;
v___y_2314_ = v___y_2411_;
v___y_2315_ = v___y_2412_;
goto v___jp_2308_;
}
}
else
{
lean_object* v_a_2443_; lean_object* v___x_2445_; uint8_t v_isShared_2446_; uint8_t v_isSharedCheck_2450_; 
lean_dec(v_a_2415_);
lean_dec(v___y_2406_);
lean_dec_ref(v___y_2403_);
lean_dec(v___y_2401_);
lean_dec(v_cls_2283_);
lean_dec_ref(v_givenNames_2282_);
lean_dec(v_recursorName_2281_);
lean_dec(v_majorFVarId_2280_);
lean_dec(v_mvarId_2279_);
v_a_2443_ = lean_ctor_get(v___x_2416_, 0);
v_isSharedCheck_2450_ = !lean_is_exclusive(v___x_2416_);
if (v_isSharedCheck_2450_ == 0)
{
v___x_2445_ = v___x_2416_;
v_isShared_2446_ = v_isSharedCheck_2450_;
goto v_resetjp_2444_;
}
else
{
lean_inc(v_a_2443_);
lean_dec(v___x_2416_);
v___x_2445_ = lean_box(0);
v_isShared_2446_ = v_isSharedCheck_2450_;
goto v_resetjp_2444_;
}
v_resetjp_2444_:
{
lean_object* v___x_2448_; 
if (v_isShared_2446_ == 0)
{
v___x_2448_ = v___x_2445_;
goto v_reusejp_2447_;
}
else
{
lean_object* v_reuseFailAlloc_2449_; 
v_reuseFailAlloc_2449_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2449_, 0, v_a_2443_);
v___x_2448_ = v_reuseFailAlloc_2449_;
goto v_reusejp_2447_;
}
v_reusejp_2447_:
{
return v___x_2448_;
}
}
}
}
else
{
lean_object* v_a_2451_; lean_object* v___x_2453_; uint8_t v_isShared_2454_; uint8_t v_isSharedCheck_2458_; 
lean_dec(v___y_2406_);
lean_dec_ref(v___y_2403_);
lean_dec(v___y_2401_);
lean_dec(v_cls_2283_);
lean_dec_ref(v_givenNames_2282_);
lean_dec(v_recursorName_2281_);
lean_dec(v_majorFVarId_2280_);
lean_dec(v_mvarId_2279_);
v_a_2451_ = lean_ctor_get(v___x_2414_, 0);
v_isSharedCheck_2458_ = !lean_is_exclusive(v___x_2414_);
if (v_isSharedCheck_2458_ == 0)
{
v___x_2453_ = v___x_2414_;
v_isShared_2454_ = v_isSharedCheck_2458_;
goto v_resetjp_2452_;
}
else
{
lean_inc(v_a_2451_);
lean_dec(v___x_2414_);
v___x_2453_ = lean_box(0);
v_isShared_2454_ = v_isSharedCheck_2458_;
goto v_resetjp_2452_;
}
v_resetjp_2452_:
{
lean_object* v___x_2456_; 
if (v_isShared_2454_ == 0)
{
v___x_2456_ = v___x_2453_;
goto v_reusejp_2455_;
}
else
{
lean_object* v_reuseFailAlloc_2457_; 
v_reuseFailAlloc_2457_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2457_, 0, v_a_2451_);
v___x_2456_ = v_reuseFailAlloc_2457_;
goto v_reusejp_2455_;
}
v_reusejp_2455_:
{
return v___x_2456_;
}
}
}
}
else
{
lean_object* v_a_2459_; lean_object* v___x_2461_; uint8_t v_isShared_2462_; uint8_t v_isSharedCheck_2466_; 
lean_dec_ref(v___y_2407_);
lean_dec(v___y_2406_);
lean_dec_ref(v___y_2405_);
lean_dec_ref(v___y_2403_);
lean_dec(v___y_2401_);
lean_dec(v_cls_2283_);
lean_dec_ref(v_givenNames_2282_);
lean_dec(v_recursorName_2281_);
lean_dec(v_majorFVarId_2280_);
lean_dec(v_mvarId_2279_);
v_a_2459_ = lean_ctor_get(v___x_2413_, 0);
v_isSharedCheck_2466_ = !lean_is_exclusive(v___x_2413_);
if (v_isSharedCheck_2466_ == 0)
{
v___x_2461_ = v___x_2413_;
v_isShared_2462_ = v_isSharedCheck_2466_;
goto v_resetjp_2460_;
}
else
{
lean_inc(v_a_2459_);
lean_dec(v___x_2413_);
v___x_2461_ = lean_box(0);
v_isShared_2462_ = v_isSharedCheck_2466_;
goto v_resetjp_2460_;
}
v_resetjp_2460_:
{
lean_object* v___x_2464_; 
if (v_isShared_2462_ == 0)
{
v___x_2464_ = v___x_2461_;
goto v_reusejp_2463_;
}
else
{
lean_object* v_reuseFailAlloc_2465_; 
v_reuseFailAlloc_2465_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2465_, 0, v_a_2459_);
v___x_2464_ = v_reuseFailAlloc_2465_;
goto v_reusejp_2463_;
}
v_reusejp_2463_:
{
return v___x_2464_;
}
}
}
}
v___jp_2467_:
{
lean_object* v___x_2472_; lean_object* v___x_2473_; 
v___x_2472_ = l_Lean_Name_mkStr1(v___x_2278_);
lean_inc(v___x_2472_);
lean_inc(v_mvarId_2279_);
v___x_2473_ = l_Lean_MVarId_checkNotAssigned(v_mvarId_2279_, v___x_2472_, v___y_2468_, v___y_2469_, v___y_2470_, v___y_2471_);
if (lean_ptr_tag(v___x_2473_) == 0)
{
lean_object* v___x_2474_; 
lean_dec_ref_known(v___x_2473_, 1);
lean_inc(v_majorFVarId_2280_);
v___x_2474_ = l_Lean_FVarId_getDecl___redArg(v_majorFVarId_2280_, v___y_2468_, v___y_2470_, v___y_2471_);
if (lean_ptr_tag(v___x_2474_) == 0)
{
lean_object* v_a_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; 
v_a_2475_ = lean_ctor_get(v___x_2474_, 0);
lean_inc(v_a_2475_);
lean_dec_ref_known(v___x_2474_, 1);
v___x_2476_ = lean_box(0);
lean_inc(v_recursorName_2281_);
v___x_2477_ = l_Lean_Meta_mkRecursorInfo(v_recursorName_2281_, v___x_2476_, v___y_2468_, v___y_2469_, v___y_2470_, v___y_2471_);
if (lean_ptr_tag(v___x_2477_) == 0)
{
lean_object* v_a_2478_; lean_object* v_typeName_2479_; uint8_t v_depElim_2480_; lean_object* v_paramsPos_2481_; lean_object* v___x_2482_; lean_object* v___x_2483_; 
v_a_2478_ = lean_ctor_get(v___x_2477_, 0);
lean_inc(v_a_2478_);
lean_dec_ref_known(v___x_2477_, 1);
v_typeName_2479_ = lean_ctor_get(v_a_2478_, 1);
v_depElim_2480_ = lean_ctor_get_uint8(v_a_2478_, sizeof(void*)*8);
v_paramsPos_2481_ = lean_ctor_get(v_a_2478_, 5);
lean_inc(v_paramsPos_2481_);
v___x_2482_ = l_Lean_LocalDecl_type(v_a_2475_);
lean_dec(v_a_2475_);
lean_inc_ref(v___x_2482_);
v___x_2483_ = l_Lean_Meta_whnfUntil(v___x_2482_, v_typeName_2479_, v___y_2468_, v___y_2469_, v___y_2470_, v___y_2471_);
if (lean_ptr_tag(v___x_2483_) == 0)
{
lean_object* v_a_2484_; 
v_a_2484_ = lean_ctor_get(v___x_2483_, 0);
lean_inc(v_a_2484_);
lean_dec_ref_known(v___x_2483_, 1);
if (lean_obj_tag(v_a_2484_) == 1)
{
lean_object* v_val_2485_; uint8_t v___x_2486_; 
lean_dec_ref(v___x_2482_);
v_val_2485_ = lean_ctor_get(v_a_2484_, 0);
lean_inc(v_val_2485_);
lean_dec_ref_known(v_a_2484_, 1);
v___x_2486_ = l_Lean_Expr_isApp(v_val_2485_);
if (v___x_2486_ == 0)
{
lean_object* v___x_2487_; 
v___x_2487_ = ((lean_object*)(l_Lean_Meta_instInhabitedInductionSubgoal_default___closed__0));
lean_inc(v_a_2478_);
lean_inc(v___x_2472_);
v___y_2401_ = v___x_2472_;
v___y_2402_ = v_depElim_2480_;
v___y_2403_ = v_a_2478_;
v___y_2404_ = v_paramsPos_2481_;
v___y_2405_ = v_a_2478_;
v___y_2406_ = v___x_2472_;
v___y_2407_ = v_val_2485_;
v_majorTypeArgs_2408_ = v___x_2487_;
v___y_2409_ = v___y_2468_;
v___y_2410_ = v___y_2469_;
v___y_2411_ = v___y_2470_;
v___y_2412_ = v___y_2471_;
goto v___jp_2400_;
}
else
{
lean_object* v___x_2488_; lean_object* v___x_2489_; 
v___x_2488_ = l_Lean_Expr_getAppNumArgs(v_val_2485_);
v___x_2489_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2488_, v_val_2485_);
lean_dec(v___x_2488_);
lean_inc(v_a_2478_);
lean_inc(v___x_2472_);
v___y_2401_ = v___x_2472_;
v___y_2402_ = v_depElim_2480_;
v___y_2403_ = v_a_2478_;
v___y_2404_ = v_paramsPos_2481_;
v___y_2405_ = v_a_2478_;
v___y_2406_ = v___x_2472_;
v___y_2407_ = v_val_2485_;
v_majorTypeArgs_2408_ = v___x_2489_;
v___y_2409_ = v___y_2468_;
v___y_2410_ = v___y_2469_;
v___y_2411_ = v___y_2470_;
v___y_2412_ = v___y_2471_;
goto v___jp_2400_;
}
}
else
{
lean_object* v___x_2490_; 
lean_dec(v_a_2484_);
lean_dec(v_paramsPos_2481_);
lean_dec(v_a_2478_);
lean_dec(v_cls_2283_);
lean_dec_ref(v_givenNames_2282_);
lean_dec(v_recursorName_2281_);
lean_dec(v_majorFVarId_2280_);
v___x_2490_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg(v___x_2472_, v_mvarId_2279_, v___x_2482_, v___y_2468_, v___y_2469_, v___y_2470_, v___y_2471_);
return v___x_2490_;
}
}
else
{
lean_object* v_a_2491_; lean_object* v___x_2493_; uint8_t v_isShared_2494_; uint8_t v_isSharedCheck_2498_; 
lean_dec_ref(v___x_2482_);
lean_dec(v_paramsPos_2481_);
lean_dec(v_a_2478_);
lean_dec(v___x_2472_);
lean_dec(v_cls_2283_);
lean_dec_ref(v_givenNames_2282_);
lean_dec(v_recursorName_2281_);
lean_dec(v_majorFVarId_2280_);
lean_dec(v_mvarId_2279_);
v_a_2491_ = lean_ctor_get(v___x_2483_, 0);
v_isSharedCheck_2498_ = !lean_is_exclusive(v___x_2483_);
if (v_isSharedCheck_2498_ == 0)
{
v___x_2493_ = v___x_2483_;
v_isShared_2494_ = v_isSharedCheck_2498_;
goto v_resetjp_2492_;
}
else
{
lean_inc(v_a_2491_);
lean_dec(v___x_2483_);
v___x_2493_ = lean_box(0);
v_isShared_2494_ = v_isSharedCheck_2498_;
goto v_resetjp_2492_;
}
v_resetjp_2492_:
{
lean_object* v___x_2496_; 
if (v_isShared_2494_ == 0)
{
v___x_2496_ = v___x_2493_;
goto v_reusejp_2495_;
}
else
{
lean_object* v_reuseFailAlloc_2497_; 
v_reuseFailAlloc_2497_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2497_, 0, v_a_2491_);
v___x_2496_ = v_reuseFailAlloc_2497_;
goto v_reusejp_2495_;
}
v_reusejp_2495_:
{
return v___x_2496_;
}
}
}
}
else
{
lean_object* v_a_2499_; lean_object* v___x_2501_; uint8_t v_isShared_2502_; uint8_t v_isSharedCheck_2506_; 
lean_dec(v_a_2475_);
lean_dec(v___x_2472_);
lean_dec(v_cls_2283_);
lean_dec_ref(v_givenNames_2282_);
lean_dec(v_recursorName_2281_);
lean_dec(v_majorFVarId_2280_);
lean_dec(v_mvarId_2279_);
v_a_2499_ = lean_ctor_get(v___x_2477_, 0);
v_isSharedCheck_2506_ = !lean_is_exclusive(v___x_2477_);
if (v_isSharedCheck_2506_ == 0)
{
v___x_2501_ = v___x_2477_;
v_isShared_2502_ = v_isSharedCheck_2506_;
goto v_resetjp_2500_;
}
else
{
lean_inc(v_a_2499_);
lean_dec(v___x_2477_);
v___x_2501_ = lean_box(0);
v_isShared_2502_ = v_isSharedCheck_2506_;
goto v_resetjp_2500_;
}
v_resetjp_2500_:
{
lean_object* v___x_2504_; 
if (v_isShared_2502_ == 0)
{
v___x_2504_ = v___x_2501_;
goto v_reusejp_2503_;
}
else
{
lean_object* v_reuseFailAlloc_2505_; 
v_reuseFailAlloc_2505_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2505_, 0, v_a_2499_);
v___x_2504_ = v_reuseFailAlloc_2505_;
goto v_reusejp_2503_;
}
v_reusejp_2503_:
{
return v___x_2504_;
}
}
}
}
else
{
lean_object* v_a_2507_; lean_object* v___x_2509_; uint8_t v_isShared_2510_; uint8_t v_isSharedCheck_2514_; 
lean_dec(v___x_2472_);
lean_dec(v_cls_2283_);
lean_dec_ref(v_givenNames_2282_);
lean_dec(v_recursorName_2281_);
lean_dec(v_majorFVarId_2280_);
lean_dec(v_mvarId_2279_);
v_a_2507_ = lean_ctor_get(v___x_2474_, 0);
v_isSharedCheck_2514_ = !lean_is_exclusive(v___x_2474_);
if (v_isSharedCheck_2514_ == 0)
{
v___x_2509_ = v___x_2474_;
v_isShared_2510_ = v_isSharedCheck_2514_;
goto v_resetjp_2508_;
}
else
{
lean_inc(v_a_2507_);
lean_dec(v___x_2474_);
v___x_2509_ = lean_box(0);
v_isShared_2510_ = v_isSharedCheck_2514_;
goto v_resetjp_2508_;
}
v_resetjp_2508_:
{
lean_object* v___x_2512_; 
if (v_isShared_2510_ == 0)
{
v___x_2512_ = v___x_2509_;
goto v_reusejp_2511_;
}
else
{
lean_object* v_reuseFailAlloc_2513_; 
v_reuseFailAlloc_2513_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2513_, 0, v_a_2507_);
v___x_2512_ = v_reuseFailAlloc_2513_;
goto v_reusejp_2511_;
}
v_reusejp_2511_:
{
return v___x_2512_;
}
}
}
}
else
{
lean_object* v_a_2515_; lean_object* v___x_2517_; uint8_t v_isShared_2518_; uint8_t v_isSharedCheck_2522_; 
lean_dec(v___x_2472_);
lean_dec(v_cls_2283_);
lean_dec_ref(v_givenNames_2282_);
lean_dec(v_recursorName_2281_);
lean_dec(v_majorFVarId_2280_);
lean_dec(v_mvarId_2279_);
v_a_2515_ = lean_ctor_get(v___x_2473_, 0);
v_isSharedCheck_2522_ = !lean_is_exclusive(v___x_2473_);
if (v_isSharedCheck_2522_ == 0)
{
v___x_2517_ = v___x_2473_;
v_isShared_2518_ = v_isSharedCheck_2522_;
goto v_resetjp_2516_;
}
else
{
lean_inc(v_a_2515_);
lean_dec(v___x_2473_);
v___x_2517_ = lean_box(0);
v_isShared_2518_ = v_isSharedCheck_2522_;
goto v_resetjp_2516_;
}
v_resetjp_2516_:
{
lean_object* v___x_2520_; 
if (v_isShared_2518_ == 0)
{
v___x_2520_ = v___x_2517_;
goto v_reusejp_2519_;
}
else
{
lean_object* v_reuseFailAlloc_2521_; 
v_reuseFailAlloc_2521_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2521_, 0, v_a_2515_);
v___x_2520_ = v_reuseFailAlloc_2521_;
goto v_reusejp_2519_;
}
v_reusejp_2519_:
{
return v___x_2520_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_induction___lam__1___boxed(lean_object* v___x_2542_, lean_object* v_mvarId_2543_, lean_object* v_majorFVarId_2544_, lean_object* v_recursorName_2545_, lean_object* v_givenNames_2546_, lean_object* v_cls_2547_, lean_object* v___y_2548_, lean_object* v___y_2549_, lean_object* v___y_2550_, lean_object* v___y_2551_, lean_object* v___y_2552_){
_start:
{
lean_object* v_res_2553_; 
v_res_2553_ = l_Lean_MVarId_induction___lam__1(v___x_2542_, v_mvarId_2543_, v_majorFVarId_2544_, v_recursorName_2545_, v_givenNames_2546_, v_cls_2547_, v___y_2548_, v___y_2549_, v___y_2550_, v___y_2551_);
lean_dec(v___y_2551_);
lean_dec_ref(v___y_2550_);
lean_dec(v___y_2549_);
lean_dec_ref(v___y_2548_);
return v_res_2553_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_induction(lean_object* v_mvarId_2554_, lean_object* v_majorFVarId_2555_, lean_object* v_recursorName_2556_, lean_object* v_givenNames_2557_, lean_object* v_a_2558_, lean_object* v_a_2559_, lean_object* v_a_2560_, lean_object* v_a_2561_){
_start:
{
lean_object* v___x_2563_; lean_object* v_cls_2564_; lean_object* v___f_2565_; lean_object* v___x_2566_; 
v___x_2563_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__0));
v_cls_2564_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__2));
lean_inc(v_mvarId_2554_);
v___f_2565_ = lean_alloc_closure((void*)(l_Lean_MVarId_induction___lam__1___boxed), 11, 6);
lean_closure_set(v___f_2565_, 0, v___x_2563_);
lean_closure_set(v___f_2565_, 1, v_mvarId_2554_);
lean_closure_set(v___f_2565_, 2, v_majorFVarId_2555_);
lean_closure_set(v___f_2565_, 3, v_recursorName_2556_);
lean_closure_set(v___f_2565_, 4, v_givenNames_2557_);
lean_closure_set(v___f_2565_, 5, v_cls_2564_);
v___x_2566_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___redArg(v_mvarId_2554_, v___f_2565_, v_a_2558_, v_a_2559_, v_a_2560_, v_a_2561_);
return v___x_2566_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_induction___boxed(lean_object* v_mvarId_2567_, lean_object* v_majorFVarId_2568_, lean_object* v_recursorName_2569_, lean_object* v_givenNames_2570_, lean_object* v_a_2571_, lean_object* v_a_2572_, lean_object* v_a_2573_, lean_object* v_a_2574_, lean_object* v_a_2575_){
_start:
{
lean_object* v_res_2576_; 
v_res_2576_ = l_Lean_MVarId_induction(v_mvarId_2567_, v_majorFVarId_2568_, v_recursorName_2569_, v_givenNames_2570_, v_a_2571_, v_a_2572_, v_a_2573_, v_a_2574_);
lean_dec(v_a_2574_);
lean_dec_ref(v_a_2573_);
lean_dec(v_a_2572_);
lean_dec_ref(v_a_2571_);
return v_res_2576_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; 
v___x_2624_ = lean_unsigned_to_nat(2221195325u);
v___x_2625_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_));
v___x_2626_ = l_Lean_Name_num___override(v___x_2625_, v___x_2624_);
return v___x_2626_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; 
v___x_2628_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_));
v___x_2629_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_);
v___x_2630_ = l_Lean_Name_str___override(v___x_2629_, v___x_2628_);
return v___x_2630_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2632_; lean_object* v___x_2633_; lean_object* v___x_2634_; 
v___x_2632_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_));
v___x_2633_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_);
v___x_2634_ = l_Lean_Name_str___override(v___x_2633_, v___x_2632_);
return v___x_2634_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; 
v___x_2635_ = lean_unsigned_to_nat(2u);
v___x_2636_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_);
v___x_2637_ = l_Lean_Name_num___override(v___x_2636_, v___x_2635_);
return v___x_2637_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2639_; uint8_t v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; 
v___x_2639_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__2));
v___x_2640_ = 0;
v___x_2641_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_);
v___x_2642_ = l_Lean_registerTraceClass(v___x_2639_, v___x_2640_, v___x_2641_);
return v___x_2642_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2____boxed(lean_object* v_a_2643_){
_start:
{
lean_object* v_res_2644_; 
v_res_2644_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_();
return v_res_2644_;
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
res = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_();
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
