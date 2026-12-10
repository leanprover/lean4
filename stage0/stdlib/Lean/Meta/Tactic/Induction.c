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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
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
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_normalizeLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Lean_Meta_whnfUntil(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_Meta_throwTacticEx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_whnfForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_synthInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Expr_abstractM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
uint8_t l_Lean_Level_isZero(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_Meta_mkTacticExMsg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_tagWithErrorName(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_indentExpr(lean_object*);
uint8_t l_Lean_Expr_isHeadBetaTarget(lean_object*, uint8_t);
lean_object* l_Lean_Expr_headBeta(lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
double lean_float_of_nat(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
lean_object* l_Lean_Meta_introNCore(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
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
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_MVarId_revert(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_intro1Core(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_MVarId_checkNotAssigned(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkRecursorInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static lean_once_cell_t l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___closed__0;
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___closed__1_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___closed__2 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___closed__2_value;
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
static lean_once_cell_t l_Lean_Meta_getMajorTypeIndices___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_getMajorTypeIndices___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_getMajorTypeIndices(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMajorTypeIndices___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Meta_mkRecursorAppPrefix_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Meta_mkRecursorAppPrefix_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__0 = (const lean_object*)&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__0_value;
static const lean_ctor_object l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__1 = (const lean_object*)&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__1_value;
static const lean_string_object l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__2 = (const lean_object*)&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__2_value;
static const lean_ctor_object l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__3 = (const lean_object*)&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__3_value;
static const lean_string_object l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__4 = (const lean_object*)&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__4_value;
static const lean_string_object l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "propRecLargeElim"};
static const lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__5 = (const lean_object*)&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__5_value;
static const lean_ctor_object l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__4_value),LEAN_SCALAR_PTR_LITERAL(43, 31, 155, 49, 49, 182, 172, 127)}};
static const lean_ctor_object l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__6_value_aux_0),((lean_object*)&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__5_value),LEAN_SCALAR_PTR_LITERAL(247, 150, 90, 37, 93, 225, 222, 61)}};
static const lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__6 = (const lean_object*)&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__6_value;
static const lean_string_object l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "recursor `"};
static const lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__7 = (const lean_object*)&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__7_value;
static lean_once_cell_t l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__8;
static const lean_string_object l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "` can only eliminate into `Prop`"};
static const lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__9 = (const lean_object*)&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__9_value;
static lean_once_cell_t l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__10;
static const lean_string_object l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "major premise is not of the form (C ...)"};
static const lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__11 = (const lean_object*)&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__11_value;
static const lean_ctor_object l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__11_value)}};
static const lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__12 = (const lean_object*)&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__12_value;
static lean_once_cell_t l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__13;
static lean_once_cell_t l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__14;
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkRecursorAppPrefix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkRecursorAppPrefix___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_induction_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_induction_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_induction_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_induction_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_MVarId_induction_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_MVarId_induction_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "after revert&intro\n"};
static const lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__0 = (const lean_object*)&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__0_value;
static lean_once_cell_t l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__1;
static const lean_string_object l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "recursor '"};
static const lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__2 = (const lean_object*)&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__2_value;
static lean_once_cell_t l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__3;
static const lean_string_object l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 82, .m_capacity = 82, .m_length = 81, .m_data = "' does not support dependent elimination, but conclusion depends on major premise"};
static const lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__4 = (const lean_object*)&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__4_value;
static lean_once_cell_t l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__5;
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_induction___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "initial\n"};
static const lean_object* l_Lean_MVarId_induction___lam__0___closed__0 = (const lean_object*)&l_Lean_MVarId_induction___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_MVarId_induction___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_induction___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_MVarId_induction___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_induction___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
switch(lean_obj_tag(v_x_1_))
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
if (lean_obj_tag(v_x_32_) == 0)
{
lean_object* v___x_39_; 
lean_dec(v_mvarId_30_);
v___x_39_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_39_, 0, v_x_33_);
return v___x_39_;
}
else
{
lean_object* v_head_40_; lean_object* v_tail_41_; lean_object* v_a_43_; 
v_head_40_ = lean_ctor_get(v_x_32_, 0);
lean_inc(v_head_40_);
v_tail_41_ = lean_ctor_get(v_x_32_, 1);
lean_inc(v_tail_41_);
lean_dec_ref_known(v_x_32_, 2);
if (lean_obj_tag(v_head_40_) == 0)
{
lean_object* v___x_46_; 
lean_inc(v_a_37_);
lean_inc_ref(v_a_36_);
lean_inc(v_a_35_);
lean_inc_ref(v_a_34_);
lean_inc_ref(v_x_33_);
v___x_46_ = lean_infer_type(v_x_33_, v_a_34_, v_a_35_, v_a_36_, v_a_37_);
if (lean_obj_tag(v___x_46_) == 0)
{
lean_object* v_a_47_; lean_object* v___x_48_; 
v_a_47_ = lean_ctor_get(v___x_46_, 0);
lean_inc(v_a_47_);
lean_dec_ref_known(v___x_46_, 1);
v___x_48_ = l_Lean_Meta_whnfForall(v_a_47_, v_a_34_, v_a_35_, v_a_36_, v_a_37_);
if (lean_obj_tag(v___x_48_) == 0)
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
if (lean_obj_tag(v___x_54_) == 0)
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
if (lean_obj_tag(v___x_66_) == 0)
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
else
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
v___jp_42_:
{
lean_object* v___x_44_; 
v___x_44_ = l_Lean_Expr_app___override(v_x_33_, v_a_43_);
v_x_32_ = v_tail_41_;
v_x_33_ = v___x_44_;
goto _start;
}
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
if (lean_obj_tag(v___x_120_) == 0)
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
lean_object* v___f_156_; lean_object* v___x_6954__overap_157_; lean_object* v___x_158_; 
v___f_156_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__4___closed__0));
v___x_6954__overap_157_ = lean_panic_fn_borrowed(v___f_156_, v_msg_150_);
lean_inc(v___y_154_);
lean_inc_ref(v___y_153_);
lean_inc(v___y_152_);
lean_inc_ref(v___y_151_);
v___x_158_ = lean_apply_5(v___x_6954__overap_157_, v___y_151_, v___y_152_, v___y_153_, v___y_154_, lean_box(0));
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
if (lean_obj_tag(v___x_213_) == 0)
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
if (lean_obj_tag(v_x_280_) == 0)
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
lean_object* v___x_292_; uint8_t v_isShared_293_; uint8_t v_isSharedCheck_329_; 
lean_inc_ref(v_es_285_);
v_isSharedCheck_329_ = !lean_is_exclusive(v_x_280_);
if (v_isSharedCheck_329_ == 0)
{
lean_object* v_unused_330_; 
v_unused_330_ = lean_ctor_get(v_x_280_, 0);
lean_dec(v_unused_330_);
v___x_292_ = v_x_280_;
v_isShared_293_ = v_isSharedCheck_329_;
goto v_resetjp_291_;
}
else
{
lean_dec(v_x_280_);
v___x_292_ = lean_box(0);
v_isShared_293_ = v_isSharedCheck_329_;
goto v_resetjp_291_;
}
v_resetjp_291_:
{
lean_object* v_v_294_; lean_object* v___x_295_; lean_object* v_xs_x27_296_; lean_object* v___y_298_; 
v_v_294_ = lean_array_fget(v_es_285_, v_j_288_);
v___x_295_ = lean_box(0);
v_xs_x27_296_ = lean_array_fset(v_es_285_, v_j_288_, v___x_295_);
switch(lean_obj_tag(v_v_294_))
{
case 0:
{
lean_object* v_key_303_; lean_object* v_val_304_; lean_object* v___x_306_; uint8_t v_isShared_307_; uint8_t v_isSharedCheck_314_; 
v_key_303_ = lean_ctor_get(v_v_294_, 0);
v_val_304_ = lean_ctor_get(v_v_294_, 1);
v_isSharedCheck_314_ = !lean_is_exclusive(v_v_294_);
if (v_isSharedCheck_314_ == 0)
{
v___x_306_ = v_v_294_;
v_isShared_307_ = v_isSharedCheck_314_;
goto v_resetjp_305_;
}
else
{
lean_inc(v_val_304_);
lean_inc(v_key_303_);
lean_dec(v_v_294_);
v___x_306_ = lean_box(0);
v_isShared_307_ = v_isSharedCheck_314_;
goto v_resetjp_305_;
}
v_resetjp_305_:
{
uint8_t v___x_308_; 
v___x_308_ = l_Lean_instBEqMVarId_beq(v_x_283_, v_key_303_);
if (v___x_308_ == 0)
{
lean_object* v___x_309_; lean_object* v___x_310_; 
lean_del_object(v___x_306_);
v___x_309_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_303_, v_val_304_, v_x_283_, v_x_284_);
v___x_310_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_310_, 0, v___x_309_);
v___y_298_ = v___x_310_;
goto v___jp_297_;
}
else
{
lean_object* v___x_312_; 
lean_dec(v_val_304_);
lean_dec(v_key_303_);
if (v_isShared_307_ == 0)
{
lean_ctor_set(v___x_306_, 1, v_x_284_);
lean_ctor_set(v___x_306_, 0, v_x_283_);
v___x_312_ = v___x_306_;
goto v_reusejp_311_;
}
else
{
lean_object* v_reuseFailAlloc_313_; 
v_reuseFailAlloc_313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_313_, 0, v_x_283_);
lean_ctor_set(v_reuseFailAlloc_313_, 1, v_x_284_);
v___x_312_ = v_reuseFailAlloc_313_;
goto v_reusejp_311_;
}
v_reusejp_311_:
{
v___y_298_ = v___x_312_;
goto v___jp_297_;
}
}
}
}
case 1:
{
lean_object* v_node_315_; lean_object* v___x_317_; uint8_t v_isShared_318_; uint8_t v_isSharedCheck_327_; 
v_node_315_ = lean_ctor_get(v_v_294_, 0);
v_isSharedCheck_327_ = !lean_is_exclusive(v_v_294_);
if (v_isSharedCheck_327_ == 0)
{
v___x_317_ = v_v_294_;
v_isShared_318_ = v_isSharedCheck_327_;
goto v_resetjp_316_;
}
else
{
lean_inc(v_node_315_);
lean_dec(v_v_294_);
v___x_317_ = lean_box(0);
v_isShared_318_ = v_isSharedCheck_327_;
goto v_resetjp_316_;
}
v_resetjp_316_:
{
size_t v___x_319_; size_t v___x_320_; size_t v___x_321_; size_t v___x_322_; lean_object* v___x_323_; lean_object* v___x_325_; 
v___x_319_ = ((size_t)5ULL);
v___x_320_ = lean_usize_shift_right(v_x_281_, v___x_319_);
v___x_321_ = ((size_t)1ULL);
v___x_322_ = lean_usize_add(v_x_282_, v___x_321_);
v___x_323_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg(v_node_315_, v___x_320_, v___x_322_, v_x_283_, v_x_284_);
if (v_isShared_318_ == 0)
{
lean_ctor_set(v___x_317_, 0, v___x_323_);
v___x_325_ = v___x_317_;
goto v_reusejp_324_;
}
else
{
lean_object* v_reuseFailAlloc_326_; 
v_reuseFailAlloc_326_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_326_, 0, v___x_323_);
v___x_325_ = v_reuseFailAlloc_326_;
goto v_reusejp_324_;
}
v_reusejp_324_:
{
v___y_298_ = v___x_325_;
goto v___jp_297_;
}
}
}
default: 
{
lean_object* v___x_328_; 
v___x_328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_328_, 0, v_x_283_);
lean_ctor_set(v___x_328_, 1, v_x_284_);
v___y_298_ = v___x_328_;
goto v___jp_297_;
}
}
v___jp_297_:
{
lean_object* v___x_299_; lean_object* v___x_301_; 
v___x_299_ = lean_array_fset(v_xs_x27_296_, v_j_288_, v___y_298_);
lean_dec(v_j_288_);
if (v_isShared_293_ == 0)
{
lean_ctor_set(v___x_292_, 0, v___x_299_);
v___x_301_ = v___x_292_;
goto v_reusejp_300_;
}
else
{
lean_object* v_reuseFailAlloc_302_; 
v_reuseFailAlloc_302_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_302_, 0, v___x_299_);
v___x_301_ = v_reuseFailAlloc_302_;
goto v_reusejp_300_;
}
v_reusejp_300_:
{
return v___x_301_;
}
}
}
}
}
else
{
lean_object* v_ks_331_; lean_object* v_vs_332_; lean_object* v___x_334_; uint8_t v_isShared_335_; uint8_t v_isSharedCheck_350_; 
v_ks_331_ = lean_ctor_get(v_x_280_, 0);
v_vs_332_ = lean_ctor_get(v_x_280_, 1);
v_isSharedCheck_350_ = !lean_is_exclusive(v_x_280_);
if (v_isSharedCheck_350_ == 0)
{
v___x_334_ = v_x_280_;
v_isShared_335_ = v_isSharedCheck_350_;
goto v_resetjp_333_;
}
else
{
lean_inc(v_vs_332_);
lean_inc(v_ks_331_);
lean_dec(v_x_280_);
v___x_334_ = lean_box(0);
v_isShared_335_ = v_isSharedCheck_350_;
goto v_resetjp_333_;
}
v_resetjp_333_:
{
lean_object* v___x_337_; 
if (v_isShared_335_ == 0)
{
v___x_337_ = v___x_334_;
goto v_reusejp_336_;
}
else
{
lean_object* v_reuseFailAlloc_349_; 
v_reuseFailAlloc_349_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_349_, 0, v_ks_331_);
lean_ctor_set(v_reuseFailAlloc_349_, 1, v_vs_332_);
v___x_337_ = v_reuseFailAlloc_349_;
goto v_reusejp_336_;
}
v_reusejp_336_:
{
lean_object* v_newNode_338_; size_t v___x_339_; uint8_t v___x_340_; 
v_newNode_338_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__8___redArg(v___x_337_, v_x_283_, v_x_284_);
v___x_339_ = ((size_t)7ULL);
v___x_340_ = lean_usize_dec_le(v___x_339_, v_x_282_);
if (v___x_340_ == 0)
{
lean_object* v___x_341_; lean_object* v___x_342_; uint8_t v___x_343_; 
v___x_341_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_338_);
v___x_342_ = lean_unsigned_to_nat(4u);
v___x_343_ = lean_nat_dec_lt(v___x_341_, v___x_342_);
lean_dec(v___x_341_);
if (v___x_343_ == 0)
{
lean_object* v_ks_344_; lean_object* v_vs_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; 
v_ks_344_ = lean_ctor_get(v_newNode_338_, 0);
lean_inc_ref(v_ks_344_);
v_vs_345_ = lean_ctor_get(v_newNode_338_, 1);
lean_inc_ref(v_vs_345_);
lean_dec_ref(v_newNode_338_);
v___x_346_ = lean_unsigned_to_nat(0u);
v___x_347_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_348_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__9___redArg(v_x_282_, v_ks_344_, v_vs_345_, v___x_346_, v___x_347_);
lean_dec_ref(v_vs_345_);
lean_dec_ref(v_ks_344_);
return v___x_348_;
}
else
{
return v_newNode_338_;
}
}
else
{
return v_newNode_338_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__9___redArg(size_t v_depth_351_, lean_object* v_keys_352_, lean_object* v_vals_353_, lean_object* v_i_354_, lean_object* v_entries_355_){
_start:
{
lean_object* v___x_356_; uint8_t v___x_357_; 
v___x_356_ = lean_array_get_size(v_keys_352_);
v___x_357_ = lean_nat_dec_lt(v_i_354_, v___x_356_);
if (v___x_357_ == 0)
{
lean_dec(v_i_354_);
return v_entries_355_;
}
else
{
lean_object* v_k_358_; lean_object* v_v_359_; uint64_t v___x_360_; size_t v_h_361_; size_t v___x_362_; lean_object* v___x_363_; size_t v___x_364_; size_t v___x_365_; size_t v___x_366_; size_t v_h_367_; lean_object* v___x_368_; lean_object* v___x_369_; 
v_k_358_ = lean_array_fget_borrowed(v_keys_352_, v_i_354_);
v_v_359_ = lean_array_fget_borrowed(v_vals_353_, v_i_354_);
v___x_360_ = l_Lean_instHashableMVarId_hash(v_k_358_);
v_h_361_ = lean_uint64_to_usize(v___x_360_);
v___x_362_ = ((size_t)5ULL);
v___x_363_ = lean_unsigned_to_nat(1u);
v___x_364_ = ((size_t)1ULL);
v___x_365_ = lean_usize_sub(v_depth_351_, v___x_364_);
v___x_366_ = lean_usize_mul(v___x_362_, v___x_365_);
v_h_367_ = lean_usize_shift_right(v_h_361_, v___x_366_);
v___x_368_ = lean_nat_add(v_i_354_, v___x_363_);
lean_dec(v_i_354_);
lean_inc(v_v_359_);
lean_inc(v_k_358_);
v___x_369_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg(v_entries_355_, v_h_367_, v_depth_351_, v_k_358_, v_v_359_);
v_i_354_ = v___x_368_;
v_entries_355_ = v___x_369_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__9___redArg___boxed(lean_object* v_depth_371_, lean_object* v_keys_372_, lean_object* v_vals_373_, lean_object* v_i_374_, lean_object* v_entries_375_){
_start:
{
size_t v_depth_boxed_376_; lean_object* v_res_377_; 
v_depth_boxed_376_ = lean_unbox_usize(v_depth_371_);
lean_dec(v_depth_371_);
v_res_377_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__9___redArg(v_depth_boxed_376_, v_keys_372_, v_vals_373_, v_i_374_, v_entries_375_);
lean_dec_ref(v_vals_373_);
lean_dec_ref(v_keys_372_);
return v_res_377_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_x_378_, lean_object* v_x_379_, lean_object* v_x_380_, lean_object* v_x_381_, lean_object* v_x_382_){
_start:
{
size_t v_x_8272__boxed_383_; size_t v_x_8273__boxed_384_; lean_object* v_res_385_; 
v_x_8272__boxed_383_ = lean_unbox_usize(v_x_379_);
lean_dec(v_x_379_);
v_x_8273__boxed_384_ = lean_unbox_usize(v_x_380_);
lean_dec(v_x_380_);
v_res_385_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg(v_x_378_, v_x_8272__boxed_383_, v_x_8273__boxed_384_, v_x_381_, v_x_382_);
return v_res_385_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0___redArg(lean_object* v_x_386_, lean_object* v_x_387_, lean_object* v_x_388_){
_start:
{
uint64_t v___x_389_; size_t v___x_390_; size_t v___x_391_; lean_object* v___x_392_; 
v___x_389_ = l_Lean_instHashableMVarId_hash(v_x_387_);
v___x_390_ = lean_uint64_to_usize(v___x_389_);
v___x_391_ = ((size_t)1ULL);
v___x_392_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg(v_x_386_, v___x_390_, v___x_391_, v_x_387_, v_x_388_);
return v___x_392_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0___redArg(lean_object* v_mvarId_393_, lean_object* v_val_394_, lean_object* v___y_395_){
_start:
{
lean_object* v___x_397_; lean_object* v_mctx_398_; lean_object* v_cache_399_; lean_object* v_zetaDeltaFVarIds_400_; lean_object* v_postponed_401_; lean_object* v_diag_402_; lean_object* v___x_404_; uint8_t v_isShared_405_; uint8_t v_isSharedCheck_431_; 
v___x_397_ = lean_st_ref_take(v___y_395_);
v_mctx_398_ = lean_ctor_get(v___x_397_, 0);
v_cache_399_ = lean_ctor_get(v___x_397_, 1);
v_zetaDeltaFVarIds_400_ = lean_ctor_get(v___x_397_, 2);
v_postponed_401_ = lean_ctor_get(v___x_397_, 3);
v_diag_402_ = lean_ctor_get(v___x_397_, 4);
v_isSharedCheck_431_ = !lean_is_exclusive(v___x_397_);
if (v_isSharedCheck_431_ == 0)
{
v___x_404_ = v___x_397_;
v_isShared_405_ = v_isSharedCheck_431_;
goto v_resetjp_403_;
}
else
{
lean_inc(v_diag_402_);
lean_inc(v_postponed_401_);
lean_inc(v_zetaDeltaFVarIds_400_);
lean_inc(v_cache_399_);
lean_inc(v_mctx_398_);
lean_dec(v___x_397_);
v___x_404_ = lean_box(0);
v_isShared_405_ = v_isSharedCheck_431_;
goto v_resetjp_403_;
}
v_resetjp_403_:
{
lean_object* v_depth_406_; lean_object* v_levelAssignDepth_407_; lean_object* v_lmvarCounter_408_; lean_object* v_mvarCounter_409_; lean_object* v_lDecls_410_; lean_object* v_decls_411_; lean_object* v_userNames_412_; lean_object* v_lAssignment_413_; lean_object* v_eAssignment_414_; lean_object* v_dAssignment_415_; lean_object* v_instanceTypedMVars_416_; lean_object* v___x_418_; uint8_t v_isShared_419_; uint8_t v_isSharedCheck_430_; 
v_depth_406_ = lean_ctor_get(v_mctx_398_, 0);
v_levelAssignDepth_407_ = lean_ctor_get(v_mctx_398_, 1);
v_lmvarCounter_408_ = lean_ctor_get(v_mctx_398_, 2);
v_mvarCounter_409_ = lean_ctor_get(v_mctx_398_, 3);
v_lDecls_410_ = lean_ctor_get(v_mctx_398_, 4);
v_decls_411_ = lean_ctor_get(v_mctx_398_, 5);
v_userNames_412_ = lean_ctor_get(v_mctx_398_, 6);
v_lAssignment_413_ = lean_ctor_get(v_mctx_398_, 7);
v_eAssignment_414_ = lean_ctor_get(v_mctx_398_, 8);
v_dAssignment_415_ = lean_ctor_get(v_mctx_398_, 9);
v_instanceTypedMVars_416_ = lean_ctor_get(v_mctx_398_, 10);
v_isSharedCheck_430_ = !lean_is_exclusive(v_mctx_398_);
if (v_isSharedCheck_430_ == 0)
{
v___x_418_ = v_mctx_398_;
v_isShared_419_ = v_isSharedCheck_430_;
goto v_resetjp_417_;
}
else
{
lean_inc(v_instanceTypedMVars_416_);
lean_inc(v_dAssignment_415_);
lean_inc(v_eAssignment_414_);
lean_inc(v_lAssignment_413_);
lean_inc(v_userNames_412_);
lean_inc(v_decls_411_);
lean_inc(v_lDecls_410_);
lean_inc(v_mvarCounter_409_);
lean_inc(v_lmvarCounter_408_);
lean_inc(v_levelAssignDepth_407_);
lean_inc(v_depth_406_);
lean_dec(v_mctx_398_);
v___x_418_ = lean_box(0);
v_isShared_419_ = v_isSharedCheck_430_;
goto v_resetjp_417_;
}
v_resetjp_417_:
{
lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_423_; 
v___x_420_ = lean_box(0);
v___x_421_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0___redArg(v_eAssignment_414_, v_mvarId_393_, v_val_394_);
if (v_isShared_419_ == 0)
{
lean_ctor_set(v___x_418_, 8, v___x_421_);
v___x_423_ = v___x_418_;
goto v_reusejp_422_;
}
else
{
lean_object* v_reuseFailAlloc_429_; 
v_reuseFailAlloc_429_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_429_, 0, v_depth_406_);
lean_ctor_set(v_reuseFailAlloc_429_, 1, v_levelAssignDepth_407_);
lean_ctor_set(v_reuseFailAlloc_429_, 2, v_lmvarCounter_408_);
lean_ctor_set(v_reuseFailAlloc_429_, 3, v_mvarCounter_409_);
lean_ctor_set(v_reuseFailAlloc_429_, 4, v_lDecls_410_);
lean_ctor_set(v_reuseFailAlloc_429_, 5, v_decls_411_);
lean_ctor_set(v_reuseFailAlloc_429_, 6, v_userNames_412_);
lean_ctor_set(v_reuseFailAlloc_429_, 7, v_lAssignment_413_);
lean_ctor_set(v_reuseFailAlloc_429_, 8, v___x_421_);
lean_ctor_set(v_reuseFailAlloc_429_, 9, v_dAssignment_415_);
lean_ctor_set(v_reuseFailAlloc_429_, 10, v_instanceTypedMVars_416_);
v___x_423_ = v_reuseFailAlloc_429_;
goto v_reusejp_422_;
}
v_reusejp_422_:
{
lean_object* v___x_425_; 
if (v_isShared_405_ == 0)
{
lean_ctor_set(v___x_404_, 0, v___x_423_);
v___x_425_ = v___x_404_;
goto v_reusejp_424_;
}
else
{
lean_object* v_reuseFailAlloc_428_; 
v_reuseFailAlloc_428_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_428_, 0, v___x_423_);
lean_ctor_set(v_reuseFailAlloc_428_, 1, v_cache_399_);
lean_ctor_set(v_reuseFailAlloc_428_, 2, v_zetaDeltaFVarIds_400_);
lean_ctor_set(v_reuseFailAlloc_428_, 3, v_postponed_401_);
lean_ctor_set(v_reuseFailAlloc_428_, 4, v_diag_402_);
v___x_425_ = v_reuseFailAlloc_428_;
goto v_reusejp_424_;
}
v_reusejp_424_:
{
lean_object* v___x_426_; lean_object* v___x_427_; 
v___x_426_ = lean_st_ref_put(v___y_395_, v___x_425_);
v___x_427_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_427_, 0, v___x_420_);
return v___x_427_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0___redArg___boxed(lean_object* v_mvarId_432_, lean_object* v_val_433_, lean_object* v___y_434_, lean_object* v___y_435_){
_start:
{
lean_object* v_res_436_; 
v_res_436_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0___redArg(v_mvarId_432_, v_val_433_, v___y_434_);
lean_dec(v___y_434_);
return v_res_436_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__3(size_t v_sz_437_, size_t v_i_438_, lean_object* v_bs_439_){
_start:
{
uint8_t v___x_440_; 
v___x_440_ = lean_usize_dec_lt(v_i_438_, v_sz_437_);
if (v___x_440_ == 0)
{
return v_bs_439_;
}
else
{
lean_object* v_v_441_; lean_object* v___x_442_; lean_object* v_bs_x27_443_; lean_object* v___x_444_; size_t v___x_445_; size_t v___x_446_; lean_object* v___x_447_; 
v_v_441_ = lean_array_uget(v_bs_439_, v_i_438_);
v___x_442_ = lean_unsigned_to_nat(0u);
v_bs_x27_443_ = lean_array_uset(v_bs_439_, v_i_438_, v___x_442_);
v___x_444_ = l_Lean_mkFVar(v_v_441_);
v___x_445_ = ((size_t)1ULL);
v___x_446_ = lean_usize_add(v_i_438_, v___x_445_);
v___x_447_ = lean_array_uset(v_bs_x27_443_, v_i_438_, v___x_444_);
v_i_438_ = v___x_446_;
v_bs_439_ = v___x_447_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__3___boxed(lean_object* v_sz_449_, lean_object* v_i_450_, lean_object* v_bs_451_){
_start:
{
size_t v_sz_boxed_452_; size_t v_i_boxed_453_; lean_object* v_res_454_; 
v_sz_boxed_452_ = lean_unbox_usize(v_sz_449_);
lean_dec(v_sz_449_);
v_i_boxed_453_ = lean_unbox_usize(v_i_450_);
lean_dec(v_i_450_);
v_res_454_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__3(v_sz_boxed_452_, v_i_boxed_453_, v_bs_451_);
return v_res_454_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1_spec__2(lean_object* v_msgData_455_, lean_object* v___y_456_, lean_object* v___y_457_, lean_object* v___y_458_, lean_object* v___y_459_){
_start:
{
lean_object* v___x_461_; lean_object* v_env_462_; uint8_t v___x_463_; lean_object* v_env_464_; lean_object* v___x_465_; lean_object* v_toCold_466_; lean_object* v_mctx_467_; lean_object* v_lctx_468_; lean_object* v_options_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; 
v___x_461_ = lean_st_ref_get(v___y_459_);
v_env_462_ = lean_ctor_get(v___x_461_, 0);
lean_inc_ref(v_env_462_);
lean_dec(v___x_461_);
v___x_463_ = 0;
v_env_464_ = l_Lean_Environment_setRecordingDeps(v_env_462_, v___x_463_);
v___x_465_ = lean_st_ref_get(v___y_457_);
v_toCold_466_ = lean_ctor_get(v___y_458_, 0);
v_mctx_467_ = lean_ctor_get(v___x_465_, 0);
lean_inc_ref(v_mctx_467_);
lean_dec(v___x_465_);
v_lctx_468_ = lean_ctor_get(v___y_456_, 2);
v_options_469_ = lean_ctor_get(v_toCold_466_, 2);
lean_inc_ref(v_options_469_);
lean_inc_ref(v_lctx_468_);
v___x_470_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_470_, 0, v_env_464_);
lean_ctor_set(v___x_470_, 1, v_mctx_467_);
lean_ctor_set(v___x_470_, 2, v_lctx_468_);
lean_ctor_set(v___x_470_, 3, v_options_469_);
v___x_471_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_471_, 0, v___x_470_);
lean_ctor_set(v___x_471_, 1, v_msgData_455_);
v___x_472_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_472_, 0, v___x_471_);
return v___x_472_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1_spec__2___boxed(lean_object* v_msgData_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_){
_start:
{
lean_object* v_res_479_; 
v_res_479_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1_spec__2(v_msgData_473_, v___y_474_, v___y_475_, v___y_476_, v___y_477_);
lean_dec(v___y_477_);
lean_dec_ref(v___y_476_);
lean_dec(v___y_475_);
lean_dec_ref(v___y_474_);
return v_res_479_;
}
}
static double _init_l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___closed__0(void){
_start:
{
lean_object* v___x_480_; double v___x_481_; 
v___x_480_ = lean_unsigned_to_nat(0u);
v___x_481_ = lean_float_of_nat(v___x_480_);
return v___x_481_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1(lean_object* v_cls_485_, lean_object* v_msg_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_){
_start:
{
lean_object* v_ref_492_; lean_object* v___x_493_; lean_object* v_a_494_; lean_object* v___x_496_; uint8_t v_isShared_497_; uint8_t v_isSharedCheck_539_; 
v_ref_492_ = lean_ctor_get(v___y_489_, 2);
v___x_493_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1_spec__2(v_msg_486_, v___y_487_, v___y_488_, v___y_489_, v___y_490_);
v_a_494_ = lean_ctor_get(v___x_493_, 0);
v_isSharedCheck_539_ = !lean_is_exclusive(v___x_493_);
if (v_isSharedCheck_539_ == 0)
{
v___x_496_ = v___x_493_;
v_isShared_497_ = v_isSharedCheck_539_;
goto v_resetjp_495_;
}
else
{
lean_inc(v_a_494_);
lean_dec(v___x_493_);
v___x_496_ = lean_box(0);
v_isShared_497_ = v_isSharedCheck_539_;
goto v_resetjp_495_;
}
v_resetjp_495_:
{
lean_object* v___x_498_; lean_object* v_traceState_499_; lean_object* v_env_500_; lean_object* v_nextMacroScope_501_; lean_object* v_ngen_502_; lean_object* v_auxDeclNGen_503_; lean_object* v_cache_504_; lean_object* v_recordedDeps_505_; lean_object* v_messages_506_; lean_object* v_infoState_507_; lean_object* v_snapshotTasks_508_; lean_object* v___x_510_; uint8_t v_isShared_511_; uint8_t v_isSharedCheck_538_; 
v___x_498_ = lean_st_ref_take(v___y_490_);
v_traceState_499_ = lean_ctor_get(v___x_498_, 4);
v_env_500_ = lean_ctor_get(v___x_498_, 0);
v_nextMacroScope_501_ = lean_ctor_get(v___x_498_, 1);
v_ngen_502_ = lean_ctor_get(v___x_498_, 2);
v_auxDeclNGen_503_ = lean_ctor_get(v___x_498_, 3);
v_cache_504_ = lean_ctor_get(v___x_498_, 5);
v_recordedDeps_505_ = lean_ctor_get(v___x_498_, 6);
v_messages_506_ = lean_ctor_get(v___x_498_, 7);
v_infoState_507_ = lean_ctor_get(v___x_498_, 8);
v_snapshotTasks_508_ = lean_ctor_get(v___x_498_, 9);
v_isSharedCheck_538_ = !lean_is_exclusive(v___x_498_);
if (v_isSharedCheck_538_ == 0)
{
v___x_510_ = v___x_498_;
v_isShared_511_ = v_isSharedCheck_538_;
goto v_resetjp_509_;
}
else
{
lean_inc(v_snapshotTasks_508_);
lean_inc(v_infoState_507_);
lean_inc(v_messages_506_);
lean_inc(v_recordedDeps_505_);
lean_inc(v_cache_504_);
lean_inc(v_traceState_499_);
lean_inc(v_auxDeclNGen_503_);
lean_inc(v_ngen_502_);
lean_inc(v_nextMacroScope_501_);
lean_inc(v_env_500_);
lean_dec(v___x_498_);
v___x_510_ = lean_box(0);
v_isShared_511_ = v_isSharedCheck_538_;
goto v_resetjp_509_;
}
v_resetjp_509_:
{
uint64_t v_tid_512_; lean_object* v_traces_513_; lean_object* v___x_515_; uint8_t v_isShared_516_; uint8_t v_isSharedCheck_537_; 
v_tid_512_ = lean_ctor_get_uint64(v_traceState_499_, sizeof(void*)*1);
v_traces_513_ = lean_ctor_get(v_traceState_499_, 0);
v_isSharedCheck_537_ = !lean_is_exclusive(v_traceState_499_);
if (v_isSharedCheck_537_ == 0)
{
v___x_515_ = v_traceState_499_;
v_isShared_516_ = v_isSharedCheck_537_;
goto v_resetjp_514_;
}
else
{
lean_inc(v_traces_513_);
lean_dec(v_traceState_499_);
v___x_515_ = lean_box(0);
v_isShared_516_ = v_isSharedCheck_537_;
goto v_resetjp_514_;
}
v_resetjp_514_:
{
lean_object* v___x_517_; lean_object* v___x_518_; double v___x_519_; uint8_t v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_528_; 
v___x_517_ = lean_box(0);
v___x_518_ = lean_box(0);
v___x_519_ = lean_float_once(&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___closed__0, &l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___closed__0_once, _init_l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___closed__0);
v___x_520_ = 0;
v___x_521_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___closed__1));
v___x_522_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_522_, 0, v_cls_485_);
lean_ctor_set(v___x_522_, 1, v___x_518_);
lean_ctor_set(v___x_522_, 2, v___x_521_);
lean_ctor_set_float(v___x_522_, sizeof(void*)*3, v___x_519_);
lean_ctor_set_float(v___x_522_, sizeof(void*)*3 + 8, v___x_519_);
lean_ctor_set_uint8(v___x_522_, sizeof(void*)*3 + 16, v___x_520_);
v___x_523_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___closed__2));
v___x_524_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_524_, 0, v___x_522_);
lean_ctor_set(v___x_524_, 1, v_a_494_);
lean_ctor_set(v___x_524_, 2, v___x_523_);
lean_inc(v_ref_492_);
v___x_525_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_525_, 0, v_ref_492_);
lean_ctor_set(v___x_525_, 1, v___x_524_);
v___x_526_ = l_Lean_PersistentArray_push___redArg(v_traces_513_, v___x_525_);
if (v_isShared_516_ == 0)
{
lean_ctor_set(v___x_515_, 0, v___x_526_);
v___x_528_ = v___x_515_;
goto v_reusejp_527_;
}
else
{
lean_object* v_reuseFailAlloc_536_; 
v_reuseFailAlloc_536_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_536_, 0, v___x_526_);
lean_ctor_set_uint64(v_reuseFailAlloc_536_, sizeof(void*)*1, v_tid_512_);
v___x_528_ = v_reuseFailAlloc_536_;
goto v_reusejp_527_;
}
v_reusejp_527_:
{
lean_object* v___x_530_; 
if (v_isShared_511_ == 0)
{
lean_ctor_set(v___x_510_, 4, v___x_528_);
v___x_530_ = v___x_510_;
goto v_reusejp_529_;
}
else
{
lean_object* v_reuseFailAlloc_535_; 
v_reuseFailAlloc_535_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_535_, 0, v_env_500_);
lean_ctor_set(v_reuseFailAlloc_535_, 1, v_nextMacroScope_501_);
lean_ctor_set(v_reuseFailAlloc_535_, 2, v_ngen_502_);
lean_ctor_set(v_reuseFailAlloc_535_, 3, v_auxDeclNGen_503_);
lean_ctor_set(v_reuseFailAlloc_535_, 4, v___x_528_);
lean_ctor_set(v_reuseFailAlloc_535_, 5, v_cache_504_);
lean_ctor_set(v_reuseFailAlloc_535_, 6, v_recordedDeps_505_);
lean_ctor_set(v_reuseFailAlloc_535_, 7, v_messages_506_);
lean_ctor_set(v_reuseFailAlloc_535_, 8, v_infoState_507_);
lean_ctor_set(v_reuseFailAlloc_535_, 9, v_snapshotTasks_508_);
v___x_530_ = v_reuseFailAlloc_535_;
goto v_reusejp_529_;
}
v_reusejp_529_:
{
lean_object* v___x_531_; lean_object* v___x_533_; 
v___x_531_ = lean_st_ref_put(v___y_490_, v___x_530_);
if (v_isShared_497_ == 0)
{
lean_ctor_set(v___x_496_, 0, v___x_517_);
v___x_533_ = v___x_496_;
goto v_reusejp_532_;
}
else
{
lean_object* v_reuseFailAlloc_534_; 
v_reuseFailAlloc_534_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_534_, 0, v___x_517_);
v___x_533_ = v_reuseFailAlloc_534_;
goto v_reusejp_532_;
}
v_reusejp_532_:
{
return v___x_533_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1___boxed(lean_object* v_cls_540_, lean_object* v_msg_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_, lean_object* v___y_546_){
_start:
{
lean_object* v_res_547_; 
v_res_547_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1(v_cls_540_, v_msg_541_, v___y_542_, v___y_543_, v___y_544_, v___y_545_);
lean_dec(v___y_545_);
lean_dec_ref(v___y_544_);
lean_dec(v___y_543_);
lean_dec_ref(v___y_542_);
return v_res_547_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__5(void){
_start:
{
lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; 
v___x_557_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__2));
v___x_558_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__4));
v___x_559_ = l_Lean_Name_append(v___x_558_, v___x_557_);
return v___x_559_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__7(void){
_start:
{
lean_object* v___x_561_; lean_object* v___x_562_; 
v___x_561_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__6));
v___x_562_ = l_Lean_stringToMessageData(v___x_561_);
return v___x_562_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__9(void){
_start:
{
lean_object* v___x_564_; lean_object* v___x_565_; 
v___x_564_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__8));
v___x_565_ = l_Lean_stringToMessageData(v___x_564_);
return v___x_565_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__11(void){
_start:
{
lean_object* v___x_567_; lean_object* v___x_568_; 
v___x_567_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__10));
v___x_568_ = l_Lean_stringToMessageData(v___x_567_);
return v___x_568_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__15(void){
_start:
{
lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; 
v___x_572_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__14));
v___x_573_ = lean_unsigned_to_nat(15u);
v___x_574_ = lean_unsigned_to_nat(120u);
v___x_575_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__13));
v___x_576_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__12));
v___x_577_ = l_mkPanicMessageWithDecl(v___x_576_, v___x_575_, v___x_574_, v___x_573_, v___x_572_);
return v___x_577_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop(lean_object* v_mvarId_578_, lean_object* v_givenNames_579_, lean_object* v_recursorInfo_580_, lean_object* v_reverted_581_, lean_object* v_major_582_, lean_object* v_indices_583_, lean_object* v_baseSubst_584_, lean_object* v_initialArity_585_, lean_object* v_numMinors_586_, lean_object* v_pos_587_, lean_object* v_minorIdx_588_, lean_object* v_recursor_589_, lean_object* v_recursorType_590_, uint8_t v_consumedMajor_591_, lean_object* v_subgoals_592_, lean_object* v_a_593_, lean_object* v_a_594_, lean_object* v_a_595_, lean_object* v_a_596_){
_start:
{
lean_object* v___y_599_; lean_object* v___y_600_; lean_object* v___y_601_; lean_object* v___y_602_; lean_object* v___x_655_; 
v___x_655_ = l_Lean_Meta_whnfForall(v_recursorType_590_, v_a_593_, v_a_594_, v_a_595_, v_a_596_);
if (lean_obj_tag(v___x_655_) == 0)
{
lean_object* v_a_656_; uint8_t v___x_670_; 
v_a_656_ = lean_ctor_get(v___x_655_, 0);
lean_inc(v_a_656_);
lean_dec_ref_known(v___x_655_, 1);
v___x_670_ = l_Lean_Expr_isForall(v_a_656_);
if (v___x_670_ == 0)
{
lean_dec(v_a_656_);
lean_dec(v_minorIdx_588_);
lean_dec(v_pos_587_);
lean_dec(v_baseSubst_584_);
lean_dec_ref(v_major_582_);
goto v___jp_657_;
}
else
{
lean_object* v_numArgs_671_; uint8_t v___x_672_; uint8_t v___y_674_; lean_object* v___y_675_; lean_object* v___y_676_; lean_object* v___y_677_; lean_object* v___y_678_; lean_object* v___y_679_; lean_object* v___y_680_; lean_object* v___y_681_; lean_object* v___y_682_; lean_object* v___y_683_; lean_object* v___y_684_; lean_object* v___y_685_; lean_object* v___y_686_; lean_object* v___y_687_; uint8_t v___y_688_; lean_object* v___y_724_; lean_object* v___y_725_; uint8_t v___y_726_; lean_object* v___y_727_; lean_object* v___y_728_; lean_object* v___y_729_; lean_object* v___y_730_; lean_object* v___y_731_; lean_object* v___y_732_; lean_object* v___y_733_; lean_object* v___y_734_; lean_object* v___y_735_; lean_object* v___y_736_; lean_object* v___y_737_; uint8_t v___y_755_; lean_object* v___y_756_; lean_object* v___y_757_; lean_object* v___y_758_; lean_object* v___y_759_; lean_object* v___y_760_; lean_object* v___y_761_; lean_object* v___y_762_; lean_object* v___y_763_; lean_object* v___y_764_; lean_object* v___y_765_; lean_object* v___y_766_; lean_object* v___y_767_; uint8_t v___y_811_; lean_object* v___y_812_; lean_object* v___y_813_; lean_object* v___y_814_; lean_object* v___y_815_; lean_object* v___y_816_; lean_object* v___y_817_; lean_object* v___y_818_; lean_object* v___y_819_; lean_object* v___y_831_; lean_object* v___y_832_; lean_object* v___y_833_; lean_object* v___y_834_; lean_object* v___y_835_; lean_object* v___y_836_; lean_object* v___y_837_; uint8_t v___y_838_; uint8_t v___y_854_; lean_object* v___y_855_; lean_object* v___y_856_; lean_object* v___y_857_; lean_object* v___y_858_; lean_object* v___y_859_; lean_object* v___y_860_; lean_object* v___y_861_; 
v_numArgs_671_ = lean_ctor_get(v_recursorInfo_580_, 3);
v___x_672_ = lean_nat_dec_lt(v_pos_587_, v_numArgs_671_);
if (v___x_672_ == 0)
{
lean_dec(v_a_656_);
lean_dec(v_minorIdx_588_);
lean_dec(v_pos_587_);
lean_dec(v_baseSubst_584_);
lean_dec_ref(v_major_582_);
goto v___jp_657_;
}
else
{
lean_object* v___x_921_; uint8_t v___x_922_; 
v___x_921_ = l_Lean_Meta_RecursorInfo_firstIndexPos(v_recursorInfo_580_);
v___x_922_ = lean_nat_dec_eq(v_pos_587_, v___x_921_);
lean_dec(v___x_921_);
if (v___x_922_ == 0)
{
lean_object* v___x_923_; 
lean_inc(v_mvarId_578_);
v___x_923_ = l_Lean_MVarId_getTag(v_mvarId_578_, v_a_593_, v_a_594_, v_a_595_, v_a_596_);
if (lean_obj_tag(v___x_923_) == 0)
{
lean_object* v_a_924_; lean_object* v___y_926_; lean_object* v___y_927_; lean_object* v___y_928_; lean_object* v___y_929_; uint8_t v___x_940_; 
v_a_924_ = lean_ctor_get(v___x_923_, 0);
lean_inc(v_a_924_);
lean_dec_ref_known(v___x_923_, 1);
v___x_940_ = lean_nat_dec_le(v_numMinors_586_, v_minorIdx_588_);
if (v___x_940_ == 0)
{
v___y_926_ = v_a_593_;
v___y_927_ = v_a_594_;
v___y_928_ = v_a_595_;
v___y_929_ = v_a_596_;
goto v___jp_925_;
}
else
{
lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; 
v___x_941_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__1));
lean_inc(v_mvarId_578_);
v___x_942_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_942_, 0, v_mvarId_578_);
v___x_943_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9);
v___x_944_ = l_Lean_Meta_throwTacticEx___redArg(v___x_941_, v___x_942_, v___x_943_, v_a_593_, v_a_594_, v_a_595_, v_a_596_);
if (lean_obj_tag(v___x_944_) == 0)
{
lean_dec_ref_known(v___x_944_, 1);
v___y_926_ = v_a_593_;
v___y_927_ = v_a_594_;
v___y_928_ = v_a_595_;
v___y_929_ = v_a_596_;
goto v___jp_925_;
}
else
{
lean_object* v_a_945_; lean_object* v___x_947_; uint8_t v_isShared_948_; uint8_t v_isSharedCheck_952_; 
lean_dec(v_a_924_);
lean_dec(v_a_656_);
lean_dec_ref(v_subgoals_592_);
lean_dec_ref(v_recursor_589_);
lean_dec(v_minorIdx_588_);
lean_dec(v_pos_587_);
lean_dec(v_baseSubst_584_);
lean_dec_ref(v_major_582_);
lean_dec(v_mvarId_578_);
v_a_945_ = lean_ctor_get(v___x_944_, 0);
v_isSharedCheck_952_ = !lean_is_exclusive(v___x_944_);
if (v_isSharedCheck_952_ == 0)
{
v___x_947_ = v___x_944_;
v_isShared_948_ = v_isSharedCheck_952_;
goto v_resetjp_946_;
}
else
{
lean_inc(v_a_945_);
lean_dec(v___x_944_);
v___x_947_ = lean_box(0);
v_isShared_948_ = v_isSharedCheck_952_;
goto v_resetjp_946_;
}
v_resetjp_946_:
{
lean_object* v___x_950_; 
if (v_isShared_948_ == 0)
{
v___x_950_ = v___x_947_;
goto v_reusejp_949_;
}
else
{
lean_object* v_reuseFailAlloc_951_; 
v_reuseFailAlloc_951_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_951_, 0, v_a_945_);
v___x_950_ = v_reuseFailAlloc_951_;
goto v_reusejp_949_;
}
v_reusejp_949_:
{
return v___x_950_;
}
}
}
}
v___jp_925_:
{
if (lean_obj_tag(v_a_656_) == 7)
{
lean_object* v_binderName_930_; lean_object* v_binderType_931_; uint8_t v_binderInfo_932_; lean_object* v___x_933_; lean_object* v___x_934_; uint8_t v___x_935_; 
v_binderName_930_ = lean_ctor_get(v_a_656_, 0);
v_binderType_931_ = lean_ctor_get(v_a_656_, 1);
v_binderInfo_932_ = lean_ctor_get_uint8(v_a_656_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_931_);
v___x_933_ = l_Lean_Expr_headBeta(v_binderType_931_);
v___x_934_ = lean_unsigned_to_nat(1u);
v___x_935_ = lean_nat_dec_eq(v_numMinors_586_, v___x_934_);
if (v___x_935_ == 0)
{
lean_object* v___x_936_; lean_object* v___x_937_; 
v___x_936_ = l_Lean_Name_eraseMacroScopes(v_binderName_930_);
v___x_937_ = l_Lean_Name_append(v_a_924_, v___x_936_);
v___y_854_ = v_binderInfo_932_;
v___y_855_ = v___y_927_;
v___y_856_ = v___x_934_;
v___y_857_ = v___x_933_;
v___y_858_ = v___y_926_;
v___y_859_ = v___y_929_;
v___y_860_ = v___y_928_;
v___y_861_ = v___x_937_;
goto v___jp_853_;
}
else
{
v___y_854_ = v_binderInfo_932_;
v___y_855_ = v___y_927_;
v___y_856_ = v___x_934_;
v___y_857_ = v___x_933_;
v___y_858_ = v___y_926_;
v___y_859_ = v___y_929_;
v___y_860_ = v___y_928_;
v___y_861_ = v_a_924_;
goto v___jp_853_;
}
}
else
{
lean_object* v___x_938_; lean_object* v___x_939_; 
lean_dec(v_a_924_);
lean_dec(v_a_656_);
lean_dec_ref(v_subgoals_592_);
lean_dec_ref(v_recursor_589_);
lean_dec(v_minorIdx_588_);
lean_dec(v_pos_587_);
lean_dec(v_baseSubst_584_);
lean_dec_ref(v_major_582_);
lean_dec(v_mvarId_578_);
v___x_938_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__15, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__15_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__15);
v___x_939_ = l_panic___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__4(v___x_938_, v___y_926_, v___y_927_, v___y_928_, v___y_929_);
return v___x_939_;
}
}
}
else
{
lean_object* v_a_953_; lean_object* v___x_955_; uint8_t v_isShared_956_; uint8_t v_isSharedCheck_960_; 
lean_dec(v_a_656_);
lean_dec_ref(v_subgoals_592_);
lean_dec_ref(v_recursor_589_);
lean_dec(v_minorIdx_588_);
lean_dec(v_pos_587_);
lean_dec(v_baseSubst_584_);
lean_dec_ref(v_major_582_);
lean_dec(v_mvarId_578_);
v_a_953_ = lean_ctor_get(v___x_923_, 0);
v_isSharedCheck_960_ = !lean_is_exclusive(v___x_923_);
if (v_isSharedCheck_960_ == 0)
{
v___x_955_ = v___x_923_;
v_isShared_956_ = v_isSharedCheck_960_;
goto v_resetjp_954_;
}
else
{
lean_inc(v_a_953_);
lean_dec(v___x_923_);
v___x_955_ = lean_box(0);
v_isShared_956_ = v_isSharedCheck_960_;
goto v_resetjp_954_;
}
v_resetjp_954_:
{
lean_object* v___x_958_; 
if (v_isShared_956_ == 0)
{
v___x_958_ = v___x_955_;
goto v_reusejp_957_;
}
else
{
lean_object* v_reuseFailAlloc_959_; 
v_reuseFailAlloc_959_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_959_, 0, v_a_953_);
v___x_958_ = v_reuseFailAlloc_959_;
goto v_reusejp_957_;
}
v_reusejp_957_:
{
return v___x_958_;
}
}
}
}
else
{
lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v_fst_964_; lean_object* v_snd_965_; uint8_t v___x_981_; 
v___x_961_ = lean_unsigned_to_nat(0u);
v___x_962_ = lean_array_get_size(v_indices_583_);
v___x_981_ = lean_nat_dec_lt(v___x_961_, v___x_962_);
if (v___x_981_ == 0)
{
v_fst_964_ = v_recursor_589_;
v_snd_965_ = v_a_656_;
goto v___jp_963_;
}
else
{
lean_object* v___x_982_; size_t v___x_983_; size_t v___x_984_; lean_object* v___x_985_; 
v___x_982_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_982_, 0, v_recursor_589_);
lean_ctor_set(v___x_982_, 1, v_a_656_);
v___x_983_ = ((size_t)0ULL);
v___x_984_ = lean_usize_of_nat(v___x_962_);
lean_inc(v_mvarId_578_);
v___x_985_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__5(v_mvarId_578_, v_indices_583_, v___x_983_, v___x_984_, v___x_982_, v_a_593_, v_a_594_, v_a_595_, v_a_596_);
if (lean_obj_tag(v___x_985_) == 0)
{
lean_object* v_a_986_; lean_object* v_fst_987_; lean_object* v_snd_988_; 
v_a_986_ = lean_ctor_get(v___x_985_, 0);
lean_inc(v_a_986_);
lean_dec_ref_known(v___x_985_, 1);
v_fst_987_ = lean_ctor_get(v_a_986_, 0);
lean_inc(v_fst_987_);
v_snd_988_ = lean_ctor_get(v_a_986_, 1);
lean_inc(v_snd_988_);
lean_dec(v_a_986_);
v_fst_964_ = v_fst_987_;
v_snd_965_ = v_snd_988_;
goto v___jp_963_;
}
else
{
lean_object* v_a_989_; lean_object* v___x_991_; uint8_t v_isShared_992_; uint8_t v_isSharedCheck_996_; 
lean_dec_ref(v_subgoals_592_);
lean_dec(v_minorIdx_588_);
lean_dec(v_pos_587_);
lean_dec(v_baseSubst_584_);
lean_dec_ref(v_major_582_);
lean_dec(v_mvarId_578_);
v_a_989_ = lean_ctor_get(v___x_985_, 0);
v_isSharedCheck_996_ = !lean_is_exclusive(v___x_985_);
if (v_isSharedCheck_996_ == 0)
{
v___x_991_ = v___x_985_;
v_isShared_992_ = v_isSharedCheck_996_;
goto v_resetjp_990_;
}
else
{
lean_inc(v_a_989_);
lean_dec(v___x_985_);
v___x_991_ = lean_box(0);
v_isShared_992_ = v_isSharedCheck_996_;
goto v_resetjp_990_;
}
v_resetjp_990_:
{
lean_object* v___x_994_; 
if (v_isShared_992_ == 0)
{
v___x_994_ = v___x_991_;
goto v_reusejp_993_;
}
else
{
lean_object* v_reuseFailAlloc_995_; 
v_reuseFailAlloc_995_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_995_, 0, v_a_989_);
v___x_994_ = v_reuseFailAlloc_995_;
goto v_reusejp_993_;
}
v_reusejp_993_:
{
return v___x_994_;
}
}
}
}
v___jp_963_:
{
lean_object* v___x_966_; lean_object* v___x_967_; 
lean_inc_ref(v_major_582_);
v___x_966_ = l_Lean_Expr_app___override(v_fst_964_, v_major_582_);
lean_inc(v_mvarId_578_);
v___x_967_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTypeBody(v_mvarId_578_, v_snd_965_, v_major_582_, v_a_593_, v_a_594_, v_a_595_, v_a_596_);
if (lean_obj_tag(v___x_967_) == 0)
{
lean_object* v_a_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; 
v_a_968_ = lean_ctor_get(v___x_967_, 0);
lean_inc(v_a_968_);
lean_dec_ref_known(v___x_967_, 1);
v___x_969_ = lean_unsigned_to_nat(1u);
v___x_970_ = lean_nat_add(v_pos_587_, v___x_969_);
lean_dec(v_pos_587_);
v___x_971_ = lean_nat_add(v___x_970_, v___x_962_);
lean_dec(v___x_970_);
v_pos_587_ = v___x_971_;
v_recursor_589_ = v___x_966_;
v_recursorType_590_ = v_a_968_;
v_consumedMajor_591_ = v___x_670_;
goto _start;
}
else
{
lean_object* v_a_973_; lean_object* v___x_975_; uint8_t v_isShared_976_; uint8_t v_isSharedCheck_980_; 
lean_dec_ref(v___x_966_);
lean_dec_ref(v_subgoals_592_);
lean_dec(v_minorIdx_588_);
lean_dec(v_pos_587_);
lean_dec(v_baseSubst_584_);
lean_dec_ref(v_major_582_);
lean_dec(v_mvarId_578_);
v_a_973_ = lean_ctor_get(v___x_967_, 0);
v_isSharedCheck_980_ = !lean_is_exclusive(v___x_967_);
if (v_isSharedCheck_980_ == 0)
{
v___x_975_ = v___x_967_;
v_isShared_976_ = v_isSharedCheck_980_;
goto v_resetjp_974_;
}
else
{
lean_inc(v_a_973_);
lean_dec(v___x_967_);
v___x_975_ = lean_box(0);
v_isShared_976_ = v_isSharedCheck_980_;
goto v_resetjp_974_;
}
v_resetjp_974_:
{
lean_object* v___x_978_; 
if (v_isShared_976_ == 0)
{
v___x_978_ = v___x_975_;
goto v_reusejp_977_;
}
else
{
lean_object* v_reuseFailAlloc_979_; 
v_reuseFailAlloc_979_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_979_, 0, v_a_973_);
v___x_978_ = v_reuseFailAlloc_979_;
goto v_reusejp_977_;
}
v_reusejp_977_:
{
return v___x_978_;
}
}
}
}
}
}
v___jp_673_:
{
lean_object* v___x_689_; 
v___x_689_ = l_Lean_Meta_introNCore(v___y_679_, v___y_675_, v___y_677_, v___y_688_, v___y_674_, v___y_681_, v___y_687_, v___y_676_, v___y_678_);
if (lean_obj_tag(v___x_689_) == 0)
{
lean_object* v_a_690_; lean_object* v_fst_691_; lean_object* v_snd_692_; lean_object* v___x_693_; lean_object* v___x_694_; 
v_a_690_ = lean_ctor_get(v___x_689_, 0);
lean_inc(v_a_690_);
lean_dec_ref_known(v___x_689_, 1);
v_fst_691_ = lean_ctor_get(v_a_690_, 0);
lean_inc(v_fst_691_);
v_snd_692_ = lean_ctor_get(v_a_690_, 1);
lean_inc(v_snd_692_);
lean_dec(v_a_690_);
v___x_693_ = lean_box(0);
v___x_694_ = l_Lean_Meta_introNCore(v_snd_692_, v___y_685_, v___x_693_, v___y_674_, v___x_672_, v___y_681_, v___y_687_, v___y_676_, v___y_678_);
if (lean_obj_tag(v___x_694_) == 0)
{
lean_object* v_a_695_; lean_object* v_fst_696_; lean_object* v_snd_697_; lean_object* v___x_698_; size_t v_sz_699_; size_t v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; 
v_a_695_ = lean_ctor_get(v___x_694_, 0);
lean_inc(v_a_695_);
lean_dec_ref_known(v___x_694_, 1);
v_fst_696_ = lean_ctor_get(v_a_695_, 0);
lean_inc(v_fst_696_);
v_snd_697_ = lean_ctor_get(v_a_695_, 1);
lean_inc(v_snd_697_);
lean_dec(v_a_695_);
lean_inc(v_baseSubst_584_);
lean_inc(v___y_680_);
v___x_698_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__2___redArg(v___y_682_, v_reverted_581_, v_fst_696_, v___y_680_, v___y_680_, v_baseSubst_584_);
lean_dec(v___y_680_);
lean_dec(v_fst_696_);
lean_dec(v___y_682_);
v_sz_699_ = lean_array_size(v_fst_691_);
v___x_700_ = ((size_t)0ULL);
v___x_701_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__3(v_sz_699_, v___x_700_, v_fst_691_);
v___x_702_ = lean_nat_add(v_pos_587_, v___y_684_);
lean_dec(v_pos_587_);
v___x_703_ = lean_nat_add(v_minorIdx_588_, v___y_684_);
lean_dec(v_minorIdx_588_);
v___x_704_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_704_, 0, v_snd_697_);
lean_ctor_set(v___x_704_, 1, v___x_701_);
lean_ctor_set(v___x_704_, 2, v___x_698_);
v___x_705_ = lean_array_push(v_subgoals_592_, v___x_704_);
v_pos_587_ = v___x_702_;
v_minorIdx_588_ = v___x_703_;
v_recursor_589_ = v___y_683_;
v_recursorType_590_ = v___y_686_;
v_subgoals_592_ = v___x_705_;
v_a_593_ = v___y_681_;
v_a_594_ = v___y_687_;
v_a_595_ = v___y_676_;
v_a_596_ = v___y_678_;
goto _start;
}
else
{
lean_object* v_a_707_; lean_object* v___x_709_; uint8_t v_isShared_710_; uint8_t v_isSharedCheck_714_; 
lean_dec(v_fst_691_);
lean_dec_ref(v___y_686_);
lean_dec_ref(v___y_683_);
lean_dec(v___y_682_);
lean_dec(v___y_680_);
lean_dec_ref(v_subgoals_592_);
lean_dec(v_minorIdx_588_);
lean_dec(v_pos_587_);
lean_dec(v_baseSubst_584_);
lean_dec_ref(v_major_582_);
lean_dec(v_mvarId_578_);
v_a_707_ = lean_ctor_get(v___x_694_, 0);
v_isSharedCheck_714_ = !lean_is_exclusive(v___x_694_);
if (v_isSharedCheck_714_ == 0)
{
v___x_709_ = v___x_694_;
v_isShared_710_ = v_isSharedCheck_714_;
goto v_resetjp_708_;
}
else
{
lean_inc(v_a_707_);
lean_dec(v___x_694_);
v___x_709_ = lean_box(0);
v_isShared_710_ = v_isSharedCheck_714_;
goto v_resetjp_708_;
}
v_resetjp_708_:
{
lean_object* v___x_712_; 
if (v_isShared_710_ == 0)
{
v___x_712_ = v___x_709_;
goto v_reusejp_711_;
}
else
{
lean_object* v_reuseFailAlloc_713_; 
v_reuseFailAlloc_713_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_713_, 0, v_a_707_);
v___x_712_ = v_reuseFailAlloc_713_;
goto v_reusejp_711_;
}
v_reusejp_711_:
{
return v___x_712_;
}
}
}
}
else
{
lean_object* v_a_715_; lean_object* v___x_717_; uint8_t v_isShared_718_; uint8_t v_isSharedCheck_722_; 
lean_dec_ref(v___y_686_);
lean_dec(v___y_685_);
lean_dec_ref(v___y_683_);
lean_dec(v___y_682_);
lean_dec(v___y_680_);
lean_dec_ref(v_subgoals_592_);
lean_dec(v_minorIdx_588_);
lean_dec(v_pos_587_);
lean_dec(v_baseSubst_584_);
lean_dec_ref(v_major_582_);
lean_dec(v_mvarId_578_);
v_a_715_ = lean_ctor_get(v___x_689_, 0);
v_isSharedCheck_722_ = !lean_is_exclusive(v___x_689_);
if (v_isSharedCheck_722_ == 0)
{
v___x_717_ = v___x_689_;
v_isShared_718_ = v_isSharedCheck_722_;
goto v_resetjp_716_;
}
else
{
lean_inc(v_a_715_);
lean_dec(v___x_689_);
v___x_717_ = lean_box(0);
v_isShared_718_ = v_isSharedCheck_722_;
goto v_resetjp_716_;
}
v_resetjp_716_:
{
lean_object* v___x_720_; 
if (v_isShared_718_ == 0)
{
v___x_720_ = v___x_717_;
goto v_reusejp_719_;
}
else
{
lean_object* v_reuseFailAlloc_721_; 
v_reuseFailAlloc_721_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_721_, 0, v_a_715_);
v___x_720_ = v_reuseFailAlloc_721_;
goto v_reusejp_719_;
}
v_reusejp_719_:
{
return v___x_720_;
}
}
}
}
v___jp_723_:
{
lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; 
v___x_738_ = l_Lean_Expr_mvarId_x21(v___y_729_);
lean_dec_ref(v___y_729_);
v___x_739_ = l_Lean_Expr_fvarId_x21(v_major_582_);
v___x_740_ = l_Lean_MVarId_tryClear(v___x_738_, v___x_739_, v___y_734_, v___y_735_, v___y_736_, v___y_737_);
if (lean_obj_tag(v___x_740_) == 0)
{
uint8_t v_explicit_741_; 
v_explicit_741_ = lean_ctor_get_uint8(v___y_732_, sizeof(void*)*1);
if (v_explicit_741_ == 0)
{
lean_object* v_a_742_; lean_object* v_varNames_743_; 
v_a_742_ = lean_ctor_get(v___x_740_, 0);
lean_inc(v_a_742_);
lean_dec_ref_known(v___x_740_, 1);
v_varNames_743_ = lean_ctor_get(v___y_732_, 0);
lean_inc(v_varNames_743_);
lean_dec_ref(v___y_732_);
v___y_674_ = v___y_726_;
v___y_675_ = v___y_728_;
v___y_676_ = v___y_736_;
v___y_677_ = v_varNames_743_;
v___y_678_ = v___y_737_;
v___y_679_ = v_a_742_;
v___y_680_ = v___y_733_;
v___y_681_ = v___y_734_;
v___y_682_ = v___y_724_;
v___y_683_ = v___y_725_;
v___y_684_ = v___y_727_;
v___y_685_ = v___y_730_;
v___y_686_ = v___y_731_;
v___y_687_ = v___y_735_;
v___y_688_ = v___x_672_;
goto v___jp_673_;
}
else
{
lean_object* v_a_744_; lean_object* v_varNames_745_; 
v_a_744_ = lean_ctor_get(v___x_740_, 0);
lean_inc(v_a_744_);
lean_dec_ref_known(v___x_740_, 1);
v_varNames_745_ = lean_ctor_get(v___y_732_, 0);
lean_inc(v_varNames_745_);
lean_dec_ref(v___y_732_);
v___y_674_ = v___y_726_;
v___y_675_ = v___y_728_;
v___y_676_ = v___y_736_;
v___y_677_ = v_varNames_745_;
v___y_678_ = v___y_737_;
v___y_679_ = v_a_744_;
v___y_680_ = v___y_733_;
v___y_681_ = v___y_734_;
v___y_682_ = v___y_724_;
v___y_683_ = v___y_725_;
v___y_684_ = v___y_727_;
v___y_685_ = v___y_730_;
v___y_686_ = v___y_731_;
v___y_687_ = v___y_735_;
v___y_688_ = v___y_726_;
goto v___jp_673_;
}
}
else
{
lean_object* v_a_746_; lean_object* v___x_748_; uint8_t v_isShared_749_; uint8_t v_isSharedCheck_753_; 
lean_dec(v___y_733_);
lean_dec_ref(v___y_732_);
lean_dec_ref(v___y_731_);
lean_dec(v___y_730_);
lean_dec(v___y_728_);
lean_dec_ref(v___y_725_);
lean_dec(v___y_724_);
lean_dec_ref(v_subgoals_592_);
lean_dec(v_minorIdx_588_);
lean_dec(v_pos_587_);
lean_dec(v_baseSubst_584_);
lean_dec_ref(v_major_582_);
lean_dec(v_mvarId_578_);
v_a_746_ = lean_ctor_get(v___x_740_, 0);
v_isSharedCheck_753_ = !lean_is_exclusive(v___x_740_);
if (v_isSharedCheck_753_ == 0)
{
v___x_748_ = v___x_740_;
v_isShared_749_ = v_isSharedCheck_753_;
goto v_resetjp_747_;
}
else
{
lean_inc(v_a_746_);
lean_dec(v___x_740_);
v___x_748_ = lean_box(0);
v_isShared_749_ = v_isSharedCheck_753_;
goto v_resetjp_747_;
}
v_resetjp_747_:
{
lean_object* v___x_751_; 
if (v_isShared_749_ == 0)
{
v___x_751_ = v___x_748_;
goto v_reusejp_750_;
}
else
{
lean_object* v_reuseFailAlloc_752_; 
v_reuseFailAlloc_752_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_752_, 0, v_a_746_);
v___x_751_ = v_reuseFailAlloc_752_;
goto v_reusejp_750_;
}
v_reusejp_750_:
{
return v___x_751_;
}
}
}
}
v___jp_754_:
{
lean_object* v___x_768_; 
v___x_768_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_757_, v___y_764_, v___y_758_, v___y_765_, v___y_763_, v___y_766_);
if (lean_obj_tag(v___x_768_) == 0)
{
lean_object* v_a_769_; lean_object* v___x_770_; lean_object* v___x_771_; 
v_a_769_ = lean_ctor_get(v___x_768_, 0);
lean_inc_n(v_a_769_, 2);
lean_dec_ref_known(v___x_768_, 1);
v___x_770_ = l_Lean_Expr_app___override(v_recursor_589_, v_a_769_);
lean_inc(v_mvarId_578_);
v___x_771_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTypeBody(v_mvarId_578_, v_a_656_, v_a_769_, v___y_758_, v___y_765_, v___y_763_, v___y_766_);
if (lean_obj_tag(v___x_771_) == 0)
{
lean_object* v_toCold_772_; lean_object* v_options_773_; uint8_t v_hasTrace_774_; 
v_toCold_772_ = lean_ctor_get(v___y_763_, 0);
v_options_773_ = lean_ctor_get(v_toCold_772_, 2);
v_hasTrace_774_ = lean_ctor_get_uint8(v_options_773_, sizeof(void*)*1);
if (v_hasTrace_774_ == 0)
{
lean_object* v_a_775_; 
v_a_775_ = lean_ctor_get(v___x_771_, 0);
lean_inc(v_a_775_);
lean_dec_ref_known(v___x_771_, 1);
v___y_724_ = v___y_760_;
v___y_725_ = v___x_770_;
v___y_726_ = v___y_755_;
v___y_727_ = v___y_761_;
v___y_728_ = v___y_756_;
v___y_729_ = v_a_769_;
v___y_730_ = v___y_762_;
v___y_731_ = v_a_775_;
v___y_732_ = v___y_767_;
v___y_733_ = v___y_759_;
v___y_734_ = v___y_758_;
v___y_735_ = v___y_765_;
v___y_736_ = v___y_763_;
v___y_737_ = v___y_766_;
goto v___jp_723_;
}
else
{
lean_object* v_a_776_; lean_object* v_inheritedTraceOptions_777_; lean_object* v___x_778_; lean_object* v___x_779_; uint8_t v___x_780_; 
v_a_776_ = lean_ctor_get(v___x_771_, 0);
lean_inc(v_a_776_);
lean_dec_ref_known(v___x_771_, 1);
v_inheritedTraceOptions_777_ = lean_ctor_get(v_toCold_772_, 11);
v___x_778_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__2));
v___x_779_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__5, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__5_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__5);
v___x_780_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_777_, v_options_773_, v___x_779_);
if (v___x_780_ == 0)
{
v___y_724_ = v___y_760_;
v___y_725_ = v___x_770_;
v___y_726_ = v___y_755_;
v___y_727_ = v___y_761_;
v___y_728_ = v___y_756_;
v___y_729_ = v_a_769_;
v___y_730_ = v___y_762_;
v___y_731_ = v_a_776_;
v___y_732_ = v___y_767_;
v___y_733_ = v___y_759_;
v___y_734_ = v___y_758_;
v___y_735_ = v___y_765_;
v___y_736_ = v___y_763_;
v___y_737_ = v___y_766_;
goto v___jp_723_;
}
else
{
lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; 
v___x_781_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__11, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__11_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__11);
v___x_782_ = l_Lean_Expr_fvarId_x21(v_major_582_);
v___x_783_ = l_Lean_MessageData_ofName(v___x_782_);
v___x_784_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_784_, 0, v___x_781_);
lean_ctor_set(v___x_784_, 1, v___x_783_);
v___x_785_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1(v___x_778_, v___x_784_, v___y_758_, v___y_765_, v___y_763_, v___y_766_);
if (lean_obj_tag(v___x_785_) == 0)
{
lean_dec_ref_known(v___x_785_, 1);
v___y_724_ = v___y_760_;
v___y_725_ = v___x_770_;
v___y_726_ = v___y_755_;
v___y_727_ = v___y_761_;
v___y_728_ = v___y_756_;
v___y_729_ = v_a_769_;
v___y_730_ = v___y_762_;
v___y_731_ = v_a_776_;
v___y_732_ = v___y_767_;
v___y_733_ = v___y_759_;
v___y_734_ = v___y_758_;
v___y_735_ = v___y_765_;
v___y_736_ = v___y_763_;
v___y_737_ = v___y_766_;
goto v___jp_723_;
}
else
{
lean_object* v_a_786_; lean_object* v___x_788_; uint8_t v_isShared_789_; uint8_t v_isSharedCheck_793_; 
lean_dec(v_a_776_);
lean_dec_ref(v___x_770_);
lean_dec(v_a_769_);
lean_dec_ref(v___y_767_);
lean_dec(v___y_762_);
lean_dec(v___y_760_);
lean_dec(v___y_759_);
lean_dec(v___y_756_);
lean_dec_ref(v_subgoals_592_);
lean_dec(v_minorIdx_588_);
lean_dec(v_pos_587_);
lean_dec(v_baseSubst_584_);
lean_dec_ref(v_major_582_);
lean_dec(v_mvarId_578_);
v_a_786_ = lean_ctor_get(v___x_785_, 0);
v_isSharedCheck_793_ = !lean_is_exclusive(v___x_785_);
if (v_isSharedCheck_793_ == 0)
{
v___x_788_ = v___x_785_;
v_isShared_789_ = v_isSharedCheck_793_;
goto v_resetjp_787_;
}
else
{
lean_inc(v_a_786_);
lean_dec(v___x_785_);
v___x_788_ = lean_box(0);
v_isShared_789_ = v_isSharedCheck_793_;
goto v_resetjp_787_;
}
v_resetjp_787_:
{
lean_object* v___x_791_; 
if (v_isShared_789_ == 0)
{
v___x_791_ = v___x_788_;
goto v_reusejp_790_;
}
else
{
lean_object* v_reuseFailAlloc_792_; 
v_reuseFailAlloc_792_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_792_, 0, v_a_786_);
v___x_791_ = v_reuseFailAlloc_792_;
goto v_reusejp_790_;
}
v_reusejp_790_:
{
return v___x_791_;
}
}
}
}
}
}
else
{
lean_object* v_a_794_; lean_object* v___x_796_; uint8_t v_isShared_797_; uint8_t v_isSharedCheck_801_; 
lean_dec_ref(v___x_770_);
lean_dec(v_a_769_);
lean_dec_ref(v___y_767_);
lean_dec(v___y_762_);
lean_dec(v___y_760_);
lean_dec(v___y_759_);
lean_dec(v___y_756_);
lean_dec_ref(v_subgoals_592_);
lean_dec(v_minorIdx_588_);
lean_dec(v_pos_587_);
lean_dec(v_baseSubst_584_);
lean_dec_ref(v_major_582_);
lean_dec(v_mvarId_578_);
v_a_794_ = lean_ctor_get(v___x_771_, 0);
v_isSharedCheck_801_ = !lean_is_exclusive(v___x_771_);
if (v_isSharedCheck_801_ == 0)
{
v___x_796_ = v___x_771_;
v_isShared_797_ = v_isSharedCheck_801_;
goto v_resetjp_795_;
}
else
{
lean_inc(v_a_794_);
lean_dec(v___x_771_);
v___x_796_ = lean_box(0);
v_isShared_797_ = v_isSharedCheck_801_;
goto v_resetjp_795_;
}
v_resetjp_795_:
{
lean_object* v___x_799_; 
if (v_isShared_797_ == 0)
{
v___x_799_ = v___x_796_;
goto v_reusejp_798_;
}
else
{
lean_object* v_reuseFailAlloc_800_; 
v_reuseFailAlloc_800_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_800_, 0, v_a_794_);
v___x_799_ = v_reuseFailAlloc_800_;
goto v_reusejp_798_;
}
v_reusejp_798_:
{
return v___x_799_;
}
}
}
}
else
{
lean_object* v_a_802_; lean_object* v___x_804_; uint8_t v_isShared_805_; uint8_t v_isSharedCheck_809_; 
lean_dec_ref(v___y_767_);
lean_dec(v___y_762_);
lean_dec(v___y_760_);
lean_dec(v___y_759_);
lean_dec(v___y_756_);
lean_dec(v_a_656_);
lean_dec_ref(v_subgoals_592_);
lean_dec_ref(v_recursor_589_);
lean_dec(v_minorIdx_588_);
lean_dec(v_pos_587_);
lean_dec(v_baseSubst_584_);
lean_dec_ref(v_major_582_);
lean_dec(v_mvarId_578_);
v_a_802_ = lean_ctor_get(v___x_768_, 0);
v_isSharedCheck_809_ = !lean_is_exclusive(v___x_768_);
if (v_isSharedCheck_809_ == 0)
{
v___x_804_ = v___x_768_;
v_isShared_805_ = v_isSharedCheck_809_;
goto v_resetjp_803_;
}
else
{
lean_inc(v_a_802_);
lean_dec(v___x_768_);
v___x_804_ = lean_box(0);
v_isShared_805_ = v_isSharedCheck_809_;
goto v_resetjp_803_;
}
v_resetjp_803_:
{
lean_object* v___x_807_; 
if (v_isShared_805_ == 0)
{
v___x_807_ = v___x_804_;
goto v_reusejp_806_;
}
else
{
lean_object* v_reuseFailAlloc_808_; 
v_reuseFailAlloc_808_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_808_, 0, v_a_802_);
v___x_807_ = v_reuseFailAlloc_808_;
goto v_reusejp_806_;
}
v_reusejp_806_:
{
return v___x_807_;
}
}
}
}
v___jp_810_:
{
lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; uint8_t v___x_826_; 
v___x_820_ = lean_nat_sub(v___y_813_, v_initialArity_585_);
lean_dec(v___y_813_);
v___x_821_ = lean_array_get_size(v_reverted_581_);
v___x_822_ = lean_array_get_size(v_indices_583_);
v___x_823_ = lean_nat_sub(v___x_821_, v___x_822_);
v___x_824_ = lean_nat_sub(v___x_823_, v___y_812_);
lean_dec(v___x_823_);
v___x_825_ = lean_array_get_size(v_givenNames_579_);
v___x_826_ = lean_nat_dec_lt(v_minorIdx_588_, v___x_825_);
if (v___x_826_ == 0)
{
lean_object* v___x_827_; lean_object* v___x_828_; 
v___x_827_ = lean_box(0);
v___x_828_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_828_, 0, v___x_827_);
lean_ctor_set_uint8(v___x_828_, sizeof(void*)*1, v___x_826_);
v___y_755_ = v___y_811_;
v___y_756_ = v___x_820_;
v___y_757_ = v___y_815_;
v___y_758_ = v___y_816_;
v___y_759_ = v___x_821_;
v___y_760_ = v___x_822_;
v___y_761_ = v___y_812_;
v___y_762_ = v___x_824_;
v___y_763_ = v___y_818_;
v___y_764_ = v___y_814_;
v___y_765_ = v___y_817_;
v___y_766_ = v___y_819_;
v___y_767_ = v___x_828_;
goto v___jp_754_;
}
else
{
lean_object* v___x_829_; 
v___x_829_ = lean_array_fget_borrowed(v_givenNames_579_, v_minorIdx_588_);
lean_inc(v___x_829_);
v___y_755_ = v___y_811_;
v___y_756_ = v___x_820_;
v___y_757_ = v___y_815_;
v___y_758_ = v___y_816_;
v___y_759_ = v___x_821_;
v___y_760_ = v___x_822_;
v___y_761_ = v___y_812_;
v___y_762_ = v___x_824_;
v___y_763_ = v___y_818_;
v___y_764_ = v___y_814_;
v___y_765_ = v___y_817_;
v___y_766_ = v___y_819_;
v___y_767_ = v___x_829_;
goto v___jp_754_;
}
}
v___jp_830_:
{
lean_object* v___x_839_; uint8_t v___x_840_; 
lean_inc_ref(v___y_835_);
v___x_839_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTargetArity(v___y_835_);
v___x_840_ = lean_nat_dec_lt(v___x_839_, v_initialArity_585_);
if (v___x_840_ == 0)
{
v___y_811_ = v___y_838_;
v___y_812_ = v___y_832_;
v___y_813_ = v___x_839_;
v___y_814_ = v___y_833_;
v___y_815_ = v___y_835_;
v___y_816_ = v___y_834_;
v___y_817_ = v___y_831_;
v___y_818_ = v___y_837_;
v___y_819_ = v___y_836_;
goto v___jp_810_;
}
else
{
lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; 
v___x_841_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__1));
lean_inc(v_mvarId_578_);
v___x_842_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_842_, 0, v_mvarId_578_);
v___x_843_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9);
v___x_844_ = l_Lean_Meta_throwTacticEx___redArg(v___x_841_, v___x_842_, v___x_843_, v___y_834_, v___y_831_, v___y_837_, v___y_836_);
if (lean_obj_tag(v___x_844_) == 0)
{
lean_dec_ref_known(v___x_844_, 1);
v___y_811_ = v___y_838_;
v___y_812_ = v___y_832_;
v___y_813_ = v___x_839_;
v___y_814_ = v___y_833_;
v___y_815_ = v___y_835_;
v___y_816_ = v___y_834_;
v___y_817_ = v___y_831_;
v___y_818_ = v___y_837_;
v___y_819_ = v___y_836_;
goto v___jp_810_;
}
else
{
lean_object* v_a_845_; lean_object* v___x_847_; uint8_t v_isShared_848_; uint8_t v_isSharedCheck_852_; 
lean_dec(v___x_839_);
lean_dec_ref(v___y_835_);
lean_dec(v___y_833_);
lean_dec(v_a_656_);
lean_dec_ref(v_subgoals_592_);
lean_dec_ref(v_recursor_589_);
lean_dec(v_minorIdx_588_);
lean_dec(v_pos_587_);
lean_dec(v_baseSubst_584_);
lean_dec_ref(v_major_582_);
lean_dec(v_mvarId_578_);
v_a_845_ = lean_ctor_get(v___x_844_, 0);
v_isSharedCheck_852_ = !lean_is_exclusive(v___x_844_);
if (v_isSharedCheck_852_ == 0)
{
v___x_847_ = v___x_844_;
v_isShared_848_ = v_isSharedCheck_852_;
goto v_resetjp_846_;
}
else
{
lean_inc(v_a_845_);
lean_dec(v___x_844_);
v___x_847_ = lean_box(0);
v_isShared_848_ = v_isSharedCheck_852_;
goto v_resetjp_846_;
}
v_resetjp_846_:
{
lean_object* v___x_850_; 
if (v_isShared_848_ == 0)
{
v___x_850_ = v___x_847_;
goto v_reusejp_849_;
}
else
{
lean_object* v_reuseFailAlloc_851_; 
v_reuseFailAlloc_851_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_851_, 0, v_a_845_);
v___x_850_ = v_reuseFailAlloc_851_;
goto v_reusejp_849_;
}
v_reusejp_849_:
{
return v___x_850_;
}
}
}
}
}
v___jp_853_:
{
uint8_t v___x_862_; 
v___x_862_ = l_Lean_BinderInfo_isInstImplicit(v___y_854_);
if (v___x_862_ == 0)
{
v___y_831_ = v___y_855_;
v___y_832_ = v___y_856_;
v___y_833_ = v___y_861_;
v___y_834_ = v___y_858_;
v___y_835_ = v___y_857_;
v___y_836_ = v___y_859_;
v___y_837_ = v___y_860_;
v___y_838_ = v___x_862_;
goto v___jp_830_;
}
else
{
lean_object* v___x_863_; lean_object* v___x_864_; uint8_t v___x_865_; 
v___x_863_ = lean_array_get_size(v_givenNames_579_);
v___x_864_ = lean_unsigned_to_nat(0u);
v___x_865_ = lean_nat_dec_eq(v___x_863_, v___x_864_);
if (v___x_865_ == 0)
{
v___y_831_ = v___y_855_;
v___y_832_ = v___y_856_;
v___y_833_ = v___y_861_;
v___y_834_ = v___y_858_;
v___y_835_ = v___y_857_;
v___y_836_ = v___y_859_;
v___y_837_ = v___y_860_;
v___y_838_ = v___x_865_;
goto v___jp_830_;
}
else
{
lean_object* v___x_866_; lean_object* v___x_867_; 
v___x_866_ = lean_box(0);
lean_inc_ref(v___y_857_);
v___x_867_ = l_Lean_Meta_synthInstance_x3f(v___y_857_, v___x_866_, v___y_858_, v___y_855_, v___y_860_, v___y_859_);
if (lean_obj_tag(v___x_867_) == 0)
{
lean_object* v_a_868_; 
v_a_868_ = lean_ctor_get(v___x_867_, 0);
lean_inc(v_a_868_);
lean_dec_ref_known(v___x_867_, 1);
if (lean_obj_tag(v_a_868_) == 0)
{
lean_object* v___x_869_; 
v___x_869_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_857_, v___y_861_, v___y_858_, v___y_855_, v___y_860_, v___y_859_);
if (lean_obj_tag(v___x_869_) == 0)
{
lean_object* v_a_870_; lean_object* v___x_871_; lean_object* v___x_872_; 
v_a_870_ = lean_ctor_get(v___x_869_, 0);
lean_inc_n(v_a_870_, 2);
lean_dec_ref_known(v___x_869_, 1);
v___x_871_ = l_Lean_Expr_app___override(v_recursor_589_, v_a_870_);
lean_inc(v_mvarId_578_);
v___x_872_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTypeBody(v_mvarId_578_, v_a_656_, v_a_870_, v___y_858_, v___y_855_, v___y_860_, v___y_859_);
if (lean_obj_tag(v___x_872_) == 0)
{
lean_object* v_a_873_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v___x_880_; 
v_a_873_ = lean_ctor_get(v___x_872_, 0);
lean_inc(v_a_873_);
lean_dec_ref_known(v___x_872_, 1);
v___x_874_ = lean_nat_add(v_pos_587_, v___y_856_);
lean_dec(v_pos_587_);
v___x_875_ = lean_nat_add(v_minorIdx_588_, v___y_856_);
lean_dec(v_minorIdx_588_);
v___x_876_ = l_Lean_Expr_mvarId_x21(v_a_870_);
lean_dec(v_a_870_);
v___x_877_ = ((lean_object*)(l_Lean_Meta_instInhabitedInductionSubgoal_default___closed__0));
v___x_878_ = lean_box(0);
v___x_879_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_879_, 0, v___x_876_);
lean_ctor_set(v___x_879_, 1, v___x_877_);
lean_ctor_set(v___x_879_, 2, v___x_878_);
v___x_880_ = lean_array_push(v_subgoals_592_, v___x_879_);
v_pos_587_ = v___x_874_;
v_minorIdx_588_ = v___x_875_;
v_recursor_589_ = v___x_871_;
v_recursorType_590_ = v_a_873_;
v_subgoals_592_ = v___x_880_;
v_a_593_ = v___y_858_;
v_a_594_ = v___y_855_;
v_a_595_ = v___y_860_;
v_a_596_ = v___y_859_;
goto _start;
}
else
{
lean_object* v_a_882_; lean_object* v___x_884_; uint8_t v_isShared_885_; uint8_t v_isSharedCheck_889_; 
lean_dec_ref(v___x_871_);
lean_dec(v_a_870_);
lean_dec_ref(v_subgoals_592_);
lean_dec(v_minorIdx_588_);
lean_dec(v_pos_587_);
lean_dec(v_baseSubst_584_);
lean_dec_ref(v_major_582_);
lean_dec(v_mvarId_578_);
v_a_882_ = lean_ctor_get(v___x_872_, 0);
v_isSharedCheck_889_ = !lean_is_exclusive(v___x_872_);
if (v_isSharedCheck_889_ == 0)
{
v___x_884_ = v___x_872_;
v_isShared_885_ = v_isSharedCheck_889_;
goto v_resetjp_883_;
}
else
{
lean_inc(v_a_882_);
lean_dec(v___x_872_);
v___x_884_ = lean_box(0);
v_isShared_885_ = v_isSharedCheck_889_;
goto v_resetjp_883_;
}
v_resetjp_883_:
{
lean_object* v___x_887_; 
if (v_isShared_885_ == 0)
{
v___x_887_ = v___x_884_;
goto v_reusejp_886_;
}
else
{
lean_object* v_reuseFailAlloc_888_; 
v_reuseFailAlloc_888_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_888_, 0, v_a_882_);
v___x_887_ = v_reuseFailAlloc_888_;
goto v_reusejp_886_;
}
v_reusejp_886_:
{
return v___x_887_;
}
}
}
}
else
{
lean_object* v_a_890_; lean_object* v___x_892_; uint8_t v_isShared_893_; uint8_t v_isSharedCheck_897_; 
lean_dec(v_a_656_);
lean_dec_ref(v_subgoals_592_);
lean_dec_ref(v_recursor_589_);
lean_dec(v_minorIdx_588_);
lean_dec(v_pos_587_);
lean_dec(v_baseSubst_584_);
lean_dec_ref(v_major_582_);
lean_dec(v_mvarId_578_);
v_a_890_ = lean_ctor_get(v___x_869_, 0);
v_isSharedCheck_897_ = !lean_is_exclusive(v___x_869_);
if (v_isSharedCheck_897_ == 0)
{
v___x_892_ = v___x_869_;
v_isShared_893_ = v_isSharedCheck_897_;
goto v_resetjp_891_;
}
else
{
lean_inc(v_a_890_);
lean_dec(v___x_869_);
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
else
{
lean_object* v_val_898_; lean_object* v___x_899_; lean_object* v___x_900_; 
lean_dec(v___y_861_);
lean_dec_ref(v___y_857_);
v_val_898_ = lean_ctor_get(v_a_868_, 0);
lean_inc_n(v_val_898_, 2);
lean_dec_ref_known(v_a_868_, 1);
v___x_899_ = l_Lean_Expr_app___override(v_recursor_589_, v_val_898_);
lean_inc(v_mvarId_578_);
v___x_900_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTypeBody(v_mvarId_578_, v_a_656_, v_val_898_, v___y_858_, v___y_855_, v___y_860_, v___y_859_);
lean_dec(v_val_898_);
if (lean_obj_tag(v___x_900_) == 0)
{
lean_object* v_a_901_; lean_object* v___x_902_; lean_object* v___x_903_; 
v_a_901_ = lean_ctor_get(v___x_900_, 0);
lean_inc(v_a_901_);
lean_dec_ref_known(v___x_900_, 1);
v___x_902_ = lean_nat_add(v_pos_587_, v___y_856_);
lean_dec(v_pos_587_);
v___x_903_ = lean_nat_add(v_minorIdx_588_, v___y_856_);
lean_dec(v_minorIdx_588_);
v_pos_587_ = v___x_902_;
v_minorIdx_588_ = v___x_903_;
v_recursor_589_ = v___x_899_;
v_recursorType_590_ = v_a_901_;
v_a_593_ = v___y_858_;
v_a_594_ = v___y_855_;
v_a_595_ = v___y_860_;
v_a_596_ = v___y_859_;
goto _start;
}
else
{
lean_object* v_a_905_; lean_object* v___x_907_; uint8_t v_isShared_908_; uint8_t v_isSharedCheck_912_; 
lean_dec_ref(v___x_899_);
lean_dec_ref(v_subgoals_592_);
lean_dec(v_minorIdx_588_);
lean_dec(v_pos_587_);
lean_dec(v_baseSubst_584_);
lean_dec_ref(v_major_582_);
lean_dec(v_mvarId_578_);
v_a_905_ = lean_ctor_get(v___x_900_, 0);
v_isSharedCheck_912_ = !lean_is_exclusive(v___x_900_);
if (v_isSharedCheck_912_ == 0)
{
v___x_907_ = v___x_900_;
v_isShared_908_ = v_isSharedCheck_912_;
goto v_resetjp_906_;
}
else
{
lean_inc(v_a_905_);
lean_dec(v___x_900_);
v___x_907_ = lean_box(0);
v_isShared_908_ = v_isSharedCheck_912_;
goto v_resetjp_906_;
}
v_resetjp_906_:
{
lean_object* v___x_910_; 
if (v_isShared_908_ == 0)
{
v___x_910_ = v___x_907_;
goto v_reusejp_909_;
}
else
{
lean_object* v_reuseFailAlloc_911_; 
v_reuseFailAlloc_911_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_911_, 0, v_a_905_);
v___x_910_ = v_reuseFailAlloc_911_;
goto v_reusejp_909_;
}
v_reusejp_909_:
{
return v___x_910_;
}
}
}
}
}
else
{
lean_object* v_a_913_; lean_object* v___x_915_; uint8_t v_isShared_916_; uint8_t v_isSharedCheck_920_; 
lean_dec(v___y_861_);
lean_dec_ref(v___y_857_);
lean_dec(v_a_656_);
lean_dec_ref(v_subgoals_592_);
lean_dec_ref(v_recursor_589_);
lean_dec(v_minorIdx_588_);
lean_dec(v_pos_587_);
lean_dec(v_baseSubst_584_);
lean_dec_ref(v_major_582_);
lean_dec(v_mvarId_578_);
v_a_913_ = lean_ctor_get(v___x_867_, 0);
v_isSharedCheck_920_ = !lean_is_exclusive(v___x_867_);
if (v_isSharedCheck_920_ == 0)
{
v___x_915_ = v___x_867_;
v_isShared_916_ = v_isSharedCheck_920_;
goto v_resetjp_914_;
}
else
{
lean_inc(v_a_913_);
lean_dec(v___x_867_);
v___x_915_ = lean_box(0);
v_isShared_916_ = v_isSharedCheck_920_;
goto v_resetjp_914_;
}
v_resetjp_914_:
{
lean_object* v___x_918_; 
if (v_isShared_916_ == 0)
{
v___x_918_ = v___x_915_;
goto v_reusejp_917_;
}
else
{
lean_object* v_reuseFailAlloc_919_; 
v_reuseFailAlloc_919_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_919_, 0, v_a_913_);
v___x_918_ = v_reuseFailAlloc_919_;
goto v_reusejp_917_;
}
v_reusejp_917_:
{
return v___x_918_;
}
}
}
}
}
}
}
v___jp_657_:
{
if (v_consumedMajor_591_ == 0)
{
lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; 
v___x_658_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__1));
lean_inc(v_mvarId_578_);
v___x_659_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_659_, 0, v_mvarId_578_);
v___x_660_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9);
v___x_661_ = l_Lean_Meta_throwTacticEx___redArg(v___x_658_, v___x_659_, v___x_660_, v_a_593_, v_a_594_, v_a_595_, v_a_596_);
if (lean_obj_tag(v___x_661_) == 0)
{
lean_dec_ref_known(v___x_661_, 1);
v___y_599_ = v_a_593_;
v___y_600_ = v_a_594_;
v___y_601_ = v_a_595_;
v___y_602_ = v_a_596_;
goto v___jp_598_;
}
else
{
lean_object* v_a_662_; lean_object* v___x_664_; uint8_t v_isShared_665_; uint8_t v_isSharedCheck_669_; 
lean_dec_ref(v_subgoals_592_);
lean_dec_ref(v_recursor_589_);
lean_dec(v_mvarId_578_);
v_a_662_ = lean_ctor_get(v___x_661_, 0);
v_isSharedCheck_669_ = !lean_is_exclusive(v___x_661_);
if (v_isSharedCheck_669_ == 0)
{
v___x_664_ = v___x_661_;
v_isShared_665_ = v_isSharedCheck_669_;
goto v_resetjp_663_;
}
else
{
lean_inc(v_a_662_);
lean_dec(v___x_661_);
v___x_664_ = lean_box(0);
v_isShared_665_ = v_isSharedCheck_669_;
goto v_resetjp_663_;
}
v_resetjp_663_:
{
lean_object* v___x_667_; 
if (v_isShared_665_ == 0)
{
v___x_667_ = v___x_664_;
goto v_reusejp_666_;
}
else
{
lean_object* v_reuseFailAlloc_668_; 
v_reuseFailAlloc_668_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_668_, 0, v_a_662_);
v___x_667_ = v_reuseFailAlloc_668_;
goto v_reusejp_666_;
}
v_reusejp_666_:
{
return v___x_667_;
}
}
}
}
else
{
v___y_599_ = v_a_593_;
v___y_600_ = v_a_594_;
v___y_601_ = v_a_595_;
v___y_602_ = v_a_596_;
goto v___jp_598_;
}
}
}
else
{
lean_object* v_a_997_; lean_object* v___x_999_; uint8_t v_isShared_1000_; uint8_t v_isSharedCheck_1004_; 
lean_dec_ref(v_subgoals_592_);
lean_dec_ref(v_recursor_589_);
lean_dec(v_minorIdx_588_);
lean_dec(v_pos_587_);
lean_dec(v_baseSubst_584_);
lean_dec_ref(v_major_582_);
lean_dec(v_mvarId_578_);
v_a_997_ = lean_ctor_get(v___x_655_, 0);
v_isSharedCheck_1004_ = !lean_is_exclusive(v___x_655_);
if (v_isSharedCheck_1004_ == 0)
{
v___x_999_ = v___x_655_;
v_isShared_1000_ = v_isSharedCheck_1004_;
goto v_resetjp_998_;
}
else
{
lean_inc(v_a_997_);
lean_dec(v___x_655_);
v___x_999_ = lean_box(0);
v_isShared_1000_ = v_isSharedCheck_1004_;
goto v_resetjp_998_;
}
v_resetjp_998_:
{
lean_object* v___x_1002_; 
if (v_isShared_1000_ == 0)
{
v___x_1002_ = v___x_999_;
goto v_reusejp_1001_;
}
else
{
lean_object* v_reuseFailAlloc_1003_; 
v_reuseFailAlloc_1003_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1003_, 0, v_a_997_);
v___x_1002_ = v_reuseFailAlloc_1003_;
goto v_reusejp_1001_;
}
v_reusejp_1001_:
{
return v___x_1002_;
}
}
}
v___jp_598_:
{
lean_object* v___x_603_; 
v___x_603_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0___redArg(v_mvarId_578_, v_recursor_589_, v___y_600_);
if (lean_obj_tag(v___x_603_) == 0)
{
lean_object* v___x_605_; uint8_t v_isShared_606_; uint8_t v_isSharedCheck_645_; 
v_isSharedCheck_645_ = !lean_is_exclusive(v___x_603_);
if (v_isSharedCheck_645_ == 0)
{
lean_object* v_unused_646_; 
v_unused_646_ = lean_ctor_get(v___x_603_, 0);
lean_dec(v_unused_646_);
v___x_605_ = v___x_603_;
v_isShared_606_ = v_isSharedCheck_645_;
goto v_resetjp_604_;
}
else
{
lean_dec(v___x_603_);
v___x_605_ = lean_box(0);
v_isShared_606_ = v_isSharedCheck_645_;
goto v_resetjp_604_;
}
v_resetjp_604_:
{
lean_object* v_toCold_607_; lean_object* v_options_608_; uint8_t v_hasTrace_609_; 
v_toCold_607_ = lean_ctor_get(v___y_601_, 0);
v_options_608_ = lean_ctor_get(v_toCold_607_, 2);
v_hasTrace_609_ = lean_ctor_get_uint8(v_options_608_, sizeof(void*)*1);
if (v_hasTrace_609_ == 0)
{
lean_object* v___x_611_; 
if (v_isShared_606_ == 0)
{
lean_ctor_set(v___x_605_, 0, v_subgoals_592_);
v___x_611_ = v___x_605_;
goto v_reusejp_610_;
}
else
{
lean_object* v_reuseFailAlloc_612_; 
v_reuseFailAlloc_612_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_612_, 0, v_subgoals_592_);
v___x_611_ = v_reuseFailAlloc_612_;
goto v_reusejp_610_;
}
v_reusejp_610_:
{
return v___x_611_;
}
}
else
{
lean_object* v_inheritedTraceOptions_613_; lean_object* v___x_614_; lean_object* v___x_615_; uint8_t v___x_616_; 
v_inheritedTraceOptions_613_ = lean_ctor_get(v_toCold_607_, 11);
v___x_614_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__2));
v___x_615_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__5, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__5_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__5);
v___x_616_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_613_, v_options_608_, v___x_615_);
if (v___x_616_ == 0)
{
lean_object* v___x_618_; 
if (v_isShared_606_ == 0)
{
lean_ctor_set(v___x_605_, 0, v_subgoals_592_);
v___x_618_ = v___x_605_;
goto v_reusejp_617_;
}
else
{
lean_object* v_reuseFailAlloc_619_; 
v_reuseFailAlloc_619_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_619_, 0, v_subgoals_592_);
v___x_618_ = v_reuseFailAlloc_619_;
goto v_reusejp_617_;
}
v_reusejp_617_:
{
return v___x_618_;
}
}
else
{
lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; 
lean_del_object(v___x_605_);
v___x_620_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__7, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__7_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__7);
v___x_621_ = lean_array_get_size(v_subgoals_592_);
v___x_622_ = l_Nat_reprFast(v___x_621_);
v___x_623_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_623_, 0, v___x_622_);
v___x_624_ = l_Lean_MessageData_ofFormat(v___x_623_);
v___x_625_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_625_, 0, v___x_620_);
lean_ctor_set(v___x_625_, 1, v___x_624_);
v___x_626_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__9, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__9_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__9);
v___x_627_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_627_, 0, v___x_625_);
lean_ctor_set(v___x_627_, 1, v___x_626_);
v___x_628_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1(v___x_614_, v___x_627_, v___y_599_, v___y_600_, v___y_601_, v___y_602_);
if (lean_obj_tag(v___x_628_) == 0)
{
lean_object* v___x_630_; uint8_t v_isShared_631_; uint8_t v_isSharedCheck_635_; 
v_isSharedCheck_635_ = !lean_is_exclusive(v___x_628_);
if (v_isSharedCheck_635_ == 0)
{
lean_object* v_unused_636_; 
v_unused_636_ = lean_ctor_get(v___x_628_, 0);
lean_dec(v_unused_636_);
v___x_630_ = v___x_628_;
v_isShared_631_ = v_isSharedCheck_635_;
goto v_resetjp_629_;
}
else
{
lean_dec(v___x_628_);
v___x_630_ = lean_box(0);
v_isShared_631_ = v_isSharedCheck_635_;
goto v_resetjp_629_;
}
v_resetjp_629_:
{
lean_object* v___x_633_; 
if (v_isShared_631_ == 0)
{
lean_ctor_set(v___x_630_, 0, v_subgoals_592_);
v___x_633_ = v___x_630_;
goto v_reusejp_632_;
}
else
{
lean_object* v_reuseFailAlloc_634_; 
v_reuseFailAlloc_634_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_634_, 0, v_subgoals_592_);
v___x_633_ = v_reuseFailAlloc_634_;
goto v_reusejp_632_;
}
v_reusejp_632_:
{
return v___x_633_;
}
}
}
else
{
lean_object* v_a_637_; lean_object* v___x_639_; uint8_t v_isShared_640_; uint8_t v_isSharedCheck_644_; 
lean_dec_ref(v_subgoals_592_);
v_a_637_ = lean_ctor_get(v___x_628_, 0);
v_isSharedCheck_644_ = !lean_is_exclusive(v___x_628_);
if (v_isSharedCheck_644_ == 0)
{
v___x_639_ = v___x_628_;
v_isShared_640_ = v_isSharedCheck_644_;
goto v_resetjp_638_;
}
else
{
lean_inc(v_a_637_);
lean_dec(v___x_628_);
v___x_639_ = lean_box(0);
v_isShared_640_ = v_isSharedCheck_644_;
goto v_resetjp_638_;
}
v_resetjp_638_:
{
lean_object* v___x_642_; 
if (v_isShared_640_ == 0)
{
v___x_642_ = v___x_639_;
goto v_reusejp_641_;
}
else
{
lean_object* v_reuseFailAlloc_643_; 
v_reuseFailAlloc_643_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_643_, 0, v_a_637_);
v___x_642_ = v_reuseFailAlloc_643_;
goto v_reusejp_641_;
}
v_reusejp_641_:
{
return v___x_642_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_647_; lean_object* v___x_649_; uint8_t v_isShared_650_; uint8_t v_isSharedCheck_654_; 
lean_dec_ref(v_subgoals_592_);
v_a_647_ = lean_ctor_get(v___x_603_, 0);
v_isSharedCheck_654_ = !lean_is_exclusive(v___x_603_);
if (v_isSharedCheck_654_ == 0)
{
v___x_649_ = v___x_603_;
v_isShared_650_ = v_isSharedCheck_654_;
goto v_resetjp_648_;
}
else
{
lean_inc(v_a_647_);
lean_dec(v___x_603_);
v___x_649_ = lean_box(0);
v_isShared_650_ = v_isSharedCheck_654_;
goto v_resetjp_648_;
}
v_resetjp_648_:
{
lean_object* v___x_652_; 
if (v_isShared_650_ == 0)
{
v___x_652_ = v___x_649_;
goto v_reusejp_651_;
}
else
{
lean_object* v_reuseFailAlloc_653_; 
v_reuseFailAlloc_653_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_653_, 0, v_a_647_);
v___x_652_ = v_reuseFailAlloc_653_;
goto v_reusejp_651_;
}
v_reusejp_651_:
{
return v___x_652_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___boxed(lean_object** _args){
lean_object* v_mvarId_1005_ = _args[0];
lean_object* v_givenNames_1006_ = _args[1];
lean_object* v_recursorInfo_1007_ = _args[2];
lean_object* v_reverted_1008_ = _args[3];
lean_object* v_major_1009_ = _args[4];
lean_object* v_indices_1010_ = _args[5];
lean_object* v_baseSubst_1011_ = _args[6];
lean_object* v_initialArity_1012_ = _args[7];
lean_object* v_numMinors_1013_ = _args[8];
lean_object* v_pos_1014_ = _args[9];
lean_object* v_minorIdx_1015_ = _args[10];
lean_object* v_recursor_1016_ = _args[11];
lean_object* v_recursorType_1017_ = _args[12];
lean_object* v_consumedMajor_1018_ = _args[13];
lean_object* v_subgoals_1019_ = _args[14];
lean_object* v_a_1020_ = _args[15];
lean_object* v_a_1021_ = _args[16];
lean_object* v_a_1022_ = _args[17];
lean_object* v_a_1023_ = _args[18];
lean_object* v_a_1024_ = _args[19];
_start:
{
uint8_t v_consumedMajor_boxed_1025_; lean_object* v_res_1026_; 
v_consumedMajor_boxed_1025_ = lean_unbox(v_consumedMajor_1018_);
v_res_1026_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop(v_mvarId_1005_, v_givenNames_1006_, v_recursorInfo_1007_, v_reverted_1008_, v_major_1009_, v_indices_1010_, v_baseSubst_1011_, v_initialArity_1012_, v_numMinors_1013_, v_pos_1014_, v_minorIdx_1015_, v_recursor_1016_, v_recursorType_1017_, v_consumedMajor_boxed_1025_, v_subgoals_1019_, v_a_1020_, v_a_1021_, v_a_1022_, v_a_1023_);
lean_dec(v_a_1023_);
lean_dec_ref(v_a_1022_);
lean_dec(v_a_1021_);
lean_dec_ref(v_a_1020_);
lean_dec(v_numMinors_1013_);
lean_dec(v_initialArity_1012_);
lean_dec_ref(v_indices_1010_);
lean_dec_ref(v_reverted_1008_);
lean_dec_ref(v_recursorInfo_1007_);
lean_dec_ref(v_givenNames_1006_);
return v_res_1026_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0(lean_object* v_mvarId_1027_, lean_object* v_val_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_){
_start:
{
lean_object* v___x_1034_; 
v___x_1034_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0___redArg(v_mvarId_1027_, v_val_1028_, v___y_1030_);
return v___x_1034_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0___boxed(lean_object* v_mvarId_1035_, lean_object* v_val_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_){
_start:
{
lean_object* v_res_1042_; 
v_res_1042_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0(v_mvarId_1035_, v_val_1036_, v___y_1037_, v___y_1038_, v___y_1039_, v___y_1040_);
lean_dec(v___y_1040_);
lean_dec_ref(v___y_1039_);
lean_dec(v___y_1038_);
lean_dec_ref(v___y_1037_);
return v_res_1042_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__2(lean_object* v___x_1043_, lean_object* v_reverted_1044_, lean_object* v_fst_1045_, lean_object* v_n_1046_, lean_object* v_j_1047_, lean_object* v_a_1048_, lean_object* v_a_1049_){
_start:
{
lean_object* v___x_1050_; 
v___x_1050_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__2___redArg(v___x_1043_, v_reverted_1044_, v_fst_1045_, v_n_1046_, v_j_1047_, v_a_1049_);
return v___x_1050_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__2___boxed(lean_object* v___x_1051_, lean_object* v_reverted_1052_, lean_object* v_fst_1053_, lean_object* v_n_1054_, lean_object* v_j_1055_, lean_object* v_a_1056_, lean_object* v_a_1057_){
_start:
{
lean_object* v_res_1058_; 
v_res_1058_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__2(v___x_1051_, v_reverted_1052_, v_fst_1053_, v_n_1054_, v_j_1055_, v_a_1056_, v_a_1057_);
lean_dec(v_n_1054_);
lean_dec_ref(v_fst_1053_);
lean_dec_ref(v_reverted_1052_);
lean_dec(v___x_1051_);
return v_res_1058_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0(lean_object* v_00_u03b2_1059_, lean_object* v_x_1060_, lean_object* v_x_1061_, lean_object* v_x_1062_){
_start:
{
lean_object* v___x_1063_; 
v___x_1063_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0___redArg(v_x_1060_, v_x_1061_, v_x_1062_);
return v___x_1063_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1064_, lean_object* v_x_1065_, size_t v_x_1066_, size_t v_x_1067_, lean_object* v_x_1068_, lean_object* v_x_1069_){
_start:
{
lean_object* v___x_1070_; 
v___x_1070_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___redArg(v_x_1065_, v_x_1066_, v_x_1067_, v_x_1068_, v_x_1069_);
return v___x_1070_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1071_, lean_object* v_x_1072_, lean_object* v_x_1073_, lean_object* v_x_1074_, lean_object* v_x_1075_, lean_object* v_x_1076_){
_start:
{
size_t v_x_9596__boxed_1077_; size_t v_x_9597__boxed_1078_; lean_object* v_res_1079_; 
v_x_9596__boxed_1077_ = lean_unbox_usize(v_x_1073_);
lean_dec(v_x_1073_);
v_x_9597__boxed_1078_ = lean_unbox_usize(v_x_1074_);
lean_dec(v_x_1074_);
v_res_1079_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2(v_00_u03b2_1071_, v_x_1072_, v_x_9596__boxed_1077_, v_x_9597__boxed_1078_, v_x_1075_, v_x_1076_);
return v_res_1079_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__8(lean_object* v_00_u03b2_1080_, lean_object* v_n_1081_, lean_object* v_k_1082_, lean_object* v_v_1083_){
_start:
{
lean_object* v___x_1084_; 
v___x_1084_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__8___redArg(v_n_1081_, v_k_1082_, v_v_1083_);
return v___x_1084_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__9(lean_object* v_00_u03b2_1085_, size_t v_depth_1086_, lean_object* v_keys_1087_, lean_object* v_vals_1088_, lean_object* v_heq_1089_, lean_object* v_i_1090_, lean_object* v_entries_1091_){
_start:
{
lean_object* v___x_1092_; 
v___x_1092_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__9___redArg(v_depth_1086_, v_keys_1087_, v_vals_1088_, v_i_1090_, v_entries_1091_);
return v___x_1092_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__9___boxed(lean_object* v_00_u03b2_1093_, lean_object* v_depth_1094_, lean_object* v_keys_1095_, lean_object* v_vals_1096_, lean_object* v_heq_1097_, lean_object* v_i_1098_, lean_object* v_entries_1099_){
_start:
{
size_t v_depth_boxed_1100_; lean_object* v_res_1101_; 
v_depth_boxed_1100_ = lean_unbox_usize(v_depth_1094_);
lean_dec(v_depth_1094_);
v_res_1101_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__9(v_00_u03b2_1093_, v_depth_boxed_1100_, v_keys_1095_, v_vals_1096_, v_heq_1097_, v_i_1098_, v_entries_1099_);
lean_dec_ref(v_vals_1096_);
lean_dec_ref(v_keys_1095_);
return v_res_1101_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__8_spec__9(lean_object* v_00_u03b2_1102_, lean_object* v_x_1103_, lean_object* v_x_1104_, lean_object* v_x_1105_, lean_object* v_x_1106_){
_start:
{
lean_object* v___x_1107_; 
v___x_1107_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__0_spec__0_spec__2_spec__8_spec__9___redArg(v_x_1103_, v_x_1104_, v_x_1105_, v_x_1106_);
return v___x_1107_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize(lean_object* v_mvarId_1110_, lean_object* v_givenNames_1111_, lean_object* v_recursorInfo_1112_, lean_object* v_reverted_1113_, lean_object* v_major_1114_, lean_object* v_indices_1115_, lean_object* v_baseSubst_1116_, lean_object* v_recursor_1117_, lean_object* v_a_1118_, lean_object* v_a_1119_, lean_object* v_a_1120_, lean_object* v_a_1121_){
_start:
{
lean_object* v___x_1123_; 
lean_inc(v_mvarId_1110_);
v___x_1123_ = l_Lean_MVarId_getType(v_mvarId_1110_, v_a_1118_, v_a_1119_, v_a_1120_, v_a_1121_);
if (lean_obj_tag(v___x_1123_) == 0)
{
lean_object* v_a_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; 
v_a_1124_ = lean_ctor_get(v___x_1123_, 0);
lean_inc(v_a_1124_);
lean_dec_ref_known(v___x_1123_, 1);
v___x_1125_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_getTargetArity(v_a_1124_);
lean_inc(v_a_1121_);
lean_inc_ref(v_a_1120_);
lean_inc(v_a_1119_);
lean_inc_ref(v_a_1118_);
lean_inc_ref(v_recursor_1117_);
v___x_1126_ = lean_infer_type(v_recursor_1117_, v_a_1118_, v_a_1119_, v_a_1120_, v_a_1121_);
if (lean_obj_tag(v___x_1126_) == 0)
{
lean_object* v_a_1127_; lean_object* v_paramsPos_1128_; lean_object* v_produceMotive_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; uint8_t v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; 
v_a_1127_ = lean_ctor_get(v___x_1126_, 0);
lean_inc(v_a_1127_);
lean_dec_ref_known(v___x_1126_, 1);
v_paramsPos_1128_ = lean_ctor_get(v_recursorInfo_1112_, 5);
v_produceMotive_1129_ = lean_ctor_get(v_recursorInfo_1112_, 7);
v___x_1130_ = l_List_lengthTR___redArg(v_produceMotive_1129_);
v___x_1131_ = l_List_lengthTR___redArg(v_paramsPos_1128_);
v___x_1132_ = lean_unsigned_to_nat(1u);
v___x_1133_ = lean_nat_add(v___x_1131_, v___x_1132_);
lean_dec(v___x_1131_);
v___x_1134_ = lean_unsigned_to_nat(0u);
v___x_1135_ = 0;
v___x_1136_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize___closed__0));
v___x_1137_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop(v_mvarId_1110_, v_givenNames_1111_, v_recursorInfo_1112_, v_reverted_1113_, v_major_1114_, v_indices_1115_, v_baseSubst_1116_, v___x_1125_, v___x_1130_, v___x_1133_, v___x_1134_, v_recursor_1117_, v_a_1127_, v___x_1135_, v___x_1136_, v_a_1118_, v_a_1119_, v_a_1120_, v_a_1121_);
lean_dec(v___x_1130_);
lean_dec(v___x_1125_);
return v___x_1137_;
}
else
{
lean_object* v_a_1138_; lean_object* v___x_1140_; uint8_t v_isShared_1141_; uint8_t v_isSharedCheck_1145_; 
lean_dec(v___x_1125_);
lean_dec_ref(v_recursor_1117_);
lean_dec(v_baseSubst_1116_);
lean_dec_ref(v_major_1114_);
lean_dec(v_mvarId_1110_);
v_a_1138_ = lean_ctor_get(v___x_1126_, 0);
v_isSharedCheck_1145_ = !lean_is_exclusive(v___x_1126_);
if (v_isSharedCheck_1145_ == 0)
{
v___x_1140_ = v___x_1126_;
v_isShared_1141_ = v_isSharedCheck_1145_;
goto v_resetjp_1139_;
}
else
{
lean_inc(v_a_1138_);
lean_dec(v___x_1126_);
v___x_1140_ = lean_box(0);
v_isShared_1141_ = v_isSharedCheck_1145_;
goto v_resetjp_1139_;
}
v_resetjp_1139_:
{
lean_object* v___x_1143_; 
if (v_isShared_1141_ == 0)
{
v___x_1143_ = v___x_1140_;
goto v_reusejp_1142_;
}
else
{
lean_object* v_reuseFailAlloc_1144_; 
v_reuseFailAlloc_1144_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1144_, 0, v_a_1138_);
v___x_1143_ = v_reuseFailAlloc_1144_;
goto v_reusejp_1142_;
}
v_reusejp_1142_:
{
return v___x_1143_;
}
}
}
}
else
{
lean_object* v_a_1146_; lean_object* v___x_1148_; uint8_t v_isShared_1149_; uint8_t v_isSharedCheck_1153_; 
lean_dec_ref(v_recursor_1117_);
lean_dec(v_baseSubst_1116_);
lean_dec_ref(v_major_1114_);
lean_dec(v_mvarId_1110_);
v_a_1146_ = lean_ctor_get(v___x_1123_, 0);
v_isSharedCheck_1153_ = !lean_is_exclusive(v___x_1123_);
if (v_isSharedCheck_1153_ == 0)
{
v___x_1148_ = v___x_1123_;
v_isShared_1149_ = v_isSharedCheck_1153_;
goto v_resetjp_1147_;
}
else
{
lean_inc(v_a_1146_);
lean_dec(v___x_1123_);
v___x_1148_ = lean_box(0);
v_isShared_1149_ = v_isSharedCheck_1153_;
goto v_resetjp_1147_;
}
v_resetjp_1147_:
{
lean_object* v___x_1151_; 
if (v_isShared_1149_ == 0)
{
v___x_1151_ = v___x_1148_;
goto v_reusejp_1150_;
}
else
{
lean_object* v_reuseFailAlloc_1152_; 
v_reuseFailAlloc_1152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1152_, 0, v_a_1146_);
v___x_1151_ = v_reuseFailAlloc_1152_;
goto v_reusejp_1150_;
}
v_reusejp_1150_:
{
return v___x_1151_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize___boxed(lean_object* v_mvarId_1154_, lean_object* v_givenNames_1155_, lean_object* v_recursorInfo_1156_, lean_object* v_reverted_1157_, lean_object* v_major_1158_, lean_object* v_indices_1159_, lean_object* v_baseSubst_1160_, lean_object* v_recursor_1161_, lean_object* v_a_1162_, lean_object* v_a_1163_, lean_object* v_a_1164_, lean_object* v_a_1165_, lean_object* v_a_1166_){
_start:
{
lean_object* v_res_1167_; 
v_res_1167_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize(v_mvarId_1154_, v_givenNames_1155_, v_recursorInfo_1156_, v_reverted_1157_, v_major_1158_, v_indices_1159_, v_baseSubst_1160_, v_recursor_1161_, v_a_1162_, v_a_1163_, v_a_1164_, v_a_1165_);
lean_dec(v_a_1165_);
lean_dec_ref(v_a_1164_);
lean_dec(v_a_1163_);
lean_dec_ref(v_a_1162_);
lean_dec_ref(v_indices_1159_);
lean_dec_ref(v_reverted_1157_);
lean_dec_ref(v_recursorInfo_1156_);
lean_dec_ref(v_givenNames_1155_);
return v_res_1167_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg___closed__1(void){
_start:
{
lean_object* v___x_1169_; lean_object* v___x_1170_; 
v___x_1169_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg___closed__0));
v___x_1170_ = l_Lean_stringToMessageData(v___x_1169_);
return v___x_1170_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg(lean_object* v_tacticName_1171_, lean_object* v_mvarId_1172_, lean_object* v_majorType_1173_, lean_object* v_a_1174_, lean_object* v_a_1175_, lean_object* v_a_1176_, lean_object* v_a_1177_){
_start:
{
lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; 
v___x_1179_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1179_, 0, v_mvarId_1172_);
v___x_1180_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg___closed__1, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg___closed__1);
v___x_1181_ = l_Lean_indentExpr(v_majorType_1173_);
v___x_1182_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1182_, 0, v___x_1180_);
lean_ctor_set(v___x_1182_, 1, v___x_1181_);
v___x_1183_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1183_, 0, v___x_1182_);
v___x_1184_ = l_Lean_Meta_throwTacticEx___redArg(v_tacticName_1171_, v___x_1179_, v___x_1183_, v_a_1174_, v_a_1175_, v_a_1176_, v_a_1177_);
lean_dec_ref_known(v___x_1183_, 1);
return v___x_1184_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg___boxed(lean_object* v_tacticName_1185_, lean_object* v_mvarId_1186_, lean_object* v_majorType_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_){
_start:
{
lean_object* v_res_1193_; 
v_res_1193_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg(v_tacticName_1185_, v_mvarId_1186_, v_majorType_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_);
lean_dec(v_a_1191_);
lean_dec_ref(v_a_1190_);
lean_dec(v_a_1189_);
lean_dec_ref(v_a_1188_);
return v_res_1193_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType(lean_object* v_00_u03b1_1194_, lean_object* v_tacticName_1195_, lean_object* v_mvarId_1196_, lean_object* v_majorType_1197_, lean_object* v_a_1198_, lean_object* v_a_1199_, lean_object* v_a_1200_, lean_object* v_a_1201_){
_start:
{
lean_object* v___x_1203_; 
v___x_1203_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg(v_tacticName_1195_, v_mvarId_1196_, v_majorType_1197_, v_a_1198_, v_a_1199_, v_a_1200_, v_a_1201_);
return v___x_1203_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___boxed(lean_object* v_00_u03b1_1204_, lean_object* v_tacticName_1205_, lean_object* v_mvarId_1206_, lean_object* v_majorType_1207_, lean_object* v_a_1208_, lean_object* v_a_1209_, lean_object* v_a_1210_, lean_object* v_a_1211_, lean_object* v_a_1212_){
_start:
{
lean_object* v_res_1213_; 
v_res_1213_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType(v_00_u03b1_1204_, v_tacticName_1205_, v_mvarId_1206_, v_majorType_1207_, v_a_1208_, v_a_1209_, v_a_1210_, v_a_1211_);
lean_dec(v_a_1211_);
lean_dec_ref(v_a_1210_);
lean_dec(v_a_1209_);
lean_dec_ref(v_a_1208_);
return v_res_1213_;
}
}
LEAN_EXPORT uint8_t l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___lam__0(lean_object* v_fvarId_1214_, lean_object* v_x_1215_){
_start:
{
uint8_t v___x_1216_; 
v___x_1216_ = l_Lean_instBEqFVarId_beq(v_fvarId_1214_, v_x_1215_);
return v___x_1216_;
}
}
LEAN_EXPORT lean_object* l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___lam__0___boxed(lean_object* v_fvarId_1217_, lean_object* v_x_1218_){
_start:
{
uint8_t v_res_1219_; lean_object* v_r_1220_; 
v_res_1219_ = l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___lam__0(v_fvarId_1217_, v_x_1218_);
lean_dec(v_x_1218_);
lean_dec(v_fvarId_1217_);
v_r_1220_ = lean_box(v_res_1219_);
return v_r_1220_;
}
}
LEAN_EXPORT uint8_t l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___lam__1(lean_object* v_x_1221_){
_start:
{
uint8_t v___x_1222_; 
v___x_1222_ = 0;
return v___x_1222_;
}
}
LEAN_EXPORT lean_object* l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___lam__1___boxed(lean_object* v_x_1223_){
_start:
{
uint8_t v_res_1224_; lean_object* v_r_1225_; 
v_res_1224_ = l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___lam__1(v_x_1223_);
lean_dec(v_x_1223_);
v_r_1225_ = lean_box(v_res_1224_);
return v_r_1225_;
}
}
static lean_object* _init_l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; 
v___x_1227_ = lean_box(0);
v___x_1228_ = lean_unsigned_to_nat(16u);
v___x_1229_ = lean_mk_array(v___x_1228_, v___x_1227_);
return v___x_1229_;
}
}
static lean_object* _init_l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2(void){
_start:
{
lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; 
v___x_1230_ = lean_obj_once(&l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__1, &l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__1_once, _init_l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__1);
v___x_1231_ = lean_unsigned_to_nat(0u);
v___x_1232_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1232_, 0, v___x_1231_);
lean_ctor_set(v___x_1232_, 1, v___x_1230_);
return v___x_1232_;
}
}
LEAN_EXPORT lean_object* l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg(lean_object* v_localDecl_1233_, lean_object* v_fvarId_1234_, uint8_t v_generalizeNondepLet_1235_, lean_object* v___y_1236_){
_start:
{
uint8_t v_fst_1239_; lean_object* v_snd_1240_; lean_object* v___y_1259_; lean_object* v___f_1263_; lean_object* v___f_1264_; 
v___f_1263_ = lean_alloc_closure((void*)(l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1263_, 0, v_fvarId_1234_);
v___f_1264_ = ((lean_object*)(l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__0));
if (lean_obj_tag(v_localDecl_1233_) == 0)
{
lean_object* v_type_1265_; lean_object* v___x_1266_; uint8_t v_fst_1268_; lean_object* v_mctx_1269_; lean_object* v___y_1287_; lean_object* v_mctx_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; uint8_t v___x_1295_; 
v_type_1265_ = lean_ctor_get(v_localDecl_1233_, 3);
lean_inc_ref(v_type_1265_);
lean_dec_ref_known(v_localDecl_1233_, 4);
v___x_1266_ = lean_st_ref_get(v___y_1236_);
v_mctx_1292_ = lean_ctor_get(v___x_1266_, 0);
lean_inc_ref_n(v_mctx_1292_, 2);
lean_dec(v___x_1266_);
v___x_1293_ = lean_obj_once(&l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2, &l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2_once, _init_l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2);
v___x_1294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1294_, 0, v___x_1293_);
lean_ctor_set(v___x_1294_, 1, v_mctx_1292_);
v___x_1295_ = l_Lean_Expr_hasFVar(v_type_1265_);
if (v___x_1295_ == 0)
{
uint8_t v___x_1296_; 
v___x_1296_ = l_Lean_Expr_hasMVar(v_type_1265_);
if (v___x_1296_ == 0)
{
lean_dec_ref_known(v___x_1294_, 2);
lean_dec_ref(v_type_1265_);
lean_dec_ref(v___f_1263_);
v_fst_1268_ = v___x_1296_;
v_mctx_1269_ = v_mctx_1292_;
goto v___jp_1267_;
}
else
{
lean_object* v___x_1297_; 
lean_dec_ref(v_mctx_1292_);
v___x_1297_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1263_, v___f_1264_, v_type_1265_, v___x_1294_);
v___y_1287_ = v___x_1297_;
goto v___jp_1286_;
}
}
else
{
lean_object* v___x_1298_; 
lean_dec_ref(v_mctx_1292_);
v___x_1298_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1263_, v___f_1264_, v_type_1265_, v___x_1294_);
v___y_1287_ = v___x_1298_;
goto v___jp_1286_;
}
v___jp_1267_:
{
lean_object* v___x_1270_; lean_object* v_cache_1271_; lean_object* v_zetaDeltaFVarIds_1272_; lean_object* v_postponed_1273_; lean_object* v_diag_1274_; lean_object* v___x_1276_; uint8_t v_isShared_1277_; uint8_t v_isSharedCheck_1284_; 
v___x_1270_ = lean_st_ref_take(v___y_1236_);
v_cache_1271_ = lean_ctor_get(v___x_1270_, 1);
v_zetaDeltaFVarIds_1272_ = lean_ctor_get(v___x_1270_, 2);
v_postponed_1273_ = lean_ctor_get(v___x_1270_, 3);
v_diag_1274_ = lean_ctor_get(v___x_1270_, 4);
v_isSharedCheck_1284_ = !lean_is_exclusive(v___x_1270_);
if (v_isSharedCheck_1284_ == 0)
{
lean_object* v_unused_1285_; 
v_unused_1285_ = lean_ctor_get(v___x_1270_, 0);
lean_dec(v_unused_1285_);
v___x_1276_ = v___x_1270_;
v_isShared_1277_ = v_isSharedCheck_1284_;
goto v_resetjp_1275_;
}
else
{
lean_inc(v_diag_1274_);
lean_inc(v_postponed_1273_);
lean_inc(v_zetaDeltaFVarIds_1272_);
lean_inc(v_cache_1271_);
lean_dec(v___x_1270_);
v___x_1276_ = lean_box(0);
v_isShared_1277_ = v_isSharedCheck_1284_;
goto v_resetjp_1275_;
}
v_resetjp_1275_:
{
lean_object* v___x_1279_; 
if (v_isShared_1277_ == 0)
{
lean_ctor_set(v___x_1276_, 0, v_mctx_1269_);
v___x_1279_ = v___x_1276_;
goto v_reusejp_1278_;
}
else
{
lean_object* v_reuseFailAlloc_1283_; 
v_reuseFailAlloc_1283_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1283_, 0, v_mctx_1269_);
lean_ctor_set(v_reuseFailAlloc_1283_, 1, v_cache_1271_);
lean_ctor_set(v_reuseFailAlloc_1283_, 2, v_zetaDeltaFVarIds_1272_);
lean_ctor_set(v_reuseFailAlloc_1283_, 3, v_postponed_1273_);
lean_ctor_set(v_reuseFailAlloc_1283_, 4, v_diag_1274_);
v___x_1279_ = v_reuseFailAlloc_1283_;
goto v_reusejp_1278_;
}
v_reusejp_1278_:
{
lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; 
v___x_1280_ = lean_st_ref_put(v___y_1236_, v___x_1279_);
v___x_1281_ = lean_box(v_fst_1268_);
v___x_1282_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1282_, 0, v___x_1281_);
return v___x_1282_;
}
}
}
v___jp_1286_:
{
lean_object* v_snd_1288_; lean_object* v_fst_1289_; lean_object* v_mctx_1290_; uint8_t v___x_1291_; 
v_snd_1288_ = lean_ctor_get(v___y_1287_, 1);
lean_inc(v_snd_1288_);
v_fst_1289_ = lean_ctor_get(v___y_1287_, 0);
lean_inc(v_fst_1289_);
lean_dec_ref(v___y_1287_);
v_mctx_1290_ = lean_ctor_get(v_snd_1288_, 1);
lean_inc_ref(v_mctx_1290_);
lean_dec(v_snd_1288_);
v___x_1291_ = lean_unbox(v_fst_1289_);
lean_dec(v_fst_1289_);
v_fst_1268_ = v___x_1291_;
v_mctx_1269_ = v_mctx_1290_;
goto v___jp_1267_;
}
}
else
{
lean_object* v_type_1299_; lean_object* v_value_1300_; uint8_t v_nondep_1301_; lean_object* v_snd_1303_; lean_object* v___y_1309_; 
v_type_1299_ = lean_ctor_get(v_localDecl_1233_, 3);
lean_inc_ref(v_type_1299_);
v_value_1300_ = lean_ctor_get(v_localDecl_1233_, 4);
lean_inc_ref(v_value_1300_);
v_nondep_1301_ = lean_ctor_get_uint8(v_localDecl_1233_, sizeof(void*)*5);
lean_dec_ref_known(v_localDecl_1233_, 5);
if (v_generalizeNondepLet_1235_ == 0)
{
goto v___jp_1315_;
}
else
{
if (v_nondep_1301_ == 0)
{
goto v___jp_1315_;
}
else
{
lean_object* v___x_1324_; uint8_t v_fst_1326_; lean_object* v_mctx_1327_; lean_object* v___y_1345_; lean_object* v_mctx_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; uint8_t v___x_1353_; 
lean_dec_ref(v_value_1300_);
v___x_1324_ = lean_st_ref_get(v___y_1236_);
v_mctx_1350_ = lean_ctor_get(v___x_1324_, 0);
lean_inc_ref_n(v_mctx_1350_, 2);
lean_dec(v___x_1324_);
v___x_1351_ = lean_obj_once(&l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2, &l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2_once, _init_l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2);
v___x_1352_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1352_, 0, v___x_1351_);
lean_ctor_set(v___x_1352_, 1, v_mctx_1350_);
v___x_1353_ = l_Lean_Expr_hasFVar(v_type_1299_);
if (v___x_1353_ == 0)
{
uint8_t v___x_1354_; 
v___x_1354_ = l_Lean_Expr_hasMVar(v_type_1299_);
if (v___x_1354_ == 0)
{
lean_dec_ref_known(v___x_1352_, 2);
lean_dec_ref(v_type_1299_);
lean_dec_ref(v___f_1263_);
v_fst_1326_ = v___x_1354_;
v_mctx_1327_ = v_mctx_1350_;
goto v___jp_1325_;
}
else
{
lean_object* v___x_1355_; 
lean_dec_ref(v_mctx_1350_);
v___x_1355_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1263_, v___f_1264_, v_type_1299_, v___x_1352_);
v___y_1345_ = v___x_1355_;
goto v___jp_1344_;
}
}
else
{
lean_object* v___x_1356_; 
lean_dec_ref(v_mctx_1350_);
v___x_1356_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1263_, v___f_1264_, v_type_1299_, v___x_1352_);
v___y_1345_ = v___x_1356_;
goto v___jp_1344_;
}
v___jp_1325_:
{
lean_object* v___x_1328_; lean_object* v_cache_1329_; lean_object* v_zetaDeltaFVarIds_1330_; lean_object* v_postponed_1331_; lean_object* v_diag_1332_; lean_object* v___x_1334_; uint8_t v_isShared_1335_; uint8_t v_isSharedCheck_1342_; 
v___x_1328_ = lean_st_ref_take(v___y_1236_);
v_cache_1329_ = lean_ctor_get(v___x_1328_, 1);
v_zetaDeltaFVarIds_1330_ = lean_ctor_get(v___x_1328_, 2);
v_postponed_1331_ = lean_ctor_get(v___x_1328_, 3);
v_diag_1332_ = lean_ctor_get(v___x_1328_, 4);
v_isSharedCheck_1342_ = !lean_is_exclusive(v___x_1328_);
if (v_isSharedCheck_1342_ == 0)
{
lean_object* v_unused_1343_; 
v_unused_1343_ = lean_ctor_get(v___x_1328_, 0);
lean_dec(v_unused_1343_);
v___x_1334_ = v___x_1328_;
v_isShared_1335_ = v_isSharedCheck_1342_;
goto v_resetjp_1333_;
}
else
{
lean_inc(v_diag_1332_);
lean_inc(v_postponed_1331_);
lean_inc(v_zetaDeltaFVarIds_1330_);
lean_inc(v_cache_1329_);
lean_dec(v___x_1328_);
v___x_1334_ = lean_box(0);
v_isShared_1335_ = v_isSharedCheck_1342_;
goto v_resetjp_1333_;
}
v_resetjp_1333_:
{
lean_object* v___x_1337_; 
if (v_isShared_1335_ == 0)
{
lean_ctor_set(v___x_1334_, 0, v_mctx_1327_);
v___x_1337_ = v___x_1334_;
goto v_reusejp_1336_;
}
else
{
lean_object* v_reuseFailAlloc_1341_; 
v_reuseFailAlloc_1341_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1341_, 0, v_mctx_1327_);
lean_ctor_set(v_reuseFailAlloc_1341_, 1, v_cache_1329_);
lean_ctor_set(v_reuseFailAlloc_1341_, 2, v_zetaDeltaFVarIds_1330_);
lean_ctor_set(v_reuseFailAlloc_1341_, 3, v_postponed_1331_);
lean_ctor_set(v_reuseFailAlloc_1341_, 4, v_diag_1332_);
v___x_1337_ = v_reuseFailAlloc_1341_;
goto v_reusejp_1336_;
}
v_reusejp_1336_:
{
lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; 
v___x_1338_ = lean_st_ref_put(v___y_1236_, v___x_1337_);
v___x_1339_ = lean_box(v_fst_1326_);
v___x_1340_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1340_, 0, v___x_1339_);
return v___x_1340_;
}
}
}
v___jp_1344_:
{
lean_object* v_snd_1346_; lean_object* v_fst_1347_; lean_object* v_mctx_1348_; uint8_t v___x_1349_; 
v_snd_1346_ = lean_ctor_get(v___y_1345_, 1);
lean_inc(v_snd_1346_);
v_fst_1347_ = lean_ctor_get(v___y_1345_, 0);
lean_inc(v_fst_1347_);
lean_dec_ref(v___y_1345_);
v_mctx_1348_ = lean_ctor_get(v_snd_1346_, 1);
lean_inc_ref(v_mctx_1348_);
lean_dec(v_snd_1346_);
v___x_1349_ = lean_unbox(v_fst_1347_);
lean_dec(v_fst_1347_);
v_fst_1326_ = v___x_1349_;
v_mctx_1327_ = v_mctx_1348_;
goto v___jp_1325_;
}
}
}
v___jp_1302_:
{
uint8_t v___x_1304_; 
v___x_1304_ = l_Lean_Expr_hasFVar(v_value_1300_);
if (v___x_1304_ == 0)
{
uint8_t v___x_1305_; 
v___x_1305_ = l_Lean_Expr_hasMVar(v_value_1300_);
if (v___x_1305_ == 0)
{
lean_dec_ref(v_value_1300_);
lean_dec_ref(v___f_1263_);
v_fst_1239_ = v___x_1305_;
v_snd_1240_ = v_snd_1303_;
goto v___jp_1238_;
}
else
{
lean_object* v___x_1306_; 
v___x_1306_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1263_, v___f_1264_, v_value_1300_, v_snd_1303_);
v___y_1259_ = v___x_1306_;
goto v___jp_1258_;
}
}
else
{
lean_object* v___x_1307_; 
v___x_1307_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1263_, v___f_1264_, v_value_1300_, v_snd_1303_);
v___y_1259_ = v___x_1307_;
goto v___jp_1258_;
}
}
v___jp_1308_:
{
lean_object* v_fst_1310_; uint8_t v___x_1311_; 
v_fst_1310_ = lean_ctor_get(v___y_1309_, 0);
v___x_1311_ = lean_unbox(v_fst_1310_);
if (v___x_1311_ == 0)
{
lean_object* v_snd_1312_; 
v_snd_1312_ = lean_ctor_get(v___y_1309_, 1);
lean_inc(v_snd_1312_);
lean_dec_ref(v___y_1309_);
v_snd_1303_ = v_snd_1312_;
goto v___jp_1302_;
}
else
{
lean_object* v_snd_1313_; uint8_t v___x_1314_; 
lean_inc(v_fst_1310_);
lean_dec_ref(v_value_1300_);
lean_dec_ref(v___f_1263_);
v_snd_1313_ = lean_ctor_get(v___y_1309_, 1);
lean_inc(v_snd_1313_);
lean_dec_ref(v___y_1309_);
v___x_1314_ = lean_unbox(v_fst_1310_);
lean_dec(v_fst_1310_);
v_fst_1239_ = v___x_1314_;
v_snd_1240_ = v_snd_1313_;
goto v___jp_1238_;
}
}
v___jp_1315_:
{
lean_object* v___x_1316_; lean_object* v_mctx_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; uint8_t v___x_1320_; 
v___x_1316_ = lean_st_ref_get(v___y_1236_);
v_mctx_1317_ = lean_ctor_get(v___x_1316_, 0);
lean_inc_ref(v_mctx_1317_);
lean_dec(v___x_1316_);
v___x_1318_ = lean_obj_once(&l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2, &l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2_once, _init_l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2);
v___x_1319_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1319_, 0, v___x_1318_);
lean_ctor_set(v___x_1319_, 1, v_mctx_1317_);
v___x_1320_ = l_Lean_Expr_hasFVar(v_type_1299_);
if (v___x_1320_ == 0)
{
uint8_t v___x_1321_; 
v___x_1321_ = l_Lean_Expr_hasMVar(v_type_1299_);
if (v___x_1321_ == 0)
{
lean_dec_ref(v_type_1299_);
v_snd_1303_ = v___x_1319_;
goto v___jp_1302_;
}
else
{
lean_object* v___x_1322_; 
lean_inc_ref(v___f_1263_);
v___x_1322_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1263_, v___f_1264_, v_type_1299_, v___x_1319_);
v___y_1309_ = v___x_1322_;
goto v___jp_1308_;
}
}
else
{
lean_object* v___x_1323_; 
lean_inc_ref(v___f_1263_);
v___x_1323_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1263_, v___f_1264_, v_type_1299_, v___x_1319_);
v___y_1309_ = v___x_1323_;
goto v___jp_1308_;
}
}
}
v___jp_1238_:
{
lean_object* v_mctx_1241_; lean_object* v___x_1242_; lean_object* v_cache_1243_; lean_object* v_zetaDeltaFVarIds_1244_; lean_object* v_postponed_1245_; lean_object* v_diag_1246_; lean_object* v___x_1248_; uint8_t v_isShared_1249_; uint8_t v_isSharedCheck_1256_; 
v_mctx_1241_ = lean_ctor_get(v_snd_1240_, 1);
lean_inc_ref(v_mctx_1241_);
lean_dec_ref(v_snd_1240_);
v___x_1242_ = lean_st_ref_take(v___y_1236_);
v_cache_1243_ = lean_ctor_get(v___x_1242_, 1);
v_zetaDeltaFVarIds_1244_ = lean_ctor_get(v___x_1242_, 2);
v_postponed_1245_ = lean_ctor_get(v___x_1242_, 3);
v_diag_1246_ = lean_ctor_get(v___x_1242_, 4);
v_isSharedCheck_1256_ = !lean_is_exclusive(v___x_1242_);
if (v_isSharedCheck_1256_ == 0)
{
lean_object* v_unused_1257_; 
v_unused_1257_ = lean_ctor_get(v___x_1242_, 0);
lean_dec(v_unused_1257_);
v___x_1248_ = v___x_1242_;
v_isShared_1249_ = v_isSharedCheck_1256_;
goto v_resetjp_1247_;
}
else
{
lean_inc(v_diag_1246_);
lean_inc(v_postponed_1245_);
lean_inc(v_zetaDeltaFVarIds_1244_);
lean_inc(v_cache_1243_);
lean_dec(v___x_1242_);
v___x_1248_ = lean_box(0);
v_isShared_1249_ = v_isSharedCheck_1256_;
goto v_resetjp_1247_;
}
v_resetjp_1247_:
{
lean_object* v___x_1251_; 
if (v_isShared_1249_ == 0)
{
lean_ctor_set(v___x_1248_, 0, v_mctx_1241_);
v___x_1251_ = v___x_1248_;
goto v_reusejp_1250_;
}
else
{
lean_object* v_reuseFailAlloc_1255_; 
v_reuseFailAlloc_1255_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1255_, 0, v_mctx_1241_);
lean_ctor_set(v_reuseFailAlloc_1255_, 1, v_cache_1243_);
lean_ctor_set(v_reuseFailAlloc_1255_, 2, v_zetaDeltaFVarIds_1244_);
lean_ctor_set(v_reuseFailAlloc_1255_, 3, v_postponed_1245_);
lean_ctor_set(v_reuseFailAlloc_1255_, 4, v_diag_1246_);
v___x_1251_ = v_reuseFailAlloc_1255_;
goto v_reusejp_1250_;
}
v_reusejp_1250_:
{
lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; 
v___x_1252_ = lean_st_ref_put(v___y_1236_, v___x_1251_);
v___x_1253_ = lean_box(v_fst_1239_);
v___x_1254_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1254_, 0, v___x_1253_);
return v___x_1254_;
}
}
}
v___jp_1258_:
{
lean_object* v_fst_1260_; lean_object* v_snd_1261_; uint8_t v___x_1262_; 
v_fst_1260_ = lean_ctor_get(v___y_1259_, 0);
lean_inc(v_fst_1260_);
v_snd_1261_ = lean_ctor_get(v___y_1259_, 1);
lean_inc(v_snd_1261_);
lean_dec_ref(v___y_1259_);
v___x_1262_ = lean_unbox(v_fst_1260_);
lean_dec(v_fst_1260_);
v_fst_1239_ = v___x_1262_;
v_snd_1240_ = v_snd_1261_;
goto v___jp_1238_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___boxed(lean_object* v_localDecl_1357_, lean_object* v_fvarId_1358_, lean_object* v_generalizeNondepLet_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_){
_start:
{
uint8_t v_generalizeNondepLet_boxed_1362_; lean_object* v_res_1363_; 
v_generalizeNondepLet_boxed_1362_ = lean_unbox(v_generalizeNondepLet_1359_);
v_res_1363_ = l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg(v_localDecl_1357_, v_fvarId_1358_, v_generalizeNondepLet_boxed_1362_, v___y_1360_);
lean_dec(v___y_1360_);
return v_res_1363_;
}
}
LEAN_EXPORT lean_object* l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1(lean_object* v_localDecl_1364_, lean_object* v_fvarId_1365_, uint8_t v_generalizeNondepLet_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_){
_start:
{
lean_object* v___x_1372_; 
v___x_1372_ = l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg(v_localDecl_1364_, v_fvarId_1365_, v_generalizeNondepLet_1366_, v___y_1368_);
return v___x_1372_;
}
}
LEAN_EXPORT lean_object* l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___boxed(lean_object* v_localDecl_1373_, lean_object* v_fvarId_1374_, lean_object* v_generalizeNondepLet_1375_, lean_object* v___y_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_){
_start:
{
uint8_t v_generalizeNondepLet_boxed_1381_; lean_object* v_res_1382_; 
v_generalizeNondepLet_boxed_1381_ = lean_unbox(v_generalizeNondepLet_1375_);
v_res_1382_ = l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1(v_localDecl_1373_, v_fvarId_1374_, v_generalizeNondepLet_boxed_1381_, v___y_1376_, v___y_1377_, v___y_1378_, v___y_1379_);
lean_dec(v___y_1379_);
lean_dec_ref(v___y_1378_);
lean_dec(v___y_1377_);
lean_dec_ref(v___y_1376_);
return v_res_1382_;
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2___redArg(lean_object* v_e_1383_, lean_object* v_fvarId_1384_, lean_object* v___y_1385_){
_start:
{
lean_object* v___f_1387_; lean_object* v___f_1388_; lean_object* v___x_1389_; uint8_t v_fst_1391_; lean_object* v_mctx_1392_; lean_object* v___y_1410_; lean_object* v_mctx_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; uint8_t v___x_1418_; 
v___f_1387_ = ((lean_object*)(l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__0));
v___f_1388_ = lean_alloc_closure((void*)(l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1388_, 0, v_fvarId_1384_);
v___x_1389_ = lean_st_ref_get(v___y_1385_);
v_mctx_1415_ = lean_ctor_get(v___x_1389_, 0);
lean_inc_ref_n(v_mctx_1415_, 2);
lean_dec(v___x_1389_);
v___x_1416_ = lean_obj_once(&l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2, &l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2_once, _init_l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg___closed__2);
v___x_1417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1417_, 0, v___x_1416_);
lean_ctor_set(v___x_1417_, 1, v_mctx_1415_);
v___x_1418_ = l_Lean_Expr_hasFVar(v_e_1383_);
if (v___x_1418_ == 0)
{
uint8_t v___x_1419_; 
v___x_1419_ = l_Lean_Expr_hasMVar(v_e_1383_);
if (v___x_1419_ == 0)
{
lean_dec_ref_known(v___x_1417_, 2);
lean_dec_ref(v___f_1388_);
lean_dec_ref(v_e_1383_);
v_fst_1391_ = v___x_1419_;
v_mctx_1392_ = v_mctx_1415_;
goto v___jp_1390_;
}
else
{
lean_object* v___x_1420_; 
lean_dec_ref(v_mctx_1415_);
v___x_1420_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1388_, v___f_1387_, v_e_1383_, v___x_1417_);
v___y_1410_ = v___x_1420_;
goto v___jp_1409_;
}
}
else
{
lean_object* v___x_1421_; 
lean_dec_ref(v_mctx_1415_);
v___x_1421_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1388_, v___f_1387_, v_e_1383_, v___x_1417_);
v___y_1410_ = v___x_1421_;
goto v___jp_1409_;
}
v___jp_1390_:
{
lean_object* v___x_1393_; lean_object* v_cache_1394_; lean_object* v_zetaDeltaFVarIds_1395_; lean_object* v_postponed_1396_; lean_object* v_diag_1397_; lean_object* v___x_1399_; uint8_t v_isShared_1400_; uint8_t v_isSharedCheck_1407_; 
v___x_1393_ = lean_st_ref_take(v___y_1385_);
v_cache_1394_ = lean_ctor_get(v___x_1393_, 1);
v_zetaDeltaFVarIds_1395_ = lean_ctor_get(v___x_1393_, 2);
v_postponed_1396_ = lean_ctor_get(v___x_1393_, 3);
v_diag_1397_ = lean_ctor_get(v___x_1393_, 4);
v_isSharedCheck_1407_ = !lean_is_exclusive(v___x_1393_);
if (v_isSharedCheck_1407_ == 0)
{
lean_object* v_unused_1408_; 
v_unused_1408_ = lean_ctor_get(v___x_1393_, 0);
lean_dec(v_unused_1408_);
v___x_1399_ = v___x_1393_;
v_isShared_1400_ = v_isSharedCheck_1407_;
goto v_resetjp_1398_;
}
else
{
lean_inc(v_diag_1397_);
lean_inc(v_postponed_1396_);
lean_inc(v_zetaDeltaFVarIds_1395_);
lean_inc(v_cache_1394_);
lean_dec(v___x_1393_);
v___x_1399_ = lean_box(0);
v_isShared_1400_ = v_isSharedCheck_1407_;
goto v_resetjp_1398_;
}
v_resetjp_1398_:
{
lean_object* v___x_1402_; 
if (v_isShared_1400_ == 0)
{
lean_ctor_set(v___x_1399_, 0, v_mctx_1392_);
v___x_1402_ = v___x_1399_;
goto v_reusejp_1401_;
}
else
{
lean_object* v_reuseFailAlloc_1406_; 
v_reuseFailAlloc_1406_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1406_, 0, v_mctx_1392_);
lean_ctor_set(v_reuseFailAlloc_1406_, 1, v_cache_1394_);
lean_ctor_set(v_reuseFailAlloc_1406_, 2, v_zetaDeltaFVarIds_1395_);
lean_ctor_set(v_reuseFailAlloc_1406_, 3, v_postponed_1396_);
lean_ctor_set(v_reuseFailAlloc_1406_, 4, v_diag_1397_);
v___x_1402_ = v_reuseFailAlloc_1406_;
goto v_reusejp_1401_;
}
v_reusejp_1401_:
{
lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; 
v___x_1403_ = lean_st_ref_put(v___y_1385_, v___x_1402_);
v___x_1404_ = lean_box(v_fst_1391_);
v___x_1405_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1405_, 0, v___x_1404_);
return v___x_1405_;
}
}
}
v___jp_1409_:
{
lean_object* v_snd_1411_; lean_object* v_fst_1412_; lean_object* v_mctx_1413_; uint8_t v___x_1414_; 
v_snd_1411_ = lean_ctor_get(v___y_1410_, 1);
lean_inc(v_snd_1411_);
v_fst_1412_ = lean_ctor_get(v___y_1410_, 0);
lean_inc(v_fst_1412_);
lean_dec_ref(v___y_1410_);
v_mctx_1413_ = lean_ctor_get(v_snd_1411_, 1);
lean_inc_ref(v_mctx_1413_);
lean_dec(v_snd_1411_);
v___x_1414_ = lean_unbox(v_fst_1412_);
lean_dec(v_fst_1412_);
v_fst_1391_ = v___x_1414_;
v_mctx_1392_ = v_mctx_1413_;
goto v___jp_1390_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2___redArg___boxed(lean_object* v_e_1422_, lean_object* v_fvarId_1423_, lean_object* v___y_1424_, lean_object* v___y_1425_){
_start:
{
lean_object* v_res_1426_; 
v_res_1426_ = l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2___redArg(v_e_1422_, v_fvarId_1423_, v___y_1424_);
lean_dec(v___y_1424_);
return v_res_1426_;
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2(lean_object* v_e_1427_, lean_object* v_fvarId_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_){
_start:
{
lean_object* v___x_1434_; 
v___x_1434_ = l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2___redArg(v_e_1427_, v_fvarId_1428_, v___y_1430_);
return v___x_1434_;
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2___boxed(lean_object* v_e_1435_, lean_object* v_fvarId_1436_, lean_object* v___y_1437_, lean_object* v___y_1438_, lean_object* v___y_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_){
_start:
{
lean_object* v_res_1442_; 
v_res_1442_ = l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2(v_e_1435_, v_fvarId_1436_, v___y_1437_, v___y_1438_, v___y_1439_, v___y_1440_);
lean_dec(v___y_1440_);
lean_dec_ref(v___y_1439_);
lean_dec(v___y_1438_);
lean_dec_ref(v___y_1437_);
return v_res_1442_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Meta_getMajorTypeIndices_spec__0(lean_object* v_a_1443_, lean_object* v_x_1444_){
_start:
{
if (lean_obj_tag(v_x_1444_) == 0)
{
uint8_t v___x_1445_; 
v___x_1445_ = 0;
return v___x_1445_;
}
else
{
lean_object* v_head_1446_; lean_object* v_tail_1447_; uint8_t v___x_1448_; 
v_head_1446_ = lean_ctor_get(v_x_1444_, 0);
v_tail_1447_ = lean_ctor_get(v_x_1444_, 1);
v___x_1448_ = lean_nat_dec_eq(v_a_1443_, v_head_1446_);
if (v___x_1448_ == 0)
{
v_x_1444_ = v_tail_1447_;
goto _start;
}
else
{
return v___x_1448_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Meta_getMajorTypeIndices_spec__0___boxed(lean_object* v_a_1450_, lean_object* v_x_1451_){
_start:
{
uint8_t v_res_1452_; lean_object* v_r_1453_; 
v_res_1452_ = l_List_elem___at___00Lean_Meta_getMajorTypeIndices_spec__0(v_a_1450_, v_x_1451_);
lean_dec(v_x_1451_);
lean_dec(v_a_1450_);
v_r_1453_ = lean_box(v_res_1452_);
return v_r_1453_;
}
}
static lean_object* _init_l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_1455_; lean_object* v___x_1456_; 
v___x_1455_ = ((lean_object*)(l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__0));
v___x_1456_ = l_Lean_stringToMessageData(v___x_1455_);
return v___x_1456_;
}
}
static lean_object* _init_l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__3(void){
_start:
{
lean_object* v___x_1458_; lean_object* v___x_1459_; 
v___x_1458_ = ((lean_object*)(l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__2));
v___x_1459_ = l_Lean_stringToMessageData(v___x_1458_);
return v___x_1459_;
}
}
static lean_object* _init_l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__5(void){
_start:
{
lean_object* v___x_1461_; lean_object* v___x_1462_; 
v___x_1461_ = ((lean_object*)(l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__4));
v___x_1462_ = l_Lean_stringToMessageData(v___x_1461_);
return v___x_1462_;
}
}
static lean_object* _init_l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__7(void){
_start:
{
lean_object* v___x_1464_; lean_object* v___x_1465_; 
v___x_1464_ = ((lean_object*)(l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__6));
v___x_1465_ = l_Lean_stringToMessageData(v___x_1464_);
return v___x_1465_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg(lean_object* v_majorTypeArgs_1466_, lean_object* v_idxPos_1467_, lean_object* v_recursorInfo_1468_, lean_object* v_idx_1469_, lean_object* v_mvarId_1470_, lean_object* v_tacticName_1471_, lean_object* v_majorType_1472_, lean_object* v_n_1473_, lean_object* v_i_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_){
_start:
{
lean_object* v_zero_1480_; uint8_t v_isZero_1481_; 
v_zero_1480_ = lean_unsigned_to_nat(0u);
v_isZero_1481_ = lean_nat_dec_eq(v_i_1474_, v_zero_1480_);
if (v_isZero_1481_ == 1)
{
lean_object* v___x_1482_; lean_object* v___x_1483_; 
lean_dec(v_i_1474_);
lean_dec_ref(v_majorType_1472_);
lean_dec(v_tacticName_1471_);
lean_dec(v_mvarId_1470_);
lean_dec_ref(v_idx_1469_);
v___x_1482_ = lean_box(0);
v___x_1483_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1483_, 0, v___x_1482_);
return v___x_1483_;
}
else
{
lean_object* v_one_1484_; lean_object* v_n_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v_arg_1488_; lean_object* v___y_1490_; lean_object* v___y_1491_; lean_object* v___y_1492_; lean_object* v___y_1493_; lean_object* v___y_1538_; lean_object* v___y_1539_; lean_object* v___y_1540_; lean_object* v___y_1541_; uint8_t v___x_1563_; 
v_one_1484_ = lean_unsigned_to_nat(1u);
v_n_1485_ = lean_nat_sub(v_i_1474_, v_one_1484_);
lean_dec(v_i_1474_);
v___x_1486_ = lean_nat_sub(v_n_1473_, v_n_1485_);
v___x_1487_ = lean_nat_sub(v___x_1486_, v_one_1484_);
lean_dec(v___x_1486_);
v_arg_1488_ = lean_array_fget_borrowed(v_majorTypeArgs_1466_, v___x_1487_);
v___x_1563_ = lean_nat_dec_eq(v___x_1487_, v_idxPos_1467_);
if (v___x_1563_ == 0)
{
uint8_t v___x_1564_; 
v___x_1564_ = lean_expr_eqv(v_arg_1488_, v_idx_1469_);
if (v___x_1564_ == 0)
{
v___y_1538_ = v___y_1475_;
v___y_1539_ = v___y_1476_;
v___y_1540_ = v___y_1477_;
v___y_1541_ = v___y_1478_;
goto v___jp_1537_;
}
else
{
lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; 
lean_inc(v_mvarId_1470_);
v___x_1565_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1565_, 0, v_mvarId_1470_);
v___x_1566_ = lean_obj_once(&l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1, &l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1_once, _init_l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1);
lean_inc_ref(v_idx_1469_);
v___x_1567_ = l_Lean_MessageData_ofExpr(v_idx_1469_);
v___x_1568_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1568_, 0, v___x_1566_);
lean_ctor_set(v___x_1568_, 1, v___x_1567_);
v___x_1569_ = lean_obj_once(&l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__7, &l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__7_once, _init_l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__7);
v___x_1570_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1570_, 0, v___x_1568_);
lean_ctor_set(v___x_1570_, 1, v___x_1569_);
lean_inc_ref(v_majorType_1472_);
v___x_1571_ = l_Lean_indentExpr(v_majorType_1472_);
v___x_1572_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1572_, 0, v___x_1570_);
lean_ctor_set(v___x_1572_, 1, v___x_1571_);
v___x_1573_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1573_, 0, v___x_1572_);
lean_inc(v_tacticName_1471_);
v___x_1574_ = l_Lean_Meta_throwTacticEx___redArg(v_tacticName_1471_, v___x_1565_, v___x_1573_, v___y_1475_, v___y_1476_, v___y_1477_, v___y_1478_);
lean_dec_ref_known(v___x_1573_, 1);
if (lean_obj_tag(v___x_1574_) == 0)
{
lean_dec_ref_known(v___x_1574_, 1);
v___y_1538_ = v___y_1475_;
v___y_1539_ = v___y_1476_;
v___y_1540_ = v___y_1477_;
v___y_1541_ = v___y_1478_;
goto v___jp_1537_;
}
else
{
lean_dec(v___x_1487_);
lean_dec(v_n_1485_);
lean_dec_ref(v_majorType_1472_);
lean_dec(v_tacticName_1471_);
lean_dec(v_mvarId_1470_);
lean_dec_ref(v_idx_1469_);
return v___x_1574_;
}
}
}
else
{
v___y_1538_ = v___y_1475_;
v___y_1539_ = v___y_1476_;
v___y_1540_ = v___y_1477_;
v___y_1541_ = v___y_1478_;
goto v___jp_1537_;
}
v___jp_1489_:
{
uint8_t v___x_1494_; 
v___x_1494_ = lean_nat_dec_lt(v_idxPos_1467_, v___x_1487_);
if (v___x_1494_ == 0)
{
lean_dec(v___x_1487_);
v_i_1474_ = v_n_1485_;
goto _start;
}
else
{
lean_object* v_indicesPos_1496_; uint8_t v___x_1497_; 
v_indicesPos_1496_ = lean_ctor_get(v_recursorInfo_1468_, 6);
v___x_1497_ = l_List_elem___at___00Lean_Meta_getMajorTypeIndices_spec__0(v___x_1487_, v_indicesPos_1496_);
if (v___x_1497_ == 0)
{
lean_dec(v___x_1487_);
v_i_1474_ = v_n_1485_;
goto _start;
}
else
{
uint8_t v___x_1499_; 
v___x_1499_ = l_Lean_Expr_isFVar(v_arg_1488_);
if (v___x_1499_ == 0)
{
lean_dec(v___x_1487_);
v_i_1474_ = v_n_1485_;
goto _start;
}
else
{
lean_object* v___x_1501_; lean_object* v___x_1502_; 
v___x_1501_ = l_Lean_Expr_fvarId_x21(v_idx_1469_);
v___x_1502_ = l_Lean_FVarId_getDecl___redArg(v___x_1501_, v___y_1490_, v___y_1492_, v___y_1493_);
if (lean_obj_tag(v___x_1502_) == 0)
{
lean_object* v_a_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; lean_object* v_a_1506_; lean_object* v___x_1508_; uint8_t v_isShared_1509_; uint8_t v_isSharedCheck_1528_; 
v_a_1503_ = lean_ctor_get(v___x_1502_, 0);
lean_inc(v_a_1503_);
lean_dec_ref_known(v___x_1502_, 1);
v___x_1504_ = l_Lean_Expr_fvarId_x21(v_arg_1488_);
v___x_1505_ = l_Lean_localDeclDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__1___redArg(v_a_1503_, v___x_1504_, v___x_1497_, v___y_1491_);
v_a_1506_ = lean_ctor_get(v___x_1505_, 0);
v_isSharedCheck_1528_ = !lean_is_exclusive(v___x_1505_);
if (v_isSharedCheck_1528_ == 0)
{
v___x_1508_ = v___x_1505_;
v_isShared_1509_ = v_isSharedCheck_1528_;
goto v_resetjp_1507_;
}
else
{
lean_inc(v_a_1506_);
lean_dec(v___x_1505_);
v___x_1508_ = lean_box(0);
v_isShared_1509_ = v_isSharedCheck_1528_;
goto v_resetjp_1507_;
}
v_resetjp_1507_:
{
uint8_t v___x_1510_; 
v___x_1510_ = lean_unbox(v_a_1506_);
lean_dec(v_a_1506_);
if (v___x_1510_ == 0)
{
lean_del_object(v___x_1508_);
lean_dec(v___x_1487_);
v_i_1474_ = v_n_1485_;
goto _start;
}
else
{
lean_object* v___x_1513_; 
lean_inc(v_mvarId_1470_);
if (v_isShared_1509_ == 0)
{
lean_ctor_set_tag(v___x_1508_, 1);
lean_ctor_set(v___x_1508_, 0, v_mvarId_1470_);
v___x_1513_ = v___x_1508_;
goto v_reusejp_1512_;
}
else
{
lean_object* v_reuseFailAlloc_1527_; 
v_reuseFailAlloc_1527_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1527_, 0, v_mvarId_1470_);
v___x_1513_ = v_reuseFailAlloc_1527_;
goto v_reusejp_1512_;
}
v_reusejp_1512_:
{
lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; 
v___x_1514_ = lean_obj_once(&l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1, &l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1_once, _init_l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1);
lean_inc_ref(v_idx_1469_);
v___x_1515_ = l_Lean_MessageData_ofExpr(v_idx_1469_);
v___x_1516_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1516_, 0, v___x_1514_);
lean_ctor_set(v___x_1516_, 1, v___x_1515_);
v___x_1517_ = lean_obj_once(&l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__3, &l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__3_once, _init_l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__3);
v___x_1518_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1518_, 0, v___x_1516_);
lean_ctor_set(v___x_1518_, 1, v___x_1517_);
v___x_1519_ = lean_nat_add(v___x_1487_, v_one_1484_);
lean_dec(v___x_1487_);
v___x_1520_ = l_Nat_reprFast(v___x_1519_);
lean_dec(v___x_1519_);
v___x_1521_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1521_, 0, v___x_1520_);
v___x_1522_ = l_Lean_MessageData_ofFormat(v___x_1521_);
v___x_1523_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1523_, 0, v___x_1518_);
lean_ctor_set(v___x_1523_, 1, v___x_1522_);
v___x_1524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1524_, 0, v___x_1523_);
lean_inc(v_tacticName_1471_);
v___x_1525_ = l_Lean_Meta_throwTacticEx___redArg(v_tacticName_1471_, v___x_1513_, v___x_1524_, v___y_1490_, v___y_1491_, v___y_1492_, v___y_1493_);
lean_dec_ref_known(v___x_1524_, 1);
if (lean_obj_tag(v___x_1525_) == 0)
{
lean_dec_ref_known(v___x_1525_, 1);
v_i_1474_ = v_n_1485_;
goto _start;
}
else
{
lean_dec(v_n_1485_);
lean_dec_ref(v_majorType_1472_);
lean_dec(v_tacticName_1471_);
lean_dec(v_mvarId_1470_);
lean_dec_ref(v_idx_1469_);
return v___x_1525_;
}
}
}
}
}
else
{
lean_object* v_a_1529_; lean_object* v___x_1531_; uint8_t v_isShared_1532_; uint8_t v_isSharedCheck_1536_; 
lean_dec(v___x_1487_);
lean_dec(v_n_1485_);
lean_dec_ref(v_majorType_1472_);
lean_dec(v_tacticName_1471_);
lean_dec(v_mvarId_1470_);
lean_dec_ref(v_idx_1469_);
v_a_1529_ = lean_ctor_get(v___x_1502_, 0);
v_isSharedCheck_1536_ = !lean_is_exclusive(v___x_1502_);
if (v_isSharedCheck_1536_ == 0)
{
v___x_1531_ = v___x_1502_;
v_isShared_1532_ = v_isSharedCheck_1536_;
goto v_resetjp_1530_;
}
else
{
lean_inc(v_a_1529_);
lean_dec(v___x_1502_);
v___x_1531_ = lean_box(0);
v_isShared_1532_ = v_isSharedCheck_1536_;
goto v_resetjp_1530_;
}
v_resetjp_1530_:
{
lean_object* v___x_1534_; 
if (v_isShared_1532_ == 0)
{
v___x_1534_ = v___x_1531_;
goto v_reusejp_1533_;
}
else
{
lean_object* v_reuseFailAlloc_1535_; 
v_reuseFailAlloc_1535_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1535_, 0, v_a_1529_);
v___x_1534_ = v_reuseFailAlloc_1535_;
goto v_reusejp_1533_;
}
v_reusejp_1533_:
{
return v___x_1534_;
}
}
}
}
}
}
}
v___jp_1537_:
{
uint8_t v___x_1542_; 
v___x_1542_ = lean_nat_dec_lt(v___x_1487_, v_idxPos_1467_);
if (v___x_1542_ == 0)
{
v___y_1490_ = v___y_1538_;
v___y_1491_ = v___y_1539_;
v___y_1492_ = v___y_1540_;
v___y_1493_ = v___y_1541_;
goto v___jp_1489_;
}
else
{
lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v_a_1545_; lean_object* v___x_1547_; uint8_t v_isShared_1548_; uint8_t v_isSharedCheck_1562_; 
v___x_1543_ = l_Lean_Expr_fvarId_x21(v_idx_1469_);
lean_inc(v_arg_1488_);
v___x_1544_ = l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2___redArg(v_arg_1488_, v___x_1543_, v___y_1539_);
v_a_1545_ = lean_ctor_get(v___x_1544_, 0);
v_isSharedCheck_1562_ = !lean_is_exclusive(v___x_1544_);
if (v_isSharedCheck_1562_ == 0)
{
v___x_1547_ = v___x_1544_;
v_isShared_1548_ = v_isSharedCheck_1562_;
goto v_resetjp_1546_;
}
else
{
lean_inc(v_a_1545_);
lean_dec(v___x_1544_);
v___x_1547_ = lean_box(0);
v_isShared_1548_ = v_isSharedCheck_1562_;
goto v_resetjp_1546_;
}
v_resetjp_1546_:
{
uint8_t v___x_1549_; 
v___x_1549_ = lean_unbox(v_a_1545_);
lean_dec(v_a_1545_);
if (v___x_1549_ == 0)
{
lean_del_object(v___x_1547_);
v___y_1490_ = v___y_1538_;
v___y_1491_ = v___y_1539_;
v___y_1492_ = v___y_1540_;
v___y_1493_ = v___y_1541_;
goto v___jp_1489_;
}
else
{
lean_object* v___x_1551_; 
lean_inc(v_mvarId_1470_);
if (v_isShared_1548_ == 0)
{
lean_ctor_set_tag(v___x_1547_, 1);
lean_ctor_set(v___x_1547_, 0, v_mvarId_1470_);
v___x_1551_ = v___x_1547_;
goto v_reusejp_1550_;
}
else
{
lean_object* v_reuseFailAlloc_1561_; 
v_reuseFailAlloc_1561_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1561_, 0, v_mvarId_1470_);
v___x_1551_ = v_reuseFailAlloc_1561_;
goto v_reusejp_1550_;
}
v_reusejp_1550_:
{
lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; lean_object* v___x_1560_; 
v___x_1552_ = lean_obj_once(&l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1, &l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1_once, _init_l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__1);
lean_inc_ref(v_idx_1469_);
v___x_1553_ = l_Lean_MessageData_ofExpr(v_idx_1469_);
v___x_1554_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1554_, 0, v___x_1552_);
lean_ctor_set(v___x_1554_, 1, v___x_1553_);
v___x_1555_ = lean_obj_once(&l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__5, &l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__5_once, _init_l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___closed__5);
v___x_1556_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1556_, 0, v___x_1554_);
lean_ctor_set(v___x_1556_, 1, v___x_1555_);
lean_inc_ref(v_majorType_1472_);
v___x_1557_ = l_Lean_indentExpr(v_majorType_1472_);
v___x_1558_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1558_, 0, v___x_1556_);
lean_ctor_set(v___x_1558_, 1, v___x_1557_);
v___x_1559_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1559_, 0, v___x_1558_);
lean_inc(v_tacticName_1471_);
v___x_1560_ = l_Lean_Meta_throwTacticEx___redArg(v_tacticName_1471_, v___x_1551_, v___x_1559_, v___y_1538_, v___y_1539_, v___y_1540_, v___y_1541_);
lean_dec_ref_known(v___x_1559_, 1);
if (lean_obj_tag(v___x_1560_) == 0)
{
lean_dec_ref_known(v___x_1560_, 1);
v___y_1490_ = v___y_1538_;
v___y_1491_ = v___y_1539_;
v___y_1492_ = v___y_1540_;
v___y_1493_ = v___y_1541_;
goto v___jp_1489_;
}
else
{
lean_dec(v___x_1487_);
lean_dec(v_n_1485_);
lean_dec_ref(v_majorType_1472_);
lean_dec(v_tacticName_1471_);
lean_dec(v_mvarId_1470_);
lean_dec_ref(v_idx_1469_);
return v___x_1560_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg___boxed(lean_object* v_majorTypeArgs_1575_, lean_object* v_idxPos_1576_, lean_object* v_recursorInfo_1577_, lean_object* v_idx_1578_, lean_object* v_mvarId_1579_, lean_object* v_tacticName_1580_, lean_object* v_majorType_1581_, lean_object* v_n_1582_, lean_object* v_i_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_){
_start:
{
lean_object* v_res_1589_; 
v_res_1589_ = l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg(v_majorTypeArgs_1575_, v_idxPos_1576_, v_recursorInfo_1577_, v_idx_1578_, v_mvarId_1579_, v_tacticName_1580_, v_majorType_1581_, v_n_1582_, v_i_1583_, v___y_1584_, v___y_1585_, v___y_1586_, v___y_1587_);
lean_dec(v___y_1587_);
lean_dec_ref(v___y_1586_);
lean_dec(v___y_1585_);
lean_dec_ref(v___y_1584_);
lean_dec(v_n_1582_);
lean_dec_ref(v_recursorInfo_1577_);
lean_dec(v_idxPos_1576_);
lean_dec_ref(v_majorTypeArgs_1575_);
return v_res_1589_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__1(void){
_start:
{
lean_object* v___x_1591_; lean_object* v___x_1592_; 
v___x_1591_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__0));
v___x_1592_ = l_Lean_stringToMessageData(v___x_1591_);
return v___x_1592_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__3(void){
_start:
{
lean_object* v___x_1594_; lean_object* v___x_1595_; 
v___x_1594_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__2));
v___x_1595_ = l_Lean_stringToMessageData(v___x_1594_);
return v___x_1595_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__5(void){
_start:
{
lean_object* v___x_1597_; lean_object* v___x_1598_; 
v___x_1597_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__4));
v___x_1598_ = l_Lean_stringToMessageData(v___x_1597_);
return v___x_1598_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4(lean_object* v_majorTypeArgs_1599_, lean_object* v_recursorInfo_1600_, lean_object* v_mvarId_1601_, lean_object* v_tacticName_1602_, lean_object* v_majorType_1603_, size_t v_sz_1604_, size_t v_i_1605_, lean_object* v_bs_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_){
_start:
{
uint8_t v___x_1612_; 
v___x_1612_ = lean_usize_dec_lt(v_i_1605_, v_sz_1604_);
if (v___x_1612_ == 0)
{
lean_object* v___x_1613_; 
lean_dec_ref(v_majorType_1603_);
lean_dec(v_tacticName_1602_);
lean_dec(v_mvarId_1601_);
v___x_1613_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1613_, 0, v_bs_1606_);
return v___x_1613_;
}
else
{
lean_object* v_v_1614_; lean_object* v___x_1615_; lean_object* v_bs_x27_1616_; lean_object* v_a_1618_; lean_object* v___x_1623_; uint8_t v___x_1624_; 
v_v_1614_ = lean_array_uget(v_bs_1606_, v_i_1605_);
v___x_1615_ = lean_unsigned_to_nat(0u);
v_bs_x27_1616_ = lean_array_uset(v_bs_1606_, v_i_1605_, v___x_1615_);
v___x_1623_ = lean_array_get_size(v_majorTypeArgs_1599_);
v___x_1624_ = lean_nat_dec_le(v___x_1623_, v_v_1614_);
if (v___x_1624_ == 0)
{
lean_object* v_idx_1625_; lean_object* v___y_1627_; lean_object* v___y_1628_; lean_object* v___y_1629_; lean_object* v___y_1630_; uint8_t v___x_1640_; 
v_idx_1625_ = lean_array_fget_borrowed(v_majorTypeArgs_1599_, v_v_1614_);
v___x_1640_ = l_Lean_Expr_isFVar(v_idx_1625_);
if (v___x_1640_ == 0)
{
lean_object* v___x_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; 
lean_inc(v_mvarId_1601_);
v___x_1641_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1641_, 0, v_mvarId_1601_);
v___x_1642_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__1);
lean_inc(v_idx_1625_);
v___x_1643_ = l_Lean_MessageData_ofExpr(v_idx_1625_);
v___x_1644_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1644_, 0, v___x_1642_);
lean_ctor_set(v___x_1644_, 1, v___x_1643_);
v___x_1645_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__3, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__3);
v___x_1646_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1646_, 0, v___x_1644_);
lean_ctor_set(v___x_1646_, 1, v___x_1645_);
lean_inc_ref(v_majorType_1603_);
v___x_1647_ = l_Lean_indentExpr(v_majorType_1603_);
v___x_1648_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1648_, 0, v___x_1646_);
lean_ctor_set(v___x_1648_, 1, v___x_1647_);
v___x_1649_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1649_, 0, v___x_1648_);
lean_inc(v_tacticName_1602_);
v___x_1650_ = l_Lean_Meta_throwTacticEx___redArg(v_tacticName_1602_, v___x_1641_, v___x_1649_, v___y_1607_, v___y_1608_, v___y_1609_, v___y_1610_);
lean_dec_ref_known(v___x_1649_, 1);
if (lean_obj_tag(v___x_1650_) == 0)
{
lean_dec_ref_known(v___x_1650_, 1);
v___y_1627_ = v___y_1607_;
v___y_1628_ = v___y_1608_;
v___y_1629_ = v___y_1609_;
v___y_1630_ = v___y_1610_;
goto v___jp_1626_;
}
else
{
lean_object* v_a_1651_; lean_object* v___x_1653_; uint8_t v_isShared_1654_; uint8_t v_isSharedCheck_1658_; 
lean_dec_ref(v_bs_x27_1616_);
lean_dec(v_v_1614_);
lean_dec_ref(v_majorType_1603_);
lean_dec(v_tacticName_1602_);
lean_dec(v_mvarId_1601_);
v_a_1651_ = lean_ctor_get(v___x_1650_, 0);
v_isSharedCheck_1658_ = !lean_is_exclusive(v___x_1650_);
if (v_isSharedCheck_1658_ == 0)
{
v___x_1653_ = v___x_1650_;
v_isShared_1654_ = v_isSharedCheck_1658_;
goto v_resetjp_1652_;
}
else
{
lean_inc(v_a_1651_);
lean_dec(v___x_1650_);
v___x_1653_ = lean_box(0);
v_isShared_1654_ = v_isSharedCheck_1658_;
goto v_resetjp_1652_;
}
v_resetjp_1652_:
{
lean_object* v___x_1656_; 
if (v_isShared_1654_ == 0)
{
v___x_1656_ = v___x_1653_;
goto v_reusejp_1655_;
}
else
{
lean_object* v_reuseFailAlloc_1657_; 
v_reuseFailAlloc_1657_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1657_, 0, v_a_1651_);
v___x_1656_ = v_reuseFailAlloc_1657_;
goto v_reusejp_1655_;
}
v_reusejp_1655_:
{
return v___x_1656_;
}
}
}
}
else
{
v___y_1627_ = v___y_1607_;
v___y_1628_ = v___y_1608_;
v___y_1629_ = v___y_1609_;
v___y_1630_ = v___y_1610_;
goto v___jp_1626_;
}
v___jp_1626_:
{
lean_object* v___x_1631_; 
lean_inc_ref(v_majorType_1603_);
lean_inc(v_tacticName_1602_);
lean_inc(v_mvarId_1601_);
lean_inc(v_idx_1625_);
v___x_1631_ = l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg(v_majorTypeArgs_1599_, v_v_1614_, v_recursorInfo_1600_, v_idx_1625_, v_mvarId_1601_, v_tacticName_1602_, v_majorType_1603_, v___x_1623_, v___x_1623_, v___y_1627_, v___y_1628_, v___y_1629_, v___y_1630_);
lean_dec(v_v_1614_);
if (lean_obj_tag(v___x_1631_) == 0)
{
lean_dec_ref_known(v___x_1631_, 1);
lean_inc(v_idx_1625_);
v_a_1618_ = v_idx_1625_;
goto v___jp_1617_;
}
else
{
lean_object* v_a_1632_; lean_object* v___x_1634_; uint8_t v_isShared_1635_; uint8_t v_isSharedCheck_1639_; 
lean_dec_ref(v_bs_x27_1616_);
lean_dec_ref(v_majorType_1603_);
lean_dec(v_tacticName_1602_);
lean_dec(v_mvarId_1601_);
v_a_1632_ = lean_ctor_get(v___x_1631_, 0);
v_isSharedCheck_1639_ = !lean_is_exclusive(v___x_1631_);
if (v_isSharedCheck_1639_ == 0)
{
v___x_1634_ = v___x_1631_;
v_isShared_1635_ = v_isSharedCheck_1639_;
goto v_resetjp_1633_;
}
else
{
lean_inc(v_a_1632_);
lean_dec(v___x_1631_);
v___x_1634_ = lean_box(0);
v_isShared_1635_ = v_isSharedCheck_1639_;
goto v_resetjp_1633_;
}
v_resetjp_1633_:
{
lean_object* v___x_1637_; 
if (v_isShared_1635_ == 0)
{
v___x_1637_ = v___x_1634_;
goto v_reusejp_1636_;
}
else
{
lean_object* v_reuseFailAlloc_1638_; 
v_reuseFailAlloc_1638_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1638_, 0, v_a_1632_);
v___x_1637_ = v_reuseFailAlloc_1638_;
goto v_reusejp_1636_;
}
v_reusejp_1636_:
{
return v___x_1637_;
}
}
}
}
}
else
{
lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; 
lean_dec(v_v_1614_);
lean_inc(v_mvarId_1601_);
v___x_1659_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1659_, 0, v_mvarId_1601_);
v___x_1660_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__5, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__5);
lean_inc_ref(v_majorType_1603_);
v___x_1661_ = l_Lean_indentExpr(v_majorType_1603_);
v___x_1662_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1662_, 0, v___x_1660_);
lean_ctor_set(v___x_1662_, 1, v___x_1661_);
v___x_1663_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1663_, 0, v___x_1662_);
lean_inc(v_tacticName_1602_);
v___x_1664_ = l_Lean_Meta_throwTacticEx___redArg(v_tacticName_1602_, v___x_1659_, v___x_1663_, v___y_1607_, v___y_1608_, v___y_1609_, v___y_1610_);
lean_dec_ref_known(v___x_1663_, 1);
if (lean_obj_tag(v___x_1664_) == 0)
{
lean_object* v_a_1665_; 
v_a_1665_ = lean_ctor_get(v___x_1664_, 0);
lean_inc(v_a_1665_);
lean_dec_ref_known(v___x_1664_, 1);
v_a_1618_ = v_a_1665_;
goto v___jp_1617_;
}
else
{
lean_object* v_a_1666_; lean_object* v___x_1668_; uint8_t v_isShared_1669_; uint8_t v_isSharedCheck_1673_; 
lean_dec_ref(v_bs_x27_1616_);
lean_dec_ref(v_majorType_1603_);
lean_dec(v_tacticName_1602_);
lean_dec(v_mvarId_1601_);
v_a_1666_ = lean_ctor_get(v___x_1664_, 0);
v_isSharedCheck_1673_ = !lean_is_exclusive(v___x_1664_);
if (v_isSharedCheck_1673_ == 0)
{
v___x_1668_ = v___x_1664_;
v_isShared_1669_ = v_isSharedCheck_1673_;
goto v_resetjp_1667_;
}
else
{
lean_inc(v_a_1666_);
lean_dec(v___x_1664_);
v___x_1668_ = lean_box(0);
v_isShared_1669_ = v_isSharedCheck_1673_;
goto v_resetjp_1667_;
}
v_resetjp_1667_:
{
lean_object* v___x_1671_; 
if (v_isShared_1669_ == 0)
{
v___x_1671_ = v___x_1668_;
goto v_reusejp_1670_;
}
else
{
lean_object* v_reuseFailAlloc_1672_; 
v_reuseFailAlloc_1672_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1672_, 0, v_a_1666_);
v___x_1671_ = v_reuseFailAlloc_1672_;
goto v_reusejp_1670_;
}
v_reusejp_1670_:
{
return v___x_1671_;
}
}
}
}
v___jp_1617_:
{
size_t v___x_1619_; size_t v___x_1620_; lean_object* v___x_1621_; 
v___x_1619_ = ((size_t)1ULL);
v___x_1620_ = lean_usize_add(v_i_1605_, v___x_1619_);
v___x_1621_ = lean_array_uset(v_bs_x27_1616_, v_i_1605_, v_a_1618_);
v_i_1605_ = v___x_1620_;
v_bs_1606_ = v___x_1621_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___boxed(lean_object* v_majorTypeArgs_1674_, lean_object* v_recursorInfo_1675_, lean_object* v_mvarId_1676_, lean_object* v_tacticName_1677_, lean_object* v_majorType_1678_, lean_object* v_sz_1679_, lean_object* v_i_1680_, lean_object* v_bs_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_, lean_object* v___y_1686_){
_start:
{
size_t v_sz_boxed_1687_; size_t v_i_boxed_1688_; lean_object* v_res_1689_; 
v_sz_boxed_1687_ = lean_unbox_usize(v_sz_1679_);
lean_dec(v_sz_1679_);
v_i_boxed_1688_ = lean_unbox_usize(v_i_1680_);
lean_dec(v_i_1680_);
v_res_1689_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4(v_majorTypeArgs_1674_, v_recursorInfo_1675_, v_mvarId_1676_, v_tacticName_1677_, v_majorType_1678_, v_sz_boxed_1687_, v_i_boxed_1688_, v_bs_1681_, v___y_1682_, v___y_1683_, v___y_1684_, v___y_1685_);
lean_dec(v___y_1685_);
lean_dec_ref(v___y_1684_);
lean_dec(v___y_1683_);
lean_dec_ref(v___y_1682_);
lean_dec_ref(v_recursorInfo_1675_);
lean_dec_ref(v_majorTypeArgs_1674_);
return v_res_1689_;
}
}
static lean_object* _init_l_Lean_Meta_getMajorTypeIndices___closed__0(void){
_start:
{
lean_object* v___x_1690_; lean_object* v_dummy_1691_; 
v___x_1690_ = lean_box(0);
v_dummy_1691_ = l_Lean_Expr_sort___override(v___x_1690_);
return v_dummy_1691_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMajorTypeIndices(lean_object* v_mvarId_1692_, lean_object* v_tacticName_1693_, lean_object* v_recursorInfo_1694_, lean_object* v_majorType_1695_, lean_object* v_a_1696_, lean_object* v_a_1697_, lean_object* v_a_1698_, lean_object* v_a_1699_){
_start:
{
lean_object* v_indicesPos_1701_; lean_object* v_nargs_1702_; lean_object* v_dummy_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v_majorTypeArgs_1707_; lean_object* v___x_1708_; size_t v_sz_1709_; size_t v___x_1710_; lean_object* v___x_1711_; 
v_indicesPos_1701_ = lean_ctor_get(v_recursorInfo_1694_, 6);
v_nargs_1702_ = l_Lean_Expr_getAppNumArgs(v_majorType_1695_);
v_dummy_1703_ = lean_obj_once(&l_Lean_Meta_getMajorTypeIndices___closed__0, &l_Lean_Meta_getMajorTypeIndices___closed__0_once, _init_l_Lean_Meta_getMajorTypeIndices___closed__0);
lean_inc(v_nargs_1702_);
v___x_1704_ = lean_mk_array(v_nargs_1702_, v_dummy_1703_);
v___x_1705_ = lean_unsigned_to_nat(1u);
v___x_1706_ = lean_nat_sub(v_nargs_1702_, v___x_1705_);
lean_dec(v_nargs_1702_);
lean_inc_ref(v_majorType_1695_);
v_majorTypeArgs_1707_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_majorType_1695_, v___x_1704_, v___x_1706_);
lean_inc(v_indicesPos_1701_);
v___x_1708_ = lean_array_mk(v_indicesPos_1701_);
v_sz_1709_ = lean_array_size(v___x_1708_);
v___x_1710_ = ((size_t)0ULL);
v___x_1711_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4(v_majorTypeArgs_1707_, v_recursorInfo_1694_, v_mvarId_1692_, v_tacticName_1693_, v_majorType_1695_, v_sz_1709_, v___x_1710_, v___x_1708_, v_a_1696_, v_a_1697_, v_a_1698_, v_a_1699_);
lean_dec_ref(v_recursorInfo_1694_);
lean_dec_ref(v_majorTypeArgs_1707_);
return v___x_1711_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMajorTypeIndices___boxed(lean_object* v_mvarId_1712_, lean_object* v_tacticName_1713_, lean_object* v_recursorInfo_1714_, lean_object* v_majorType_1715_, lean_object* v_a_1716_, lean_object* v_a_1717_, lean_object* v_a_1718_, lean_object* v_a_1719_, lean_object* v_a_1720_){
_start:
{
lean_object* v_res_1721_; 
v_res_1721_ = l_Lean_Meta_getMajorTypeIndices(v_mvarId_1712_, v_tacticName_1713_, v_recursorInfo_1714_, v_majorType_1715_, v_a_1716_, v_a_1717_, v_a_1718_, v_a_1719_);
lean_dec(v_a_1719_);
lean_dec_ref(v_a_1718_);
lean_dec(v_a_1717_);
lean_dec_ref(v_a_1716_);
return v_res_1721_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3(lean_object* v_majorTypeArgs_1722_, lean_object* v_idxPos_1723_, lean_object* v_recursorInfo_1724_, lean_object* v_idx_1725_, lean_object* v_mvarId_1726_, lean_object* v_tacticName_1727_, lean_object* v_majorType_1728_, lean_object* v_n_1729_, lean_object* v_i_1730_, lean_object* v_a_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_){
_start:
{
lean_object* v___x_1737_; 
v___x_1737_ = l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___redArg(v_majorTypeArgs_1722_, v_idxPos_1723_, v_recursorInfo_1724_, v_idx_1725_, v_mvarId_1726_, v_tacticName_1727_, v_majorType_1728_, v_n_1729_, v_i_1730_, v___y_1732_, v___y_1733_, v___y_1734_, v___y_1735_);
return v___x_1737_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3___boxed(lean_object* v_majorTypeArgs_1738_, lean_object* v_idxPos_1739_, lean_object* v_recursorInfo_1740_, lean_object* v_idx_1741_, lean_object* v_mvarId_1742_, lean_object* v_tacticName_1743_, lean_object* v_majorType_1744_, lean_object* v_n_1745_, lean_object* v_i_1746_, lean_object* v_a_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_, lean_object* v___y_1751_, lean_object* v___y_1752_){
_start:
{
lean_object* v_res_1753_; 
v_res_1753_ = l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_getMajorTypeIndices_spec__3(v_majorTypeArgs_1738_, v_idxPos_1739_, v_recursorInfo_1740_, v_idx_1741_, v_mvarId_1742_, v_tacticName_1743_, v_majorType_1744_, v_n_1745_, v_i_1746_, v_a_1747_, v___y_1748_, v___y_1749_, v___y_1750_, v___y_1751_);
lean_dec(v___y_1751_);
lean_dec_ref(v___y_1750_);
lean_dec(v___y_1749_);
lean_dec_ref(v___y_1748_);
lean_dec(v_n_1745_);
lean_dec_ref(v_recursorInfo_1740_);
lean_dec(v_idxPos_1739_);
lean_dec_ref(v_majorTypeArgs_1738_);
return v_res_1753_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1___redArg(lean_object* v_name_1754_, lean_object* v_msg_1755_, lean_object* v___y_1756_, lean_object* v___y_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_){
_start:
{
lean_object* v_ref_1761_; lean_object* v_msg_1762_; lean_object* v___x_1763_; lean_object* v_a_1764_; lean_object* v___x_1766_; uint8_t v_isShared_1767_; uint8_t v_isSharedCheck_1772_; 
v_ref_1761_ = lean_ctor_get(v___y_1758_, 2);
v_msg_1762_ = l_Lean_MessageData_tagWithErrorName(v_msg_1755_, v_name_1754_);
v___x_1763_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1_spec__2(v_msg_1762_, v___y_1756_, v___y_1757_, v___y_1758_, v___y_1759_);
v_a_1764_ = lean_ctor_get(v___x_1763_, 0);
v_isSharedCheck_1772_ = !lean_is_exclusive(v___x_1763_);
if (v_isSharedCheck_1772_ == 0)
{
v___x_1766_ = v___x_1763_;
v_isShared_1767_ = v_isSharedCheck_1772_;
goto v_resetjp_1765_;
}
else
{
lean_inc(v_a_1764_);
lean_dec(v___x_1763_);
v___x_1766_ = lean_box(0);
v_isShared_1767_ = v_isSharedCheck_1772_;
goto v_resetjp_1765_;
}
v_resetjp_1765_:
{
lean_object* v___x_1768_; lean_object* v___x_1770_; 
lean_inc(v_ref_1761_);
v___x_1768_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1768_, 0, v_ref_1761_);
lean_ctor_set(v___x_1768_, 1, v_a_1764_);
if (v_isShared_1767_ == 0)
{
lean_ctor_set_tag(v___x_1766_, 1);
lean_ctor_set(v___x_1766_, 0, v___x_1768_);
v___x_1770_ = v___x_1766_;
goto v_reusejp_1769_;
}
else
{
lean_object* v_reuseFailAlloc_1771_; 
v_reuseFailAlloc_1771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1771_, 0, v___x_1768_);
v___x_1770_ = v_reuseFailAlloc_1771_;
goto v_reusejp_1769_;
}
v_reusejp_1769_:
{
return v___x_1770_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1___redArg___boxed(lean_object* v_name_1773_, lean_object* v_msg_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_){
_start:
{
lean_object* v_res_1780_; 
v_res_1780_ = l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1___redArg(v_name_1773_, v_msg_1774_, v___y_1775_, v___y_1776_, v___y_1777_, v___y_1778_);
lean_dec(v___y_1778_);
lean_dec_ref(v___y_1777_);
lean_dec(v___y_1776_);
lean_dec_ref(v___y_1775_);
return v_res_1780_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Meta_mkRecursorAppPrefix_spec__0(lean_object* v_a_1781_, lean_object* v___x_1782_, lean_object* v_mvarId_1783_, lean_object* v_tacticName_1784_, lean_object* v_x_1785_, lean_object* v_x_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_, lean_object* v___y_1790_){
_start:
{
if (lean_obj_tag(v_x_1786_) == 0)
{
lean_object* v___x_1792_; 
lean_dec(v_tacticName_1784_);
lean_dec(v_mvarId_1783_);
lean_dec(v_a_1781_);
v___x_1792_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1792_, 0, v_x_1785_);
return v___x_1792_;
}
else
{
lean_object* v_head_1793_; 
v_head_1793_ = lean_ctor_get(v_x_1786_, 0);
lean_inc(v_head_1793_);
if (lean_obj_tag(v_head_1793_) == 0)
{
lean_object* v_tail_1794_; lean_object* v_fst_1795_; lean_object* v___x_1797_; uint8_t v_isShared_1798_; uint8_t v_isSharedCheck_1806_; 
v_tail_1794_ = lean_ctor_get(v_x_1786_, 1);
lean_inc(v_tail_1794_);
lean_dec_ref_known(v_x_1786_, 2);
v_fst_1795_ = lean_ctor_get(v_x_1785_, 0);
v_isSharedCheck_1806_ = !lean_is_exclusive(v_x_1785_);
if (v_isSharedCheck_1806_ == 0)
{
lean_object* v_unused_1807_; 
v_unused_1807_ = lean_ctor_get(v_x_1785_, 1);
lean_dec(v_unused_1807_);
v___x_1797_ = v_x_1785_;
v_isShared_1798_ = v_isSharedCheck_1806_;
goto v_resetjp_1796_;
}
else
{
lean_inc(v_fst_1795_);
lean_dec(v_x_1785_);
v___x_1797_ = lean_box(0);
v_isShared_1798_ = v_isSharedCheck_1806_;
goto v_resetjp_1796_;
}
v_resetjp_1796_:
{
lean_object* v___x_1799_; uint8_t v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1803_; 
lean_inc(v_a_1781_);
v___x_1799_ = lean_array_push(v_fst_1795_, v_a_1781_);
v___x_1800_ = 1;
v___x_1801_ = lean_box(v___x_1800_);
if (v_isShared_1798_ == 0)
{
lean_ctor_set(v___x_1797_, 1, v___x_1801_);
lean_ctor_set(v___x_1797_, 0, v___x_1799_);
v___x_1803_ = v___x_1797_;
goto v_reusejp_1802_;
}
else
{
lean_object* v_reuseFailAlloc_1805_; 
v_reuseFailAlloc_1805_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1805_, 0, v___x_1799_);
lean_ctor_set(v_reuseFailAlloc_1805_, 1, v___x_1801_);
v___x_1803_ = v_reuseFailAlloc_1805_;
goto v_reusejp_1802_;
}
v_reusejp_1802_:
{
v_x_1785_ = v___x_1803_;
v_x_1786_ = v_tail_1794_;
goto _start;
}
}
}
else
{
lean_object* v_tail_1808_; lean_object* v_fst_1809_; lean_object* v_snd_1810_; lean_object* v___x_1812_; uint8_t v_isShared_1813_; uint8_t v_isSharedCheck_1834_; 
v_tail_1808_ = lean_ctor_get(v_x_1786_, 1);
lean_inc(v_tail_1808_);
lean_dec_ref_known(v_x_1786_, 2);
v_fst_1809_ = lean_ctor_get(v_x_1785_, 0);
v_snd_1810_ = lean_ctor_get(v_x_1785_, 1);
v_isSharedCheck_1834_ = !lean_is_exclusive(v_x_1785_);
if (v_isSharedCheck_1834_ == 0)
{
v___x_1812_ = v_x_1785_;
v_isShared_1813_ = v_isSharedCheck_1834_;
goto v_resetjp_1811_;
}
else
{
lean_inc(v_snd_1810_);
lean_inc(v_fst_1809_);
lean_dec(v_x_1785_);
v___x_1812_ = lean_box(0);
v_isShared_1813_ = v_isSharedCheck_1834_;
goto v_resetjp_1811_;
}
v_resetjp_1811_:
{
lean_object* v_idx_1814_; lean_object* v___x_1816_; uint8_t v_isShared_1817_; uint8_t v_isSharedCheck_1833_; 
v_idx_1814_ = lean_ctor_get(v_head_1793_, 0);
v_isSharedCheck_1833_ = !lean_is_exclusive(v_head_1793_);
if (v_isSharedCheck_1833_ == 0)
{
v___x_1816_ = v_head_1793_;
v_isShared_1817_ = v_isSharedCheck_1833_;
goto v_resetjp_1815_;
}
else
{
lean_inc(v_idx_1814_);
lean_dec(v_head_1793_);
v___x_1816_ = lean_box(0);
v_isShared_1817_ = v_isSharedCheck_1833_;
goto v_resetjp_1815_;
}
v_resetjp_1815_:
{
lean_object* v___x_1818_; uint8_t v___x_1819_; 
v___x_1818_ = lean_array_get_size(v___x_1782_);
v___x_1819_ = lean_nat_dec_le(v___x_1818_, v_idx_1814_);
if (v___x_1819_ == 0)
{
lean_object* v___x_1820_; lean_object* v___x_1821_; lean_object* v___x_1823_; 
lean_del_object(v___x_1816_);
v___x_1820_ = lean_array_fget_borrowed(v___x_1782_, v_idx_1814_);
lean_dec(v_idx_1814_);
lean_inc(v___x_1820_);
v___x_1821_ = lean_array_push(v_fst_1809_, v___x_1820_);
if (v_isShared_1813_ == 0)
{
lean_ctor_set(v___x_1812_, 0, v___x_1821_);
v___x_1823_ = v___x_1812_;
goto v_reusejp_1822_;
}
else
{
lean_object* v_reuseFailAlloc_1825_; 
v_reuseFailAlloc_1825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1825_, 0, v___x_1821_);
lean_ctor_set(v_reuseFailAlloc_1825_, 1, v_snd_1810_);
v___x_1823_ = v_reuseFailAlloc_1825_;
goto v_reusejp_1822_;
}
v_reusejp_1822_:
{
v_x_1785_ = v___x_1823_;
v_x_1786_ = v_tail_1808_;
goto _start;
}
}
else
{
lean_object* v___x_1827_; 
lean_dec(v_idx_1814_);
lean_del_object(v___x_1812_);
lean_dec(v_snd_1810_);
lean_dec(v_fst_1809_);
lean_inc(v_mvarId_1783_);
if (v_isShared_1817_ == 0)
{
lean_ctor_set(v___x_1816_, 0, v_mvarId_1783_);
v___x_1827_ = v___x_1816_;
goto v_reusejp_1826_;
}
else
{
lean_object* v_reuseFailAlloc_1832_; 
v_reuseFailAlloc_1832_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1832_, 0, v_mvarId_1783_);
v___x_1827_ = v_reuseFailAlloc_1832_;
goto v_reusejp_1826_;
}
v_reusejp_1826_:
{
lean_object* v___x_1828_; lean_object* v___x_1829_; 
v___x_1828_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__9);
lean_inc(v_tacticName_1784_);
v___x_1829_ = l_Lean_Meta_throwTacticEx___redArg(v_tacticName_1784_, v___x_1827_, v___x_1828_, v___y_1787_, v___y_1788_, v___y_1789_, v___y_1790_);
if (lean_obj_tag(v___x_1829_) == 0)
{
lean_object* v_a_1830_; 
v_a_1830_ = lean_ctor_get(v___x_1829_, 0);
lean_inc(v_a_1830_);
lean_dec_ref_known(v___x_1829_, 1);
v_x_1785_ = v_a_1830_;
v_x_1786_ = v_tail_1808_;
goto _start;
}
else
{
lean_dec(v_tail_1808_);
lean_dec(v_tacticName_1784_);
lean_dec(v_mvarId_1783_);
lean_dec(v_a_1781_);
return v___x_1829_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Meta_mkRecursorAppPrefix_spec__0___boxed(lean_object* v_a_1835_, lean_object* v___x_1836_, lean_object* v_mvarId_1837_, lean_object* v_tacticName_1838_, lean_object* v_x_1839_, lean_object* v_x_1840_, lean_object* v___y_1841_, lean_object* v___y_1842_, lean_object* v___y_1843_, lean_object* v___y_1844_, lean_object* v___y_1845_){
_start:
{
lean_object* v_res_1846_; 
v_res_1846_ = l_List_foldlM___at___00Lean_Meta_mkRecursorAppPrefix_spec__0(v_a_1835_, v___x_1836_, v_mvarId_1837_, v_tacticName_1838_, v_x_1839_, v_x_1840_, v___y_1841_, v___y_1842_, v___y_1843_, v___y_1844_);
lean_dec(v___y_1844_);
lean_dec_ref(v___y_1843_);
lean_dec(v___y_1842_);
lean_dec_ref(v___y_1841_);
lean_dec_ref(v___x_1836_);
return v_res_1846_;
}
}
static lean_object* _init_l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__8(void){
_start:
{
lean_object* v___x_1862_; lean_object* v___x_1863_; 
v___x_1862_ = ((lean_object*)(l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__7));
v___x_1863_ = l_Lean_stringToMessageData(v___x_1862_);
return v___x_1863_;
}
}
static lean_object* _init_l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__10(void){
_start:
{
lean_object* v___x_1865_; lean_object* v___x_1866_; 
v___x_1865_ = ((lean_object*)(l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__9));
v___x_1866_ = l_Lean_stringToMessageData(v___x_1865_);
return v___x_1866_;
}
}
static lean_object* _init_l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__13(void){
_start:
{
lean_object* v___x_1870_; lean_object* v___x_1871_; 
v___x_1870_ = ((lean_object*)(l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__12));
v___x_1871_ = l_Lean_MessageData_ofFormat(v___x_1870_);
return v___x_1871_;
}
}
static lean_object* _init_l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__14(void){
_start:
{
lean_object* v___x_1872_; lean_object* v___x_1873_; 
v___x_1872_ = lean_obj_once(&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__13, &l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__13_once, _init_l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__13);
v___x_1873_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1873_, 0, v___x_1872_);
return v___x_1873_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2(lean_object* v_recursorInfo_1874_, lean_object* v_a_1875_, lean_object* v_mvarId_1876_, lean_object* v_tacticName_1877_, lean_object* v_indices_1878_, lean_object* v_a_1879_, lean_object* v_major_1880_, lean_object* v_x_1881_, lean_object* v_x_1882_, lean_object* v_x_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_){
_start:
{
if (lean_obj_tag(v_x_1881_) == 5)
{
lean_object* v_fn_1889_; lean_object* v_arg_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; 
v_fn_1889_ = lean_ctor_get(v_x_1881_, 0);
lean_inc_ref(v_fn_1889_);
v_arg_1890_ = lean_ctor_get(v_x_1881_, 1);
lean_inc_ref(v_arg_1890_);
lean_dec_ref_known(v_x_1881_, 2);
v___x_1891_ = lean_array_set(v_x_1882_, v_x_1883_, v_arg_1890_);
v___x_1892_ = lean_unsigned_to_nat(1u);
v___x_1893_ = lean_nat_sub(v_x_1883_, v___x_1892_);
lean_dec(v_x_1883_);
v_x_1881_ = v_fn_1889_;
v_x_1882_ = v___x_1891_;
v_x_1883_ = v___x_1893_;
goto _start;
}
else
{
lean_dec(v_x_1883_);
if (lean_obj_tag(v_x_1881_) == 4)
{
lean_object* v_us_1895_; lean_object* v_recursorName_1896_; lean_object* v_univLevelPos_1897_; uint8_t v_depElim_1898_; lean_object* v_paramsPos_1899_; lean_object* v___x_1900_; uint8_t v___x_1901_; lean_object* v___y_1903_; lean_object* v_motive_1904_; lean_object* v___y_1905_; lean_object* v___y_1906_; lean_object* v___y_1907_; lean_object* v___y_1908_; lean_object* v___x_1921_; lean_object* v___x_1922_; 
v_us_1895_ = lean_ctor_get(v_x_1881_, 1);
lean_inc(v_us_1895_);
lean_dec_ref_known(v_x_1881_, 2);
v_recursorName_1896_ = lean_ctor_get(v_recursorInfo_1874_, 0);
lean_inc(v_recursorName_1896_);
v_univLevelPos_1897_ = lean_ctor_get(v_recursorInfo_1874_, 2);
lean_inc(v_univLevelPos_1897_);
v_depElim_1898_ = lean_ctor_get_uint8(v_recursorInfo_1874_, sizeof(void*)*8);
v_paramsPos_1899_ = lean_ctor_get(v_recursorInfo_1874_, 5);
lean_inc(v_paramsPos_1899_);
lean_dec_ref(v_recursorInfo_1874_);
v___x_1900_ = lean_array_mk(v_us_1895_);
v___x_1901_ = 0;
v___x_1921_ = ((lean_object*)(l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__1));
lean_inc(v_tacticName_1877_);
lean_inc(v_mvarId_1876_);
lean_inc(v_a_1875_);
v___x_1922_ = l_List_foldlM___at___00Lean_Meta_mkRecursorAppPrefix_spec__0(v_a_1875_, v___x_1900_, v_mvarId_1876_, v_tacticName_1877_, v___x_1921_, v_univLevelPos_1897_, v___y_1884_, v___y_1885_, v___y_1886_, v___y_1887_);
lean_dec_ref(v___x_1900_);
if (lean_obj_tag(v___x_1922_) == 0)
{
lean_object* v_a_1923_; lean_object* v_fst_1924_; lean_object* v_snd_1925_; lean_object* v___x_1927_; uint8_t v_isShared_1928_; uint8_t v_isSharedCheck_1971_; 
v_a_1923_ = lean_ctor_get(v___x_1922_, 0);
lean_inc(v_a_1923_);
lean_dec_ref_known(v___x_1922_, 1);
v_fst_1924_ = lean_ctor_get(v_a_1923_, 0);
v_snd_1925_ = lean_ctor_get(v_a_1923_, 1);
v_isSharedCheck_1971_ = !lean_is_exclusive(v_a_1923_);
if (v_isSharedCheck_1971_ == 0)
{
v___x_1927_ = v_a_1923_;
v_isShared_1928_ = v_isSharedCheck_1971_;
goto v_resetjp_1926_;
}
else
{
lean_inc(v_snd_1925_);
lean_inc(v_fst_1924_);
lean_dec(v_a_1923_);
v___x_1927_ = lean_box(0);
v_isShared_1928_ = v_isSharedCheck_1971_;
goto v_resetjp_1926_;
}
v_resetjp_1926_:
{
lean_object* v___y_1930_; lean_object* v___y_1931_; lean_object* v___y_1932_; lean_object* v___y_1933_; uint8_t v___x_1949_; 
v___x_1949_ = lean_unbox(v_snd_1925_);
lean_dec(v_snd_1925_);
if (v___x_1949_ == 0)
{
uint8_t v___x_1950_; 
v___x_1950_ = l_Lean_Level_isZero(v_a_1875_);
lean_dec(v_a_1875_);
if (v___x_1950_ == 0)
{
lean_object* v___x_1951_; lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1956_; 
lean_dec(v_fst_1924_);
lean_dec(v_paramsPos_1899_);
lean_dec_ref(v_x_1882_);
lean_dec_ref(v_major_1880_);
lean_dec_ref(v_a_1879_);
v___x_1951_ = ((lean_object*)(l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__6));
v___x_1952_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1952_, 0, v_mvarId_1876_);
v___x_1953_ = lean_obj_once(&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__8, &l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__8_once, _init_l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__8);
v___x_1954_ = l_Lean_MessageData_ofName(v_recursorName_1896_);
if (v_isShared_1928_ == 0)
{
lean_ctor_set_tag(v___x_1927_, 7);
lean_ctor_set(v___x_1927_, 1, v___x_1954_);
lean_ctor_set(v___x_1927_, 0, v___x_1953_);
v___x_1956_ = v___x_1927_;
goto v_reusejp_1955_;
}
else
{
lean_object* v_reuseFailAlloc_1970_; 
v_reuseFailAlloc_1970_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1970_, 0, v___x_1953_);
lean_ctor_set(v_reuseFailAlloc_1970_, 1, v___x_1954_);
v___x_1956_ = v_reuseFailAlloc_1970_;
goto v_reusejp_1955_;
}
v_reusejp_1955_:
{
lean_object* v___x_1957_; lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v_a_1962_; lean_object* v___x_1964_; uint8_t v_isShared_1965_; uint8_t v_isSharedCheck_1969_; 
v___x_1957_ = lean_obj_once(&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__10, &l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__10_once, _init_l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__10);
v___x_1958_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1958_, 0, v___x_1956_);
lean_ctor_set(v___x_1958_, 1, v___x_1957_);
v___x_1959_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1959_, 0, v___x_1958_);
v___x_1960_ = l_Lean_Meta_mkTacticExMsg(v_tacticName_1877_, v___x_1952_, v___x_1959_);
lean_dec_ref_known(v___x_1959_, 1);
v___x_1961_ = l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1___redArg(v___x_1951_, v___x_1960_, v___y_1884_, v___y_1885_, v___y_1886_, v___y_1887_);
v_a_1962_ = lean_ctor_get(v___x_1961_, 0);
v_isSharedCheck_1969_ = !lean_is_exclusive(v___x_1961_);
if (v_isSharedCheck_1969_ == 0)
{
v___x_1964_ = v___x_1961_;
v_isShared_1965_ = v_isSharedCheck_1969_;
goto v_resetjp_1963_;
}
else
{
lean_inc(v_a_1962_);
lean_dec(v___x_1961_);
v___x_1964_ = lean_box(0);
v_isShared_1965_ = v_isSharedCheck_1969_;
goto v_resetjp_1963_;
}
v_resetjp_1963_:
{
lean_object* v___x_1967_; 
if (v_isShared_1965_ == 0)
{
v___x_1967_ = v___x_1964_;
goto v_reusejp_1966_;
}
else
{
lean_object* v_reuseFailAlloc_1968_; 
v_reuseFailAlloc_1968_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1968_, 0, v_a_1962_);
v___x_1967_ = v_reuseFailAlloc_1968_;
goto v_reusejp_1966_;
}
v_reusejp_1966_:
{
return v___x_1967_;
}
}
}
}
else
{
lean_del_object(v___x_1927_);
lean_dec(v_tacticName_1877_);
v___y_1930_ = v___y_1884_;
v___y_1931_ = v___y_1885_;
v___y_1932_ = v___y_1886_;
v___y_1933_ = v___y_1887_;
goto v___jp_1929_;
}
}
else
{
lean_del_object(v___x_1927_);
lean_dec(v_tacticName_1877_);
lean_dec(v_a_1875_);
v___y_1930_ = v___y_1884_;
v___y_1931_ = v___y_1885_;
v___y_1932_ = v___y_1886_;
v___y_1933_ = v___y_1887_;
goto v___jp_1929_;
}
v___jp_1929_:
{
lean_object* v___x_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; 
v___x_1934_ = lean_array_to_list(v_fst_1924_);
v___x_1935_ = l_Lean_mkConst(v_recursorName_1896_, v___x_1934_);
v___x_1936_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams(v_mvarId_1876_, v_x_1882_, v_paramsPos_1899_, v___x_1935_, v___y_1930_, v___y_1931_, v___y_1932_, v___y_1933_);
lean_dec_ref(v_x_1882_);
if (lean_obj_tag(v___x_1936_) == 0)
{
if (v_depElim_1898_ == 0)
{
lean_object* v_a_1937_; 
lean_dec_ref(v_major_1880_);
v_a_1937_ = lean_ctor_get(v___x_1936_, 0);
lean_inc(v_a_1937_);
lean_dec_ref_known(v___x_1936_, 1);
v___y_1903_ = v_a_1937_;
v_motive_1904_ = v_a_1879_;
v___y_1905_ = v___y_1930_;
v___y_1906_ = v___y_1931_;
v___y_1907_ = v___y_1932_;
v___y_1908_ = v___y_1933_;
goto v___jp_1902_;
}
else
{
lean_object* v_a_1938_; lean_object* v___x_1939_; 
v_a_1938_ = lean_ctor_get(v___x_1936_, 0);
lean_inc(v_a_1938_);
lean_dec_ref_known(v___x_1936_, 1);
lean_inc(v___y_1933_);
lean_inc_ref(v___y_1932_);
lean_inc(v___y_1931_);
lean_inc_ref(v___y_1930_);
lean_inc_ref(v_major_1880_);
v___x_1939_ = lean_infer_type(v_major_1880_, v___y_1930_, v___y_1931_, v___y_1932_, v___y_1933_);
if (lean_obj_tag(v___x_1939_) == 0)
{
lean_object* v_a_1940_; lean_object* v___x_1941_; lean_object* v___x_1942_; lean_object* v___x_1943_; lean_object* v___x_1944_; 
v_a_1940_ = lean_ctor_get(v___x_1939_, 0);
lean_inc(v_a_1940_);
lean_dec_ref_known(v___x_1939_, 1);
v___x_1941_ = lean_unsigned_to_nat(1u);
v___x_1942_ = lean_mk_empty_array_with_capacity(v___x_1941_);
v___x_1943_ = lean_array_push(v___x_1942_, v_major_1880_);
v___x_1944_ = l_Lean_Expr_abstractM(v_a_1879_, v___x_1943_, v___y_1930_, v___y_1931_, v___y_1932_, v___y_1933_);
lean_dec_ref(v___x_1943_);
if (lean_obj_tag(v___x_1944_) == 0)
{
lean_object* v_a_1945_; lean_object* v___x_1946_; uint8_t v___x_1947_; lean_object* v___x_1948_; 
v_a_1945_ = lean_ctor_get(v___x_1944_, 0);
lean_inc(v_a_1945_);
lean_dec_ref_known(v___x_1944_, 1);
v___x_1946_ = ((lean_object*)(l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__3));
v___x_1947_ = 0;
v___x_1948_ = l_Lean_mkLambda(v___x_1946_, v___x_1947_, v_a_1940_, v_a_1945_);
v___y_1903_ = v_a_1938_;
v_motive_1904_ = v___x_1948_;
v___y_1905_ = v___y_1930_;
v___y_1906_ = v___y_1931_;
v___y_1907_ = v___y_1932_;
v___y_1908_ = v___y_1933_;
goto v___jp_1902_;
}
else
{
lean_dec(v_a_1940_);
lean_dec(v_a_1938_);
return v___x_1944_;
}
}
else
{
lean_dec(v_a_1938_);
lean_dec_ref(v_major_1880_);
lean_dec_ref(v_a_1879_);
return v___x_1939_;
}
}
}
else
{
lean_dec_ref(v_major_1880_);
lean_dec_ref(v_a_1879_);
return v___x_1936_;
}
}
}
}
else
{
lean_object* v_a_1972_; lean_object* v___x_1974_; uint8_t v_isShared_1975_; uint8_t v_isSharedCheck_1979_; 
lean_dec(v_paramsPos_1899_);
lean_dec(v_recursorName_1896_);
lean_dec_ref(v_x_1882_);
lean_dec_ref(v_major_1880_);
lean_dec_ref(v_a_1879_);
lean_dec(v_tacticName_1877_);
lean_dec(v_mvarId_1876_);
lean_dec(v_a_1875_);
v_a_1972_ = lean_ctor_get(v___x_1922_, 0);
v_isSharedCheck_1979_ = !lean_is_exclusive(v___x_1922_);
if (v_isSharedCheck_1979_ == 0)
{
v___x_1974_ = v___x_1922_;
v_isShared_1975_ = v_isSharedCheck_1979_;
goto v_resetjp_1973_;
}
else
{
lean_inc(v_a_1972_);
lean_dec(v___x_1922_);
v___x_1974_ = lean_box(0);
v_isShared_1975_ = v_isSharedCheck_1979_;
goto v_resetjp_1973_;
}
v_resetjp_1973_:
{
lean_object* v___x_1977_; 
if (v_isShared_1975_ == 0)
{
v___x_1977_ = v___x_1974_;
goto v_reusejp_1976_;
}
else
{
lean_object* v_reuseFailAlloc_1978_; 
v_reuseFailAlloc_1978_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1978_, 0, v_a_1972_);
v___x_1977_ = v_reuseFailAlloc_1978_;
goto v_reusejp_1976_;
}
v_reusejp_1976_:
{
return v___x_1977_;
}
}
}
v___jp_1902_:
{
uint8_t v___x_1909_; uint8_t v___x_1910_; lean_object* v___x_1911_; 
v___x_1909_ = 1;
v___x_1910_ = 1;
v___x_1911_ = l_Lean_Meta_mkLambdaFVars(v_indices_1878_, v_motive_1904_, v___x_1901_, v___x_1909_, v___x_1901_, v___x_1909_, v___x_1910_, v___y_1905_, v___y_1906_, v___y_1907_, v___y_1908_);
if (lean_obj_tag(v___x_1911_) == 0)
{
lean_object* v_a_1912_; lean_object* v___x_1914_; uint8_t v_isShared_1915_; uint8_t v_isSharedCheck_1920_; 
v_a_1912_ = lean_ctor_get(v___x_1911_, 0);
v_isSharedCheck_1920_ = !lean_is_exclusive(v___x_1911_);
if (v_isSharedCheck_1920_ == 0)
{
v___x_1914_ = v___x_1911_;
v_isShared_1915_ = v_isSharedCheck_1920_;
goto v_resetjp_1913_;
}
else
{
lean_inc(v_a_1912_);
lean_dec(v___x_1911_);
v___x_1914_ = lean_box(0);
v_isShared_1915_ = v_isSharedCheck_1920_;
goto v_resetjp_1913_;
}
v_resetjp_1913_:
{
lean_object* v___x_1916_; lean_object* v___x_1918_; 
v___x_1916_ = l_Lean_Expr_app___override(v___y_1903_, v_a_1912_);
if (v_isShared_1915_ == 0)
{
lean_ctor_set(v___x_1914_, 0, v___x_1916_);
v___x_1918_ = v___x_1914_;
goto v_reusejp_1917_;
}
else
{
lean_object* v_reuseFailAlloc_1919_; 
v_reuseFailAlloc_1919_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1919_, 0, v___x_1916_);
v___x_1918_ = v_reuseFailAlloc_1919_;
goto v_reusejp_1917_;
}
v_reusejp_1917_:
{
return v___x_1918_;
}
}
}
else
{
lean_dec_ref(v___y_1903_);
return v___x_1911_;
}
}
}
else
{
lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; 
lean_dec_ref(v_x_1882_);
lean_dec_ref(v_x_1881_);
lean_dec_ref(v_major_1880_);
lean_dec_ref(v_a_1879_);
lean_dec(v_a_1875_);
lean_dec_ref(v_recursorInfo_1874_);
v___x_1980_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1980_, 0, v_mvarId_1876_);
v___x_1981_ = lean_obj_once(&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__14, &l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__14_once, _init_l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__14);
v___x_1982_ = l_Lean_Meta_throwTacticEx___redArg(v_tacticName_1877_, v___x_1980_, v___x_1981_, v___y_1884_, v___y_1885_, v___y_1886_, v___y_1887_);
return v___x_1982_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___boxed(lean_object* v_recursorInfo_1983_, lean_object* v_a_1984_, lean_object* v_mvarId_1985_, lean_object* v_tacticName_1986_, lean_object* v_indices_1987_, lean_object* v_a_1988_, lean_object* v_major_1989_, lean_object* v_x_1990_, lean_object* v_x_1991_, lean_object* v_x_1992_, lean_object* v___y_1993_, lean_object* v___y_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_){
_start:
{
lean_object* v_res_1998_; 
v_res_1998_ = l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2(v_recursorInfo_1983_, v_a_1984_, v_mvarId_1985_, v_tacticName_1986_, v_indices_1987_, v_a_1988_, v_major_1989_, v_x_1990_, v_x_1991_, v_x_1992_, v___y_1993_, v___y_1994_, v___y_1995_, v___y_1996_);
lean_dec(v___y_1996_);
lean_dec_ref(v___y_1995_);
lean_dec(v___y_1994_);
lean_dec_ref(v___y_1993_);
lean_dec_ref(v_indices_1987_);
return v_res_1998_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2(lean_object* v_a_1999_, lean_object* v_mvarId_2000_, lean_object* v_tacticName_2001_, lean_object* v_recursorInfo_2002_, lean_object* v_indices_2003_, lean_object* v_a_2004_, lean_object* v_major_2005_, lean_object* v_x_2006_, lean_object* v_x_2007_, lean_object* v_x_2008_, lean_object* v___y_2009_, lean_object* v___y_2010_, lean_object* v___y_2011_, lean_object* v___y_2012_){
_start:
{
if (lean_obj_tag(v_x_2006_) == 5)
{
lean_object* v_fn_2014_; lean_object* v_arg_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; 
v_fn_2014_ = lean_ctor_get(v_x_2006_, 0);
lean_inc_ref(v_fn_2014_);
v_arg_2015_ = lean_ctor_get(v_x_2006_, 1);
lean_inc_ref(v_arg_2015_);
lean_dec_ref_known(v_x_2006_, 2);
v___x_2016_ = lean_array_set(v_x_2007_, v_x_2008_, v_arg_2015_);
v___x_2017_ = lean_unsigned_to_nat(1u);
v___x_2018_ = lean_nat_sub(v_x_2008_, v___x_2017_);
v___x_2019_ = l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2(v_recursorInfo_2002_, v_a_1999_, v_mvarId_2000_, v_tacticName_2001_, v_indices_2003_, v_a_2004_, v_major_2005_, v_fn_2014_, v___x_2016_, v___x_2018_, v___y_2009_, v___y_2010_, v___y_2011_, v___y_2012_);
return v___x_2019_;
}
else
{
if (lean_obj_tag(v_x_2006_) == 4)
{
lean_object* v_us_2020_; lean_object* v_recursorName_2021_; lean_object* v_univLevelPos_2022_; uint8_t v_depElim_2023_; lean_object* v_paramsPos_2024_; lean_object* v___x_2025_; uint8_t v___x_2026_; lean_object* v___y_2028_; lean_object* v_motive_2029_; lean_object* v___y_2030_; lean_object* v___y_2031_; lean_object* v___y_2032_; lean_object* v___y_2033_; lean_object* v___x_2046_; lean_object* v___x_2047_; 
v_us_2020_ = lean_ctor_get(v_x_2006_, 1);
lean_inc(v_us_2020_);
lean_dec_ref_known(v_x_2006_, 2);
v_recursorName_2021_ = lean_ctor_get(v_recursorInfo_2002_, 0);
lean_inc(v_recursorName_2021_);
v_univLevelPos_2022_ = lean_ctor_get(v_recursorInfo_2002_, 2);
lean_inc(v_univLevelPos_2022_);
v_depElim_2023_ = lean_ctor_get_uint8(v_recursorInfo_2002_, sizeof(void*)*8);
v_paramsPos_2024_ = lean_ctor_get(v_recursorInfo_2002_, 5);
lean_inc(v_paramsPos_2024_);
lean_dec_ref(v_recursorInfo_2002_);
v___x_2025_ = lean_array_mk(v_us_2020_);
v___x_2026_ = 0;
v___x_2046_ = ((lean_object*)(l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__1));
lean_inc(v_tacticName_2001_);
lean_inc(v_mvarId_2000_);
lean_inc(v_a_1999_);
v___x_2047_ = l_List_foldlM___at___00Lean_Meta_mkRecursorAppPrefix_spec__0(v_a_1999_, v___x_2025_, v_mvarId_2000_, v_tacticName_2001_, v___x_2046_, v_univLevelPos_2022_, v___y_2009_, v___y_2010_, v___y_2011_, v___y_2012_);
lean_dec_ref(v___x_2025_);
if (lean_obj_tag(v___x_2047_) == 0)
{
lean_object* v_a_2048_; lean_object* v_fst_2049_; lean_object* v_snd_2050_; lean_object* v___x_2052_; uint8_t v_isShared_2053_; uint8_t v_isSharedCheck_2096_; 
v_a_2048_ = lean_ctor_get(v___x_2047_, 0);
lean_inc(v_a_2048_);
lean_dec_ref_known(v___x_2047_, 1);
v_fst_2049_ = lean_ctor_get(v_a_2048_, 0);
v_snd_2050_ = lean_ctor_get(v_a_2048_, 1);
v_isSharedCheck_2096_ = !lean_is_exclusive(v_a_2048_);
if (v_isSharedCheck_2096_ == 0)
{
v___x_2052_ = v_a_2048_;
v_isShared_2053_ = v_isSharedCheck_2096_;
goto v_resetjp_2051_;
}
else
{
lean_inc(v_snd_2050_);
lean_inc(v_fst_2049_);
lean_dec(v_a_2048_);
v___x_2052_ = lean_box(0);
v_isShared_2053_ = v_isSharedCheck_2096_;
goto v_resetjp_2051_;
}
v_resetjp_2051_:
{
lean_object* v___y_2055_; lean_object* v___y_2056_; lean_object* v___y_2057_; lean_object* v___y_2058_; uint8_t v___x_2074_; 
v___x_2074_ = lean_unbox(v_snd_2050_);
lean_dec(v_snd_2050_);
if (v___x_2074_ == 0)
{
uint8_t v___x_2075_; 
v___x_2075_ = l_Lean_Level_isZero(v_a_1999_);
lean_dec(v_a_1999_);
if (v___x_2075_ == 0)
{
lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; lean_object* v___x_2081_; 
lean_dec(v_fst_2049_);
lean_dec(v_paramsPos_2024_);
lean_dec_ref(v_x_2007_);
lean_dec_ref(v_major_2005_);
lean_dec_ref(v_a_2004_);
v___x_2076_ = ((lean_object*)(l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__6));
v___x_2077_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2077_, 0, v_mvarId_2000_);
v___x_2078_ = lean_obj_once(&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__8, &l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__8_once, _init_l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__8);
v___x_2079_ = l_Lean_MessageData_ofName(v_recursorName_2021_);
if (v_isShared_2053_ == 0)
{
lean_ctor_set_tag(v___x_2052_, 7);
lean_ctor_set(v___x_2052_, 1, v___x_2079_);
lean_ctor_set(v___x_2052_, 0, v___x_2078_);
v___x_2081_ = v___x_2052_;
goto v_reusejp_2080_;
}
else
{
lean_object* v_reuseFailAlloc_2095_; 
v_reuseFailAlloc_2095_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2095_, 0, v___x_2078_);
lean_ctor_set(v_reuseFailAlloc_2095_, 1, v___x_2079_);
v___x_2081_ = v_reuseFailAlloc_2095_;
goto v_reusejp_2080_;
}
v_reusejp_2080_:
{
lean_object* v___x_2082_; lean_object* v___x_2083_; lean_object* v___x_2084_; lean_object* v___x_2085_; lean_object* v___x_2086_; lean_object* v_a_2087_; lean_object* v___x_2089_; uint8_t v_isShared_2090_; uint8_t v_isSharedCheck_2094_; 
v___x_2082_ = lean_obj_once(&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__10, &l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__10_once, _init_l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__10);
v___x_2083_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2083_, 0, v___x_2081_);
lean_ctor_set(v___x_2083_, 1, v___x_2082_);
v___x_2084_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2084_, 0, v___x_2083_);
v___x_2085_ = l_Lean_Meta_mkTacticExMsg(v_tacticName_2001_, v___x_2077_, v___x_2084_);
lean_dec_ref_known(v___x_2084_, 1);
v___x_2086_ = l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1___redArg(v___x_2076_, v___x_2085_, v___y_2009_, v___y_2010_, v___y_2011_, v___y_2012_);
v_a_2087_ = lean_ctor_get(v___x_2086_, 0);
v_isSharedCheck_2094_ = !lean_is_exclusive(v___x_2086_);
if (v_isSharedCheck_2094_ == 0)
{
v___x_2089_ = v___x_2086_;
v_isShared_2090_ = v_isSharedCheck_2094_;
goto v_resetjp_2088_;
}
else
{
lean_inc(v_a_2087_);
lean_dec(v___x_2086_);
v___x_2089_ = lean_box(0);
v_isShared_2090_ = v_isSharedCheck_2094_;
goto v_resetjp_2088_;
}
v_resetjp_2088_:
{
lean_object* v___x_2092_; 
if (v_isShared_2090_ == 0)
{
v___x_2092_ = v___x_2089_;
goto v_reusejp_2091_;
}
else
{
lean_object* v_reuseFailAlloc_2093_; 
v_reuseFailAlloc_2093_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2093_, 0, v_a_2087_);
v___x_2092_ = v_reuseFailAlloc_2093_;
goto v_reusejp_2091_;
}
v_reusejp_2091_:
{
return v___x_2092_;
}
}
}
}
else
{
lean_del_object(v___x_2052_);
lean_dec(v_tacticName_2001_);
v___y_2055_ = v___y_2009_;
v___y_2056_ = v___y_2010_;
v___y_2057_ = v___y_2011_;
v___y_2058_ = v___y_2012_;
goto v___jp_2054_;
}
}
else
{
lean_del_object(v___x_2052_);
lean_dec(v_tacticName_2001_);
lean_dec(v_a_1999_);
v___y_2055_ = v___y_2009_;
v___y_2056_ = v___y_2010_;
v___y_2057_ = v___y_2011_;
v___y_2058_ = v___y_2012_;
goto v___jp_2054_;
}
v___jp_2054_:
{
lean_object* v___x_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; 
v___x_2059_ = lean_array_to_list(v_fst_2049_);
v___x_2060_ = l_Lean_mkConst(v_recursorName_2021_, v___x_2059_);
v___x_2061_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams(v_mvarId_2000_, v_x_2007_, v_paramsPos_2024_, v___x_2060_, v___y_2055_, v___y_2056_, v___y_2057_, v___y_2058_);
lean_dec_ref(v_x_2007_);
if (lean_obj_tag(v___x_2061_) == 0)
{
if (v_depElim_2023_ == 0)
{
lean_object* v_a_2062_; 
lean_dec_ref(v_major_2005_);
v_a_2062_ = lean_ctor_get(v___x_2061_, 0);
lean_inc(v_a_2062_);
lean_dec_ref_known(v___x_2061_, 1);
v___y_2028_ = v_a_2062_;
v_motive_2029_ = v_a_2004_;
v___y_2030_ = v___y_2055_;
v___y_2031_ = v___y_2056_;
v___y_2032_ = v___y_2057_;
v___y_2033_ = v___y_2058_;
goto v___jp_2027_;
}
else
{
lean_object* v_a_2063_; lean_object* v___x_2064_; 
v_a_2063_ = lean_ctor_get(v___x_2061_, 0);
lean_inc(v_a_2063_);
lean_dec_ref_known(v___x_2061_, 1);
lean_inc(v___y_2058_);
lean_inc_ref(v___y_2057_);
lean_inc(v___y_2056_);
lean_inc_ref(v___y_2055_);
lean_inc_ref(v_major_2005_);
v___x_2064_ = lean_infer_type(v_major_2005_, v___y_2055_, v___y_2056_, v___y_2057_, v___y_2058_);
if (lean_obj_tag(v___x_2064_) == 0)
{
lean_object* v_a_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; lean_object* v___x_2068_; lean_object* v___x_2069_; 
v_a_2065_ = lean_ctor_get(v___x_2064_, 0);
lean_inc(v_a_2065_);
lean_dec_ref_known(v___x_2064_, 1);
v___x_2066_ = lean_unsigned_to_nat(1u);
v___x_2067_ = lean_mk_empty_array_with_capacity(v___x_2066_);
v___x_2068_ = lean_array_push(v___x_2067_, v_major_2005_);
v___x_2069_ = l_Lean_Expr_abstractM(v_a_2004_, v___x_2068_, v___y_2055_, v___y_2056_, v___y_2057_, v___y_2058_);
lean_dec_ref(v___x_2068_);
if (lean_obj_tag(v___x_2069_) == 0)
{
lean_object* v_a_2070_; lean_object* v___x_2071_; uint8_t v___x_2072_; lean_object* v___x_2073_; 
v_a_2070_ = lean_ctor_get(v___x_2069_, 0);
lean_inc(v_a_2070_);
lean_dec_ref_known(v___x_2069_, 1);
v___x_2071_ = ((lean_object*)(l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__3));
v___x_2072_ = 0;
v___x_2073_ = l_Lean_mkLambda(v___x_2071_, v___x_2072_, v_a_2065_, v_a_2070_);
v___y_2028_ = v_a_2063_;
v_motive_2029_ = v___x_2073_;
v___y_2030_ = v___y_2055_;
v___y_2031_ = v___y_2056_;
v___y_2032_ = v___y_2057_;
v___y_2033_ = v___y_2058_;
goto v___jp_2027_;
}
else
{
lean_dec(v_a_2065_);
lean_dec(v_a_2063_);
return v___x_2069_;
}
}
else
{
lean_dec(v_a_2063_);
lean_dec_ref(v_major_2005_);
lean_dec_ref(v_a_2004_);
return v___x_2064_;
}
}
}
else
{
lean_dec_ref(v_major_2005_);
lean_dec_ref(v_a_2004_);
return v___x_2061_;
}
}
}
}
else
{
lean_object* v_a_2097_; lean_object* v___x_2099_; uint8_t v_isShared_2100_; uint8_t v_isSharedCheck_2104_; 
lean_dec(v_paramsPos_2024_);
lean_dec(v_recursorName_2021_);
lean_dec_ref(v_x_2007_);
lean_dec_ref(v_major_2005_);
lean_dec_ref(v_a_2004_);
lean_dec(v_tacticName_2001_);
lean_dec(v_mvarId_2000_);
lean_dec(v_a_1999_);
v_a_2097_ = lean_ctor_get(v___x_2047_, 0);
v_isSharedCheck_2104_ = !lean_is_exclusive(v___x_2047_);
if (v_isSharedCheck_2104_ == 0)
{
v___x_2099_ = v___x_2047_;
v_isShared_2100_ = v_isSharedCheck_2104_;
goto v_resetjp_2098_;
}
else
{
lean_inc(v_a_2097_);
lean_dec(v___x_2047_);
v___x_2099_ = lean_box(0);
v_isShared_2100_ = v_isSharedCheck_2104_;
goto v_resetjp_2098_;
}
v_resetjp_2098_:
{
lean_object* v___x_2102_; 
if (v_isShared_2100_ == 0)
{
v___x_2102_ = v___x_2099_;
goto v_reusejp_2101_;
}
else
{
lean_object* v_reuseFailAlloc_2103_; 
v_reuseFailAlloc_2103_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2103_, 0, v_a_2097_);
v___x_2102_ = v_reuseFailAlloc_2103_;
goto v_reusejp_2101_;
}
v_reusejp_2101_:
{
return v___x_2102_;
}
}
}
v___jp_2027_:
{
uint8_t v___x_2034_; uint8_t v___x_2035_; lean_object* v___x_2036_; 
v___x_2034_ = 1;
v___x_2035_ = 1;
v___x_2036_ = l_Lean_Meta_mkLambdaFVars(v_indices_2003_, v_motive_2029_, v___x_2026_, v___x_2034_, v___x_2026_, v___x_2034_, v___x_2035_, v___y_2030_, v___y_2031_, v___y_2032_, v___y_2033_);
if (lean_obj_tag(v___x_2036_) == 0)
{
lean_object* v_a_2037_; lean_object* v___x_2039_; uint8_t v_isShared_2040_; uint8_t v_isSharedCheck_2045_; 
v_a_2037_ = lean_ctor_get(v___x_2036_, 0);
v_isSharedCheck_2045_ = !lean_is_exclusive(v___x_2036_);
if (v_isSharedCheck_2045_ == 0)
{
v___x_2039_ = v___x_2036_;
v_isShared_2040_ = v_isSharedCheck_2045_;
goto v_resetjp_2038_;
}
else
{
lean_inc(v_a_2037_);
lean_dec(v___x_2036_);
v___x_2039_ = lean_box(0);
v_isShared_2040_ = v_isSharedCheck_2045_;
goto v_resetjp_2038_;
}
v_resetjp_2038_:
{
lean_object* v___x_2041_; lean_object* v___x_2043_; 
v___x_2041_ = l_Lean_Expr_app___override(v___y_2028_, v_a_2037_);
if (v_isShared_2040_ == 0)
{
lean_ctor_set(v___x_2039_, 0, v___x_2041_);
v___x_2043_ = v___x_2039_;
goto v_reusejp_2042_;
}
else
{
lean_object* v_reuseFailAlloc_2044_; 
v_reuseFailAlloc_2044_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2044_, 0, v___x_2041_);
v___x_2043_ = v_reuseFailAlloc_2044_;
goto v_reusejp_2042_;
}
v_reusejp_2042_:
{
return v___x_2043_;
}
}
}
else
{
lean_dec_ref(v___y_2028_);
return v___x_2036_;
}
}
}
else
{
lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; 
lean_dec_ref(v_x_2007_);
lean_dec_ref(v_x_2006_);
lean_dec_ref(v_major_2005_);
lean_dec_ref(v_a_2004_);
lean_dec_ref(v_recursorInfo_2002_);
lean_dec(v_a_1999_);
v___x_2105_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2105_, 0, v_mvarId_2000_);
v___x_2106_ = lean_obj_once(&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__14, &l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__14_once, _init_l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2_spec__2___closed__14);
v___x_2107_ = l_Lean_Meta_throwTacticEx___redArg(v_tacticName_2001_, v___x_2105_, v___x_2106_, v___y_2009_, v___y_2010_, v___y_2011_, v___y_2012_);
return v___x_2107_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2___boxed(lean_object* v_a_2108_, lean_object* v_mvarId_2109_, lean_object* v_tacticName_2110_, lean_object* v_recursorInfo_2111_, lean_object* v_indices_2112_, lean_object* v_a_2113_, lean_object* v_major_2114_, lean_object* v_x_2115_, lean_object* v_x_2116_, lean_object* v_x_2117_, lean_object* v___y_2118_, lean_object* v___y_2119_, lean_object* v___y_2120_, lean_object* v___y_2121_, lean_object* v___y_2122_){
_start:
{
lean_object* v_res_2123_; 
v_res_2123_ = l_Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2(v_a_2108_, v_mvarId_2109_, v_tacticName_2110_, v_recursorInfo_2111_, v_indices_2112_, v_a_2113_, v_major_2114_, v_x_2115_, v_x_2116_, v_x_2117_, v___y_2118_, v___y_2119_, v___y_2120_, v___y_2121_);
lean_dec(v___y_2121_);
lean_dec_ref(v___y_2120_);
lean_dec(v___y_2119_);
lean_dec_ref(v___y_2118_);
lean_dec(v_x_2117_);
lean_dec_ref(v_indices_2112_);
return v_res_2123_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkRecursorAppPrefix(lean_object* v_mvarId_2124_, lean_object* v_tacticName_2125_, lean_object* v_majorFVarId_2126_, lean_object* v_recursorInfo_2127_, lean_object* v_indices_2128_, lean_object* v_a_2129_, lean_object* v_a_2130_, lean_object* v_a_2131_, lean_object* v_a_2132_){
_start:
{
lean_object* v_major_2134_; lean_object* v___x_2135_; 
lean_inc(v_majorFVarId_2126_);
v_major_2134_ = l_Lean_mkFVar(v_majorFVarId_2126_);
lean_inc(v_mvarId_2124_);
v___x_2135_ = l_Lean_MVarId_getType(v_mvarId_2124_, v_a_2129_, v_a_2130_, v_a_2131_, v_a_2132_);
if (lean_obj_tag(v___x_2135_) == 0)
{
lean_object* v_a_2136_; lean_object* v___x_2137_; 
v_a_2136_ = lean_ctor_get(v___x_2135_, 0);
lean_inc_n(v_a_2136_, 2);
lean_dec_ref_known(v___x_2135_, 1);
v___x_2137_ = l_Lean_Meta_getLevel(v_a_2136_, v_a_2129_, v_a_2130_, v_a_2131_, v_a_2132_);
if (lean_obj_tag(v___x_2137_) == 0)
{
lean_object* v_a_2138_; lean_object* v___x_2139_; 
v_a_2138_ = lean_ctor_get(v___x_2137_, 0);
lean_inc(v_a_2138_);
lean_dec_ref_known(v___x_2137_, 1);
v___x_2139_ = l_Lean_Meta_normalizeLevel(v_a_2138_, v_a_2129_, v_a_2130_, v_a_2131_, v_a_2132_);
if (lean_obj_tag(v___x_2139_) == 0)
{
lean_object* v_a_2140_; lean_object* v___x_2141_; 
v_a_2140_ = lean_ctor_get(v___x_2139_, 0);
lean_inc(v_a_2140_);
lean_dec_ref_known(v___x_2139_, 1);
v___x_2141_ = l_Lean_FVarId_getDecl___redArg(v_majorFVarId_2126_, v_a_2129_, v_a_2131_, v_a_2132_);
if (lean_obj_tag(v___x_2141_) == 0)
{
lean_object* v_a_2142_; lean_object* v_typeName_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; 
v_a_2142_ = lean_ctor_get(v___x_2141_, 0);
lean_inc(v_a_2142_);
lean_dec_ref_known(v___x_2141_, 1);
v_typeName_2143_ = lean_ctor_get(v_recursorInfo_2127_, 1);
v___x_2144_ = l_Lean_LocalDecl_type(v_a_2142_);
lean_dec(v_a_2142_);
lean_inc_ref(v___x_2144_);
v___x_2145_ = l_Lean_Meta_whnfUntil(v___x_2144_, v_typeName_2143_, v_a_2129_, v_a_2130_, v_a_2131_, v_a_2132_);
if (lean_obj_tag(v___x_2145_) == 0)
{
lean_object* v_a_2146_; 
v_a_2146_ = lean_ctor_get(v___x_2145_, 0);
lean_inc(v_a_2146_);
lean_dec_ref_known(v___x_2145_, 1);
if (lean_obj_tag(v_a_2146_) == 1)
{
lean_object* v_val_2147_; lean_object* v_dummy_2148_; lean_object* v_nargs_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; 
lean_dec_ref(v___x_2144_);
v_val_2147_ = lean_ctor_get(v_a_2146_, 0);
lean_inc(v_val_2147_);
lean_dec_ref_known(v_a_2146_, 1);
v_dummy_2148_ = lean_obj_once(&l_Lean_Meta_getMajorTypeIndices___closed__0, &l_Lean_Meta_getMajorTypeIndices___closed__0_once, _init_l_Lean_Meta_getMajorTypeIndices___closed__0);
v_nargs_2149_ = l_Lean_Expr_getAppNumArgs(v_val_2147_);
lean_inc(v_nargs_2149_);
v___x_2150_ = lean_mk_array(v_nargs_2149_, v_dummy_2148_);
v___x_2151_ = lean_unsigned_to_nat(1u);
v___x_2152_ = lean_nat_sub(v_nargs_2149_, v___x_2151_);
lean_dec(v_nargs_2149_);
v___x_2153_ = l_Lean_Expr_withAppAux___at___00Lean_Meta_mkRecursorAppPrefix_spec__2(v_a_2140_, v_mvarId_2124_, v_tacticName_2125_, v_recursorInfo_2127_, v_indices_2128_, v_a_2136_, v_major_2134_, v_val_2147_, v___x_2150_, v___x_2152_, v_a_2129_, v_a_2130_, v_a_2131_, v_a_2132_);
lean_dec(v___x_2152_);
return v___x_2153_;
}
else
{
lean_object* v___x_2154_; 
lean_dec(v_a_2146_);
lean_dec(v_a_2140_);
lean_dec(v_a_2136_);
lean_dec_ref(v_major_2134_);
lean_dec_ref(v_recursorInfo_2127_);
v___x_2154_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg(v_tacticName_2125_, v_mvarId_2124_, v___x_2144_, v_a_2129_, v_a_2130_, v_a_2131_, v_a_2132_);
return v___x_2154_;
}
}
else
{
lean_object* v_a_2155_; lean_object* v___x_2157_; uint8_t v_isShared_2158_; uint8_t v_isSharedCheck_2162_; 
lean_dec_ref(v___x_2144_);
lean_dec(v_a_2140_);
lean_dec(v_a_2136_);
lean_dec_ref(v_major_2134_);
lean_dec_ref(v_recursorInfo_2127_);
lean_dec(v_tacticName_2125_);
lean_dec(v_mvarId_2124_);
v_a_2155_ = lean_ctor_get(v___x_2145_, 0);
v_isSharedCheck_2162_ = !lean_is_exclusive(v___x_2145_);
if (v_isSharedCheck_2162_ == 0)
{
v___x_2157_ = v___x_2145_;
v_isShared_2158_ = v_isSharedCheck_2162_;
goto v_resetjp_2156_;
}
else
{
lean_inc(v_a_2155_);
lean_dec(v___x_2145_);
v___x_2157_ = lean_box(0);
v_isShared_2158_ = v_isSharedCheck_2162_;
goto v_resetjp_2156_;
}
v_resetjp_2156_:
{
lean_object* v___x_2160_; 
if (v_isShared_2158_ == 0)
{
v___x_2160_ = v___x_2157_;
goto v_reusejp_2159_;
}
else
{
lean_object* v_reuseFailAlloc_2161_; 
v_reuseFailAlloc_2161_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2161_, 0, v_a_2155_);
v___x_2160_ = v_reuseFailAlloc_2161_;
goto v_reusejp_2159_;
}
v_reusejp_2159_:
{
return v___x_2160_;
}
}
}
}
else
{
lean_object* v_a_2163_; lean_object* v___x_2165_; uint8_t v_isShared_2166_; uint8_t v_isSharedCheck_2170_; 
lean_dec(v_a_2140_);
lean_dec(v_a_2136_);
lean_dec_ref(v_major_2134_);
lean_dec_ref(v_recursorInfo_2127_);
lean_dec(v_tacticName_2125_);
lean_dec(v_mvarId_2124_);
v_a_2163_ = lean_ctor_get(v___x_2141_, 0);
v_isSharedCheck_2170_ = !lean_is_exclusive(v___x_2141_);
if (v_isSharedCheck_2170_ == 0)
{
v___x_2165_ = v___x_2141_;
v_isShared_2166_ = v_isSharedCheck_2170_;
goto v_resetjp_2164_;
}
else
{
lean_inc(v_a_2163_);
lean_dec(v___x_2141_);
v___x_2165_ = lean_box(0);
v_isShared_2166_ = v_isSharedCheck_2170_;
goto v_resetjp_2164_;
}
v_resetjp_2164_:
{
lean_object* v___x_2168_; 
if (v_isShared_2166_ == 0)
{
v___x_2168_ = v___x_2165_;
goto v_reusejp_2167_;
}
else
{
lean_object* v_reuseFailAlloc_2169_; 
v_reuseFailAlloc_2169_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2169_, 0, v_a_2163_);
v___x_2168_ = v_reuseFailAlloc_2169_;
goto v_reusejp_2167_;
}
v_reusejp_2167_:
{
return v___x_2168_;
}
}
}
}
else
{
lean_object* v_a_2171_; lean_object* v___x_2173_; uint8_t v_isShared_2174_; uint8_t v_isSharedCheck_2178_; 
lean_dec(v_a_2136_);
lean_dec_ref(v_major_2134_);
lean_dec_ref(v_recursorInfo_2127_);
lean_dec(v_majorFVarId_2126_);
lean_dec(v_tacticName_2125_);
lean_dec(v_mvarId_2124_);
v_a_2171_ = lean_ctor_get(v___x_2139_, 0);
v_isSharedCheck_2178_ = !lean_is_exclusive(v___x_2139_);
if (v_isSharedCheck_2178_ == 0)
{
v___x_2173_ = v___x_2139_;
v_isShared_2174_ = v_isSharedCheck_2178_;
goto v_resetjp_2172_;
}
else
{
lean_inc(v_a_2171_);
lean_dec(v___x_2139_);
v___x_2173_ = lean_box(0);
v_isShared_2174_ = v_isSharedCheck_2178_;
goto v_resetjp_2172_;
}
v_resetjp_2172_:
{
lean_object* v___x_2176_; 
if (v_isShared_2174_ == 0)
{
v___x_2176_ = v___x_2173_;
goto v_reusejp_2175_;
}
else
{
lean_object* v_reuseFailAlloc_2177_; 
v_reuseFailAlloc_2177_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2177_, 0, v_a_2171_);
v___x_2176_ = v_reuseFailAlloc_2177_;
goto v_reusejp_2175_;
}
v_reusejp_2175_:
{
return v___x_2176_;
}
}
}
}
else
{
lean_object* v_a_2179_; lean_object* v___x_2181_; uint8_t v_isShared_2182_; uint8_t v_isSharedCheck_2186_; 
lean_dec(v_a_2136_);
lean_dec_ref(v_major_2134_);
lean_dec_ref(v_recursorInfo_2127_);
lean_dec(v_majorFVarId_2126_);
lean_dec(v_tacticName_2125_);
lean_dec(v_mvarId_2124_);
v_a_2179_ = lean_ctor_get(v___x_2137_, 0);
v_isSharedCheck_2186_ = !lean_is_exclusive(v___x_2137_);
if (v_isSharedCheck_2186_ == 0)
{
v___x_2181_ = v___x_2137_;
v_isShared_2182_ = v_isSharedCheck_2186_;
goto v_resetjp_2180_;
}
else
{
lean_inc(v_a_2179_);
lean_dec(v___x_2137_);
v___x_2181_ = lean_box(0);
v_isShared_2182_ = v_isSharedCheck_2186_;
goto v_resetjp_2180_;
}
v_resetjp_2180_:
{
lean_object* v___x_2184_; 
if (v_isShared_2182_ == 0)
{
v___x_2184_ = v___x_2181_;
goto v_reusejp_2183_;
}
else
{
lean_object* v_reuseFailAlloc_2185_; 
v_reuseFailAlloc_2185_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2185_, 0, v_a_2179_);
v___x_2184_ = v_reuseFailAlloc_2185_;
goto v_reusejp_2183_;
}
v_reusejp_2183_:
{
return v___x_2184_;
}
}
}
}
else
{
lean_dec_ref(v_major_2134_);
lean_dec_ref(v_recursorInfo_2127_);
lean_dec(v_majorFVarId_2126_);
lean_dec(v_tacticName_2125_);
lean_dec(v_mvarId_2124_);
return v___x_2135_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkRecursorAppPrefix___boxed(lean_object* v_mvarId_2187_, lean_object* v_tacticName_2188_, lean_object* v_majorFVarId_2189_, lean_object* v_recursorInfo_2190_, lean_object* v_indices_2191_, lean_object* v_a_2192_, lean_object* v_a_2193_, lean_object* v_a_2194_, lean_object* v_a_2195_, lean_object* v_a_2196_){
_start:
{
lean_object* v_res_2197_; 
v_res_2197_ = l_Lean_Meta_mkRecursorAppPrefix(v_mvarId_2187_, v_tacticName_2188_, v_majorFVarId_2189_, v_recursorInfo_2190_, v_indices_2191_, v_a_2192_, v_a_2193_, v_a_2194_, v_a_2195_);
lean_dec(v_a_2195_);
lean_dec_ref(v_a_2194_);
lean_dec(v_a_2193_);
lean_dec_ref(v_a_2192_);
lean_dec_ref(v_indices_2191_);
return v_res_2197_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1(lean_object* v_00_u03b1_2198_, lean_object* v_name_2199_, lean_object* v_msg_2200_, lean_object* v___y_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_, lean_object* v___y_2204_){
_start:
{
lean_object* v___x_2206_; 
v___x_2206_ = l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1___redArg(v_name_2199_, v_msg_2200_, v___y_2201_, v___y_2202_, v___y_2203_, v___y_2204_);
return v___x_2206_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1___boxed(lean_object* v_00_u03b1_2207_, lean_object* v_name_2208_, lean_object* v_msg_2209_, lean_object* v___y_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_, lean_object* v___y_2213_, lean_object* v___y_2214_){
_start:
{
lean_object* v_res_2215_; 
v_res_2215_ = l_Lean_throwNamedError___at___00Lean_Meta_mkRecursorAppPrefix_spec__1(v_00_u03b1_2207_, v_name_2208_, v_msg_2209_, v___y_2210_, v___y_2211_, v___y_2212_, v___y_2213_);
lean_dec(v___y_2213_);
lean_dec_ref(v___y_2212_);
lean_dec(v___y_2211_);
lean_dec_ref(v___y_2210_);
return v_res_2215_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___redArg(lean_object* v_mvarId_2216_, lean_object* v_x_2217_, lean_object* v___y_2218_, lean_object* v___y_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_){
_start:
{
lean_object* v___x_2223_; 
v___x_2223_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_2216_, v_x_2217_, v___y_2218_, v___y_2219_, v___y_2220_, v___y_2221_);
if (lean_obj_tag(v___x_2223_) == 0)
{
lean_object* v_a_2224_; lean_object* v___x_2226_; uint8_t v_isShared_2227_; uint8_t v_isSharedCheck_2231_; 
v_a_2224_ = lean_ctor_get(v___x_2223_, 0);
v_isSharedCheck_2231_ = !lean_is_exclusive(v___x_2223_);
if (v_isSharedCheck_2231_ == 0)
{
v___x_2226_ = v___x_2223_;
v_isShared_2227_ = v_isSharedCheck_2231_;
goto v_resetjp_2225_;
}
else
{
lean_inc(v_a_2224_);
lean_dec(v___x_2223_);
v___x_2226_ = lean_box(0);
v_isShared_2227_ = v_isSharedCheck_2231_;
goto v_resetjp_2225_;
}
v_resetjp_2225_:
{
lean_object* v___x_2229_; 
if (v_isShared_2227_ == 0)
{
v___x_2229_ = v___x_2226_;
goto v_reusejp_2228_;
}
else
{
lean_object* v_reuseFailAlloc_2230_; 
v_reuseFailAlloc_2230_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2230_, 0, v_a_2224_);
v___x_2229_ = v_reuseFailAlloc_2230_;
goto v_reusejp_2228_;
}
v_reusejp_2228_:
{
return v___x_2229_;
}
}
}
else
{
lean_object* v_a_2232_; lean_object* v___x_2234_; uint8_t v_isShared_2235_; uint8_t v_isSharedCheck_2239_; 
v_a_2232_ = lean_ctor_get(v___x_2223_, 0);
v_isSharedCheck_2239_ = !lean_is_exclusive(v___x_2223_);
if (v_isSharedCheck_2239_ == 0)
{
v___x_2234_ = v___x_2223_;
v_isShared_2235_ = v_isSharedCheck_2239_;
goto v_resetjp_2233_;
}
else
{
lean_inc(v_a_2232_);
lean_dec(v___x_2223_);
v___x_2234_ = lean_box(0);
v_isShared_2235_ = v_isSharedCheck_2239_;
goto v_resetjp_2233_;
}
v_resetjp_2233_:
{
lean_object* v___x_2237_; 
if (v_isShared_2235_ == 0)
{
v___x_2237_ = v___x_2234_;
goto v_reusejp_2236_;
}
else
{
lean_object* v_reuseFailAlloc_2238_; 
v_reuseFailAlloc_2238_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2238_, 0, v_a_2232_);
v___x_2237_ = v_reuseFailAlloc_2238_;
goto v_reusejp_2236_;
}
v_reusejp_2236_:
{
return v___x_2237_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___redArg___boxed(lean_object* v_mvarId_2240_, lean_object* v_x_2241_, lean_object* v___y_2242_, lean_object* v___y_2243_, lean_object* v___y_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_){
_start:
{
lean_object* v_res_2247_; 
v_res_2247_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___redArg(v_mvarId_2240_, v_x_2241_, v___y_2242_, v___y_2243_, v___y_2244_, v___y_2245_);
lean_dec(v___y_2245_);
lean_dec_ref(v___y_2244_);
lean_dec(v___y_2243_);
lean_dec_ref(v___y_2242_);
return v_res_2247_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3(lean_object* v_00_u03b1_2248_, lean_object* v_mvarId_2249_, lean_object* v_x_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_, lean_object* v___y_2254_){
_start:
{
lean_object* v___x_2256_; 
v___x_2256_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___redArg(v_mvarId_2249_, v_x_2250_, v___y_2251_, v___y_2252_, v___y_2253_, v___y_2254_);
return v___x_2256_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___boxed(lean_object* v_00_u03b1_2257_, lean_object* v_mvarId_2258_, lean_object* v_x_2259_, lean_object* v___y_2260_, lean_object* v___y_2261_, lean_object* v___y_2262_, lean_object* v___y_2263_, lean_object* v___y_2264_){
_start:
{
lean_object* v_res_2265_; 
v_res_2265_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3(v_00_u03b1_2257_, v_mvarId_2258_, v_x_2259_, v___y_2260_, v___y_2261_, v___y_2262_, v___y_2263_);
lean_dec(v___y_2263_);
lean_dec_ref(v___y_2262_);
lean_dec(v___y_2261_);
lean_dec_ref(v___y_2260_);
return v_res_2265_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_induction_spec__2(lean_object* v_fst_2266_, lean_object* v_as_2267_, size_t v_sz_2268_, size_t v_i_2269_, lean_object* v_b_2270_){
_start:
{
uint8_t v___x_2271_; 
v___x_2271_ = lean_usize_dec_lt(v_i_2269_, v_sz_2268_);
if (v___x_2271_ == 0)
{
return v_b_2270_;
}
else
{
lean_object* v_fst_2272_; lean_object* v_snd_2273_; lean_object* v___x_2275_; uint8_t v_isShared_2276_; uint8_t v_isSharedCheck_2291_; 
v_fst_2272_ = lean_ctor_get(v_b_2270_, 0);
v_snd_2273_ = lean_ctor_get(v_b_2270_, 1);
v_isSharedCheck_2291_ = !lean_is_exclusive(v_b_2270_);
if (v_isSharedCheck_2291_ == 0)
{
v___x_2275_ = v_b_2270_;
v_isShared_2276_ = v_isSharedCheck_2291_;
goto v_resetjp_2274_;
}
else
{
lean_inc(v_snd_2273_);
lean_inc(v_fst_2272_);
lean_dec(v_b_2270_);
v___x_2275_ = lean_box(0);
v_isShared_2276_ = v_isSharedCheck_2291_;
goto v_resetjp_2274_;
}
v_resetjp_2274_:
{
lean_object* v___x_2277_; lean_object* v_a_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2286_; 
v___x_2277_ = lean_box(0);
v_a_2278_ = lean_array_uget_borrowed(v_as_2267_, v_i_2269_);
v___x_2279_ = l_Lean_Expr_fvarId_x21(v_a_2278_);
v___x_2280_ = lean_array_get_borrowed(v___x_2277_, v_fst_2266_, v_snd_2273_);
lean_inc(v___x_2280_);
v___x_2281_ = l_Lean_mkFVar(v___x_2280_);
v___x_2282_ = l_Lean_Meta_FVarSubst_insert(v_fst_2272_, v___x_2279_, v___x_2281_);
v___x_2283_ = lean_unsigned_to_nat(1u);
v___x_2284_ = lean_nat_add(v_snd_2273_, v___x_2283_);
lean_dec(v_snd_2273_);
if (v_isShared_2276_ == 0)
{
lean_ctor_set(v___x_2275_, 1, v___x_2284_);
lean_ctor_set(v___x_2275_, 0, v___x_2282_);
v___x_2286_ = v___x_2275_;
goto v_reusejp_2285_;
}
else
{
lean_object* v_reuseFailAlloc_2290_; 
v_reuseFailAlloc_2290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2290_, 0, v___x_2282_);
lean_ctor_set(v_reuseFailAlloc_2290_, 1, v___x_2284_);
v___x_2286_ = v_reuseFailAlloc_2290_;
goto v_reusejp_2285_;
}
v_reusejp_2285_:
{
size_t v___x_2287_; size_t v___x_2288_; 
v___x_2287_ = ((size_t)1ULL);
v___x_2288_ = lean_usize_add(v_i_2269_, v___x_2287_);
v_i_2269_ = v___x_2288_;
v_b_2270_ = v___x_2286_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_induction_spec__2___boxed(lean_object* v_fst_2292_, lean_object* v_as_2293_, lean_object* v_sz_2294_, lean_object* v_i_2295_, lean_object* v_b_2296_){
_start:
{
size_t v_sz_boxed_2297_; size_t v_i_boxed_2298_; lean_object* v_res_2299_; 
v_sz_boxed_2297_ = lean_unbox_usize(v_sz_2294_);
lean_dec(v_sz_2294_);
v_i_boxed_2298_ = lean_unbox_usize(v_i_2295_);
lean_dec(v_i_2295_);
v_res_2299_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_induction_spec__2(v_fst_2292_, v_as_2293_, v_sz_boxed_2297_, v_i_boxed_2298_, v_b_2296_);
lean_dec_ref(v_as_2293_);
lean_dec_ref(v_fst_2292_);
return v_res_2299_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4___lam__0(lean_object* v_snd_2300_, lean_object* v___x_2301_, lean_object* v_fst_2302_, lean_object* v_a_2303_, lean_object* v___x_2304_, lean_object* v_givenNames_2305_, lean_object* v_fst_2306_, lean_object* v___x_2307_, lean_object* v_fst_2308_, lean_object* v___y_2309_, lean_object* v___y_2310_, lean_object* v___y_2311_, lean_object* v___y_2312_){
_start:
{
lean_object* v___x_2314_; 
lean_inc_ref(v_a_2303_);
lean_inc(v_snd_2300_);
v___x_2314_ = l_Lean_Meta_mkRecursorAppPrefix(v_snd_2300_, v___x_2301_, v_fst_2302_, v_a_2303_, v___x_2304_, v___y_2309_, v___y_2310_, v___y_2311_, v___y_2312_);
if (lean_obj_tag(v___x_2314_) == 0)
{
lean_object* v_a_2315_; lean_object* v___x_2316_; 
v_a_2315_ = lean_ctor_get(v___x_2314_, 0);
lean_inc(v_a_2315_);
lean_dec_ref_known(v___x_2314_, 1);
v___x_2316_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize(v_snd_2300_, v_givenNames_2305_, v_a_2303_, v_fst_2306_, v___x_2307_, v___x_2304_, v_fst_2308_, v_a_2315_, v___y_2309_, v___y_2310_, v___y_2311_, v___y_2312_);
lean_dec_ref(v_a_2303_);
return v___x_2316_;
}
else
{
lean_object* v_a_2317_; lean_object* v___x_2319_; uint8_t v_isShared_2320_; uint8_t v_isSharedCheck_2324_; 
lean_dec(v_fst_2308_);
lean_dec_ref(v___x_2307_);
lean_dec_ref(v_a_2303_);
lean_dec(v_snd_2300_);
v_a_2317_ = lean_ctor_get(v___x_2314_, 0);
v_isSharedCheck_2324_ = !lean_is_exclusive(v___x_2314_);
if (v_isSharedCheck_2324_ == 0)
{
v___x_2319_ = v___x_2314_;
v_isShared_2320_ = v_isSharedCheck_2324_;
goto v_resetjp_2318_;
}
else
{
lean_inc(v_a_2317_);
lean_dec(v___x_2314_);
v___x_2319_ = lean_box(0);
v_isShared_2320_ = v_isSharedCheck_2324_;
goto v_resetjp_2318_;
}
v_resetjp_2318_:
{
lean_object* v___x_2322_; 
if (v_isShared_2320_ == 0)
{
v___x_2322_ = v___x_2319_;
goto v_reusejp_2321_;
}
else
{
lean_object* v_reuseFailAlloc_2323_; 
v_reuseFailAlloc_2323_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2323_, 0, v_a_2317_);
v___x_2322_ = v_reuseFailAlloc_2323_;
goto v_reusejp_2321_;
}
v_reusejp_2321_:
{
return v___x_2322_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4___lam__0___boxed(lean_object* v_snd_2325_, lean_object* v___x_2326_, lean_object* v_fst_2327_, lean_object* v_a_2328_, lean_object* v___x_2329_, lean_object* v_givenNames_2330_, lean_object* v_fst_2331_, lean_object* v___x_2332_, lean_object* v_fst_2333_, lean_object* v___y_2334_, lean_object* v___y_2335_, lean_object* v___y_2336_, lean_object* v___y_2337_, lean_object* v___y_2338_){
_start:
{
lean_object* v_res_2339_; 
v_res_2339_ = l_Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4___lam__0(v_snd_2325_, v___x_2326_, v_fst_2327_, v_a_2328_, v___x_2329_, v_givenNames_2330_, v_fst_2331_, v___x_2332_, v_fst_2333_, v___y_2334_, v___y_2335_, v___y_2336_, v___y_2337_);
lean_dec(v___y_2337_);
lean_dec_ref(v___y_2336_);
lean_dec(v___y_2335_);
lean_dec_ref(v___y_2334_);
lean_dec_ref(v_fst_2331_);
lean_dec_ref(v_givenNames_2330_);
lean_dec_ref(v___x_2329_);
return v_res_2339_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_induction_spec__1(size_t v_sz_2340_, size_t v_i_2341_, lean_object* v_bs_2342_){
_start:
{
uint8_t v___x_2343_; 
v___x_2343_ = lean_usize_dec_lt(v_i_2341_, v_sz_2340_);
if (v___x_2343_ == 0)
{
return v_bs_2342_;
}
else
{
lean_object* v_v_2344_; lean_object* v___x_2345_; lean_object* v_bs_x27_2346_; lean_object* v___x_2347_; size_t v___x_2348_; size_t v___x_2349_; lean_object* v___x_2350_; 
v_v_2344_ = lean_array_uget(v_bs_2342_, v_i_2341_);
v___x_2345_ = lean_unsigned_to_nat(0u);
v_bs_x27_2346_ = lean_array_uset(v_bs_2342_, v_i_2341_, v___x_2345_);
v___x_2347_ = l_Lean_Expr_fvarId_x21(v_v_2344_);
lean_dec(v_v_2344_);
v___x_2348_ = ((size_t)1ULL);
v___x_2349_ = lean_usize_add(v_i_2341_, v___x_2348_);
v___x_2350_ = lean_array_uset(v_bs_x27_2346_, v_i_2341_, v___x_2347_);
v_i_2341_ = v___x_2349_;
v_bs_2342_ = v___x_2350_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_induction_spec__1___boxed(lean_object* v_sz_2352_, lean_object* v_i_2353_, lean_object* v_bs_2354_){
_start:
{
size_t v_sz_boxed_2355_; size_t v_i_boxed_2356_; lean_object* v_res_2357_; 
v_sz_boxed_2355_ = lean_unbox_usize(v_sz_2352_);
lean_dec(v_sz_2352_);
v_i_boxed_2356_ = lean_unbox_usize(v_i_2353_);
lean_dec(v_i_2353_);
v_res_2357_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_induction_spec__1(v_sz_boxed_2355_, v_i_boxed_2356_, v_bs_2354_);
return v_res_2357_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_MVarId_induction_spec__0(lean_object* v_majorTypeArgs_2358_, lean_object* v_mvarId_2359_, lean_object* v_val_2360_, lean_object* v_as_2361_, lean_object* v___y_2362_, lean_object* v___y_2363_, lean_object* v___y_2364_, lean_object* v___y_2365_){
_start:
{
if (lean_obj_tag(v_as_2361_) == 0)
{
lean_object* v___x_2367_; lean_object* v___x_2368_; 
lean_dec_ref(v_val_2360_);
lean_dec(v_mvarId_2359_);
v___x_2367_ = lean_box(0);
v___x_2368_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2368_, 0, v___x_2367_);
return v___x_2368_;
}
else
{
lean_object* v_head_2369_; 
v_head_2369_ = lean_ctor_get(v_as_2361_, 0);
lean_inc(v_head_2369_);
if (lean_obj_tag(v_head_2369_) == 0)
{
lean_object* v_tail_2370_; 
v_tail_2370_ = lean_ctor_get(v_as_2361_, 1);
lean_inc(v_tail_2370_);
lean_dec_ref_known(v_as_2361_, 2);
v_as_2361_ = v_tail_2370_;
goto _start;
}
else
{
lean_object* v_tail_2372_; lean_object* v___x_2374_; uint8_t v_isShared_2375_; uint8_t v_isSharedCheck_2396_; 
v_tail_2372_ = lean_ctor_get(v_as_2361_, 1);
v_isSharedCheck_2396_ = !lean_is_exclusive(v_as_2361_);
if (v_isSharedCheck_2396_ == 0)
{
lean_object* v_unused_2397_; 
v_unused_2397_ = lean_ctor_get(v_as_2361_, 0);
lean_dec(v_unused_2397_);
v___x_2374_ = v_as_2361_;
v_isShared_2375_ = v_isSharedCheck_2396_;
goto v_resetjp_2373_;
}
else
{
lean_inc(v_tail_2372_);
lean_dec(v_as_2361_);
v___x_2374_ = lean_box(0);
v_isShared_2375_ = v_isSharedCheck_2396_;
goto v_resetjp_2373_;
}
v_resetjp_2373_:
{
lean_object* v_val_2376_; lean_object* v___x_2378_; uint8_t v_isShared_2379_; uint8_t v_isSharedCheck_2395_; 
v_val_2376_ = lean_ctor_get(v_head_2369_, 0);
v_isSharedCheck_2395_ = !lean_is_exclusive(v_head_2369_);
if (v_isSharedCheck_2395_ == 0)
{
v___x_2378_ = v_head_2369_;
v_isShared_2379_ = v_isSharedCheck_2395_;
goto v_resetjp_2377_;
}
else
{
lean_inc(v_val_2376_);
lean_dec(v_head_2369_);
v___x_2378_ = lean_box(0);
v_isShared_2379_ = v_isSharedCheck_2395_;
goto v_resetjp_2377_;
}
v_resetjp_2377_:
{
lean_object* v___x_2380_; uint8_t v___x_2381_; 
v___x_2380_ = lean_array_get_size(v_majorTypeArgs_2358_);
v___x_2381_ = lean_nat_dec_le(v___x_2380_, v_val_2376_);
lean_dec(v_val_2376_);
if (v___x_2381_ == 0)
{
lean_del_object(v___x_2378_);
lean_del_object(v___x_2374_);
v_as_2361_ = v_tail_2372_;
goto _start;
}
else
{
lean_object* v___x_2383_; lean_object* v___x_2385_; 
v___x_2383_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__1));
lean_inc(v_mvarId_2359_);
if (v_isShared_2379_ == 0)
{
lean_ctor_set(v___x_2378_, 0, v_mvarId_2359_);
v___x_2385_ = v___x_2378_;
goto v_reusejp_2384_;
}
else
{
lean_object* v_reuseFailAlloc_2394_; 
v_reuseFailAlloc_2394_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2394_, 0, v_mvarId_2359_);
v___x_2385_ = v_reuseFailAlloc_2394_;
goto v_reusejp_2384_;
}
v_reusejp_2384_:
{
lean_object* v___x_2386_; lean_object* v___x_2387_; lean_object* v___x_2389_; 
v___x_2386_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__5, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_getMajorTypeIndices_spec__4___closed__5);
lean_inc_ref(v_val_2360_);
v___x_2387_ = l_Lean_indentExpr(v_val_2360_);
if (v_isShared_2375_ == 0)
{
lean_ctor_set_tag(v___x_2374_, 7);
lean_ctor_set(v___x_2374_, 1, v___x_2387_);
lean_ctor_set(v___x_2374_, 0, v___x_2386_);
v___x_2389_ = v___x_2374_;
goto v_reusejp_2388_;
}
else
{
lean_object* v_reuseFailAlloc_2393_; 
v_reuseFailAlloc_2393_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2393_, 0, v___x_2386_);
lean_ctor_set(v_reuseFailAlloc_2393_, 1, v___x_2387_);
v___x_2389_ = v_reuseFailAlloc_2393_;
goto v_reusejp_2388_;
}
v_reusejp_2388_:
{
lean_object* v___x_2390_; lean_object* v___x_2391_; 
v___x_2390_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2390_, 0, v___x_2389_);
v___x_2391_ = l_Lean_Meta_throwTacticEx___redArg(v___x_2383_, v___x_2385_, v___x_2390_, v___y_2362_, v___y_2363_, v___y_2364_, v___y_2365_);
lean_dec_ref_known(v___x_2390_, 1);
if (lean_obj_tag(v___x_2391_) == 0)
{
lean_dec_ref_known(v___x_2391_, 1);
v_as_2361_ = v_tail_2372_;
goto _start;
}
else
{
lean_dec(v_tail_2372_);
lean_dec_ref(v_val_2360_);
lean_dec(v_mvarId_2359_);
return v___x_2391_;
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
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_MVarId_induction_spec__0___boxed(lean_object* v_majorTypeArgs_2398_, lean_object* v_mvarId_2399_, lean_object* v_val_2400_, lean_object* v_as_2401_, lean_object* v___y_2402_, lean_object* v___y_2403_, lean_object* v___y_2404_, lean_object* v___y_2405_, lean_object* v___y_2406_){
_start:
{
lean_object* v_res_2407_; 
v_res_2407_ = l_List_forM___at___00Lean_MVarId_induction_spec__0(v_majorTypeArgs_2398_, v_mvarId_2399_, v_val_2400_, v_as_2401_, v___y_2402_, v___y_2403_, v___y_2404_, v___y_2405_);
lean_dec(v___y_2405_);
lean_dec_ref(v___y_2404_);
lean_dec(v___y_2403_);
lean_dec_ref(v___y_2402_);
lean_dec_ref(v_majorTypeArgs_2398_);
return v_res_2407_;
}
}
static lean_object* _init_l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__1(void){
_start:
{
lean_object* v___x_2409_; lean_object* v___x_2410_; 
v___x_2409_ = ((lean_object*)(l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__0));
v___x_2410_ = l_Lean_stringToMessageData(v___x_2409_);
return v___x_2410_;
}
}
static lean_object* _init_l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__3(void){
_start:
{
lean_object* v___x_2412_; lean_object* v___x_2413_; 
v___x_2412_ = ((lean_object*)(l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__2));
v___x_2413_ = l_Lean_stringToMessageData(v___x_2412_);
return v___x_2413_;
}
}
static lean_object* _init_l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__5(void){
_start:
{
lean_object* v___x_2415_; lean_object* v___x_2416_; 
v___x_2415_ = ((lean_object*)(l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__4));
v___x_2416_ = l_Lean_stringToMessageData(v___x_2415_);
return v___x_2416_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4(lean_object* v_a_2417_, lean_object* v_mvarId_2418_, lean_object* v_val_2419_, lean_object* v_majorFVarId_2420_, lean_object* v_givenNames_2421_, lean_object* v_recursorName_2422_, lean_object* v_x_2423_, lean_object* v_x_2424_, lean_object* v_x_2425_, lean_object* v___y_2426_, lean_object* v___y_2427_, lean_object* v___y_2428_, lean_object* v___y_2429_){
_start:
{
if (lean_obj_tag(v_x_2423_) == 5)
{
lean_object* v_fn_2431_; lean_object* v_arg_2432_; lean_object* v___x_2433_; lean_object* v___x_2434_; lean_object* v___x_2435_; 
v_fn_2431_ = lean_ctor_get(v_x_2423_, 0);
lean_inc_ref(v_fn_2431_);
v_arg_2432_ = lean_ctor_get(v_x_2423_, 1);
lean_inc_ref(v_arg_2432_);
lean_dec_ref_known(v_x_2423_, 2);
v___x_2433_ = lean_array_set(v_x_2424_, v_x_2425_, v_arg_2432_);
v___x_2434_ = lean_unsigned_to_nat(1u);
v___x_2435_ = lean_nat_sub(v_x_2425_, v___x_2434_);
lean_dec(v_x_2425_);
v_x_2423_ = v_fn_2431_;
v_x_2424_ = v___x_2433_;
v_x_2425_ = v___x_2435_;
goto _start;
}
else
{
uint8_t v_depElim_2437_; lean_object* v_paramsPos_2438_; lean_object* v___x_2439_; lean_object* v___y_2441_; lean_object* v___y_2442_; lean_object* v___y_2443_; lean_object* v___y_2444_; lean_object* v___y_2445_; size_t v___y_2446_; lean_object* v___y_2447_; lean_object* v___y_2448_; lean_object* v___y_2449_; lean_object* v___y_2450_; lean_object* v___y_2451_; lean_object* v___y_2452_; lean_object* v_cls_2457_; lean_object* v___x_2458_; 
lean_dec(v_x_2425_);
lean_dec_ref(v_x_2423_);
v_depElim_2437_ = lean_ctor_get_uint8(v_a_2417_, sizeof(void*)*8);
v_paramsPos_2438_ = lean_ctor_get(v_a_2417_, 5);
v___x_2439_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__1));
v_cls_2457_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__2));
lean_inc(v_paramsPos_2438_);
lean_inc_ref(v_val_2419_);
lean_inc(v_mvarId_2418_);
v___x_2458_ = l_List_forM___at___00Lean_MVarId_induction_spec__0(v_x_2424_, v_mvarId_2418_, v_val_2419_, v_paramsPos_2438_, v___y_2426_, v___y_2427_, v___y_2428_, v___y_2429_);
lean_dec_ref(v_x_2424_);
if (lean_obj_tag(v___x_2458_) == 0)
{
lean_object* v___x_2459_; 
lean_dec_ref_known(v___x_2458_, 1);
lean_inc_ref(v_a_2417_);
lean_inc(v_mvarId_2418_);
v___x_2459_ = l_Lean_Meta_getMajorTypeIndices(v_mvarId_2418_, v___x_2439_, v_a_2417_, v_val_2419_, v___y_2426_, v___y_2427_, v___y_2428_, v___y_2429_);
if (lean_obj_tag(v___x_2459_) == 0)
{
lean_object* v_a_2460_; lean_object* v___y_2462_; lean_object* v___y_2463_; lean_object* v___y_2464_; lean_object* v___y_2465_; lean_object* v___x_2549_; 
v_a_2460_ = lean_ctor_get(v___x_2459_, 0);
lean_inc(v_a_2460_);
lean_dec_ref_known(v___x_2459_, 1);
lean_inc(v_mvarId_2418_);
v___x_2549_ = l_Lean_MVarId_getType(v_mvarId_2418_, v___y_2426_, v___y_2427_, v___y_2428_, v___y_2429_);
if (lean_obj_tag(v___x_2549_) == 0)
{
if (v_depElim_2437_ == 0)
{
lean_object* v_a_2550_; lean_object* v___x_2551_; lean_object* v_a_2552_; lean_object* v___x_2554_; uint8_t v_isShared_2555_; uint8_t v_isSharedCheck_2575_; 
v_a_2550_ = lean_ctor_get(v___x_2549_, 0);
lean_inc(v_a_2550_);
lean_dec_ref_known(v___x_2549_, 1);
lean_inc(v_majorFVarId_2420_);
v___x_2551_ = l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2___redArg(v_a_2550_, v_majorFVarId_2420_, v___y_2427_);
v_a_2552_ = lean_ctor_get(v___x_2551_, 0);
v_isSharedCheck_2575_ = !lean_is_exclusive(v___x_2551_);
if (v_isSharedCheck_2575_ == 0)
{
v___x_2554_ = v___x_2551_;
v_isShared_2555_ = v_isSharedCheck_2575_;
goto v_resetjp_2553_;
}
else
{
lean_inc(v_a_2552_);
lean_dec(v___x_2551_);
v___x_2554_ = lean_box(0);
v_isShared_2555_ = v_isSharedCheck_2575_;
goto v_resetjp_2553_;
}
v_resetjp_2553_:
{
uint8_t v___x_2556_; 
v___x_2556_ = lean_unbox(v_a_2552_);
lean_dec(v_a_2552_);
if (v___x_2556_ == 0)
{
lean_del_object(v___x_2554_);
lean_dec(v_recursorName_2422_);
v___y_2462_ = v___y_2426_;
v___y_2463_ = v___y_2427_;
v___y_2464_ = v___y_2428_;
v___y_2465_ = v___y_2429_;
goto v___jp_2461_;
}
else
{
lean_object* v___x_2558_; 
lean_inc(v_mvarId_2418_);
if (v_isShared_2555_ == 0)
{
lean_ctor_set_tag(v___x_2554_, 1);
lean_ctor_set(v___x_2554_, 0, v_mvarId_2418_);
v___x_2558_ = v___x_2554_;
goto v_reusejp_2557_;
}
else
{
lean_object* v_reuseFailAlloc_2574_; 
v_reuseFailAlloc_2574_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2574_, 0, v_mvarId_2418_);
v___x_2558_ = v_reuseFailAlloc_2574_;
goto v_reusejp_2557_;
}
v_reusejp_2557_:
{
lean_object* v___x_2559_; lean_object* v___x_2560_; lean_object* v___x_2561_; lean_object* v___x_2562_; lean_object* v___x_2563_; lean_object* v___x_2564_; lean_object* v___x_2565_; 
v___x_2559_ = lean_obj_once(&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__3, &l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__3_once, _init_l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__3);
v___x_2560_ = l_Lean_MessageData_ofName(v_recursorName_2422_);
v___x_2561_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2561_, 0, v___x_2559_);
lean_ctor_set(v___x_2561_, 1, v___x_2560_);
v___x_2562_ = lean_obj_once(&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__5, &l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__5_once, _init_l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__5);
v___x_2563_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2563_, 0, v___x_2561_);
lean_ctor_set(v___x_2563_, 1, v___x_2562_);
v___x_2564_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2564_, 0, v___x_2563_);
v___x_2565_ = l_Lean_Meta_throwTacticEx___redArg(v___x_2439_, v___x_2558_, v___x_2564_, v___y_2426_, v___y_2427_, v___y_2428_, v___y_2429_);
lean_dec_ref_known(v___x_2564_, 1);
if (lean_obj_tag(v___x_2565_) == 0)
{
lean_dec_ref_known(v___x_2565_, 1);
v___y_2462_ = v___y_2426_;
v___y_2463_ = v___y_2427_;
v___y_2464_ = v___y_2428_;
v___y_2465_ = v___y_2429_;
goto v___jp_2461_;
}
else
{
lean_object* v_a_2566_; lean_object* v___x_2568_; uint8_t v_isShared_2569_; uint8_t v_isSharedCheck_2573_; 
lean_dec(v_a_2460_);
lean_dec_ref(v_givenNames_2421_);
lean_dec(v_majorFVarId_2420_);
lean_dec(v_mvarId_2418_);
lean_dec_ref(v_a_2417_);
v_a_2566_ = lean_ctor_get(v___x_2565_, 0);
v_isSharedCheck_2573_ = !lean_is_exclusive(v___x_2565_);
if (v_isSharedCheck_2573_ == 0)
{
v___x_2568_ = v___x_2565_;
v_isShared_2569_ = v_isSharedCheck_2573_;
goto v_resetjp_2567_;
}
else
{
lean_inc(v_a_2566_);
lean_dec(v___x_2565_);
v___x_2568_ = lean_box(0);
v_isShared_2569_ = v_isSharedCheck_2573_;
goto v_resetjp_2567_;
}
v_resetjp_2567_:
{
lean_object* v___x_2571_; 
if (v_isShared_2569_ == 0)
{
v___x_2571_ = v___x_2568_;
goto v_reusejp_2570_;
}
else
{
lean_object* v_reuseFailAlloc_2572_; 
v_reuseFailAlloc_2572_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2572_, 0, v_a_2566_);
v___x_2571_ = v_reuseFailAlloc_2572_;
goto v_reusejp_2570_;
}
v_reusejp_2570_:
{
return v___x_2571_;
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v___x_2549_, 1);
lean_dec(v_recursorName_2422_);
v___y_2462_ = v___y_2426_;
v___y_2463_ = v___y_2427_;
v___y_2464_ = v___y_2428_;
v___y_2465_ = v___y_2429_;
goto v___jp_2461_;
}
}
else
{
lean_object* v_a_2576_; lean_object* v___x_2578_; uint8_t v_isShared_2579_; uint8_t v_isSharedCheck_2583_; 
lean_dec(v_a_2460_);
lean_dec(v_recursorName_2422_);
lean_dec_ref(v_givenNames_2421_);
lean_dec(v_majorFVarId_2420_);
lean_dec(v_mvarId_2418_);
lean_dec_ref(v_a_2417_);
v_a_2576_ = lean_ctor_get(v___x_2549_, 0);
v_isSharedCheck_2583_ = !lean_is_exclusive(v___x_2549_);
if (v_isSharedCheck_2583_ == 0)
{
v___x_2578_ = v___x_2549_;
v_isShared_2579_ = v_isSharedCheck_2583_;
goto v_resetjp_2577_;
}
else
{
lean_inc(v_a_2576_);
lean_dec(v___x_2549_);
v___x_2578_ = lean_box(0);
v_isShared_2579_ = v_isSharedCheck_2583_;
goto v_resetjp_2577_;
}
v_resetjp_2577_:
{
lean_object* v___x_2581_; 
if (v_isShared_2579_ == 0)
{
v___x_2581_ = v___x_2578_;
goto v_reusejp_2580_;
}
else
{
lean_object* v_reuseFailAlloc_2582_; 
v_reuseFailAlloc_2582_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2582_, 0, v_a_2576_);
v___x_2581_ = v_reuseFailAlloc_2582_;
goto v_reusejp_2580_;
}
v_reusejp_2580_:
{
return v___x_2581_;
}
}
}
v___jp_2461_:
{
size_t v_sz_2466_; size_t v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; uint8_t v___x_2470_; uint8_t v___x_2471_; lean_object* v___x_2472_; 
v_sz_2466_ = lean_array_size(v_a_2460_);
v___x_2467_ = ((size_t)0ULL);
lean_inc(v_a_2460_);
v___x_2468_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_induction_spec__1(v_sz_2466_, v___x_2467_, v_a_2460_);
lean_inc(v_majorFVarId_2420_);
v___x_2469_ = lean_array_push(v___x_2468_, v_majorFVarId_2420_);
v___x_2470_ = 1;
v___x_2471_ = 0;
v___x_2472_ = l_Lean_MVarId_revert(v_mvarId_2418_, v___x_2469_, v___x_2470_, v___x_2471_, v___y_2462_, v___y_2463_, v___y_2464_, v___y_2465_);
if (lean_obj_tag(v___x_2472_) == 0)
{
lean_object* v_a_2473_; lean_object* v_fst_2474_; lean_object* v_snd_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; 
v_a_2473_ = lean_ctor_get(v___x_2472_, 0);
lean_inc(v_a_2473_);
lean_dec_ref_known(v___x_2472_, 1);
v_fst_2474_ = lean_ctor_get(v_a_2473_, 0);
lean_inc(v_fst_2474_);
v_snd_2475_ = lean_ctor_get(v_a_2473_, 1);
lean_inc(v_snd_2475_);
lean_dec(v_a_2473_);
v___x_2476_ = lean_array_get_size(v_a_2460_);
v___x_2477_ = lean_box(0);
v___x_2478_ = l_Lean_Meta_introNCore(v_snd_2475_, v___x_2476_, v___x_2477_, v___x_2471_, v___x_2470_, v___y_2462_, v___y_2463_, v___y_2464_, v___y_2465_);
if (lean_obj_tag(v___x_2478_) == 0)
{
lean_object* v_a_2479_; lean_object* v_fst_2480_; lean_object* v_snd_2481_; lean_object* v___x_2482_; 
v_a_2479_ = lean_ctor_get(v___x_2478_, 0);
lean_inc(v_a_2479_);
lean_dec_ref_known(v___x_2478_, 1);
v_fst_2480_ = lean_ctor_get(v_a_2479_, 0);
lean_inc(v_fst_2480_);
v_snd_2481_ = lean_ctor_get(v_a_2479_, 1);
lean_inc(v_snd_2481_);
lean_dec(v_a_2479_);
v___x_2482_ = l_Lean_Meta_intro1Core(v_snd_2481_, v___x_2470_, v___y_2462_, v___y_2463_, v___y_2464_, v___y_2465_);
if (lean_obj_tag(v___x_2482_) == 0)
{
lean_object* v_a_2483_; lean_object* v_fst_2484_; lean_object* v_snd_2485_; lean_object* v___x_2487_; uint8_t v_isShared_2488_; uint8_t v_isSharedCheck_2524_; 
v_a_2483_ = lean_ctor_get(v___x_2482_, 0);
lean_inc(v_a_2483_);
lean_dec_ref_known(v___x_2482_, 1);
v_fst_2484_ = lean_ctor_get(v_a_2483_, 0);
v_snd_2485_ = lean_ctor_get(v_a_2483_, 1);
v_isSharedCheck_2524_ = !lean_is_exclusive(v_a_2483_);
if (v_isSharedCheck_2524_ == 0)
{
v___x_2487_ = v_a_2483_;
v_isShared_2488_ = v_isSharedCheck_2524_;
goto v_resetjp_2486_;
}
else
{
lean_inc(v_snd_2485_);
lean_inc(v_fst_2484_);
lean_dec(v_a_2483_);
v___x_2487_ = lean_box(0);
v_isShared_2488_ = v_isSharedCheck_2524_;
goto v_resetjp_2486_;
}
v_resetjp_2486_:
{
lean_object* v___x_2489_; lean_object* v___x_2490_; lean_object* v___x_2491_; lean_object* v___x_2492_; lean_object* v___x_2494_; 
v___x_2489_ = lean_box(0);
lean_inc(v_fst_2484_);
v___x_2490_ = l_Lean_mkFVar(v_fst_2484_);
lean_inc_ref(v___x_2490_);
v___x_2491_ = l_Lean_Meta_FVarSubst_insert(v___x_2489_, v_majorFVarId_2420_, v___x_2490_);
v___x_2492_ = lean_unsigned_to_nat(0u);
if (v_isShared_2488_ == 0)
{
lean_ctor_set(v___x_2487_, 1, v___x_2492_);
lean_ctor_set(v___x_2487_, 0, v___x_2491_);
v___x_2494_ = v___x_2487_;
goto v_reusejp_2493_;
}
else
{
lean_object* v_reuseFailAlloc_2523_; 
v_reuseFailAlloc_2523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2523_, 0, v___x_2491_);
lean_ctor_set(v_reuseFailAlloc_2523_, 1, v___x_2492_);
v___x_2494_ = v_reuseFailAlloc_2523_;
goto v_reusejp_2493_;
}
v_reusejp_2493_:
{
lean_object* v___x_2495_; lean_object* v_toCold_2496_; lean_object* v_options_2497_; uint8_t v_hasTrace_2498_; 
v___x_2495_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_induction_spec__2(v_fst_2480_, v_a_2460_, v_sz_2466_, v___x_2467_, v___x_2494_);
lean_dec(v_a_2460_);
v_toCold_2496_ = lean_ctor_get(v___y_2464_, 0);
v_options_2497_ = lean_ctor_get(v_toCold_2496_, 2);
v_hasTrace_2498_ = lean_ctor_get_uint8(v_options_2497_, sizeof(void*)*1);
if (v_hasTrace_2498_ == 0)
{
lean_object* v_fst_2499_; 
v_fst_2499_ = lean_ctor_get(v___x_2495_, 0);
lean_inc(v_fst_2499_);
lean_dec_ref(v___x_2495_);
lean_inc(v_snd_2485_);
v___y_2441_ = v_fst_2499_;
v___y_2442_ = v___x_2490_;
v___y_2443_ = v_fst_2474_;
v___y_2444_ = v_fst_2484_;
v___y_2445_ = v_snd_2485_;
v___y_2446_ = v___x_2467_;
v___y_2447_ = v_snd_2485_;
v___y_2448_ = v_fst_2480_;
v___y_2449_ = v___y_2462_;
v___y_2450_ = v___y_2463_;
v___y_2451_ = v___y_2464_;
v___y_2452_ = v___y_2465_;
goto v___jp_2440_;
}
else
{
lean_object* v_fst_2500_; lean_object* v___x_2502_; uint8_t v_isShared_2503_; uint8_t v_isSharedCheck_2521_; 
v_fst_2500_ = lean_ctor_get(v___x_2495_, 0);
v_isSharedCheck_2521_ = !lean_is_exclusive(v___x_2495_);
if (v_isSharedCheck_2521_ == 0)
{
lean_object* v_unused_2522_; 
v_unused_2522_ = lean_ctor_get(v___x_2495_, 1);
lean_dec(v_unused_2522_);
v___x_2502_ = v___x_2495_;
v_isShared_2503_ = v_isSharedCheck_2521_;
goto v_resetjp_2501_;
}
else
{
lean_inc(v_fst_2500_);
lean_dec(v___x_2495_);
v___x_2502_ = lean_box(0);
v_isShared_2503_ = v_isSharedCheck_2521_;
goto v_resetjp_2501_;
}
v_resetjp_2501_:
{
lean_object* v_inheritedTraceOptions_2504_; lean_object* v___x_2505_; uint8_t v___x_2506_; 
v_inheritedTraceOptions_2504_ = lean_ctor_get(v_toCold_2496_, 11);
v___x_2505_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__5, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__5_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__5);
v___x_2506_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2504_, v_options_2497_, v___x_2505_);
if (v___x_2506_ == 0)
{
lean_del_object(v___x_2502_);
lean_inc(v_snd_2485_);
v___y_2441_ = v_fst_2500_;
v___y_2442_ = v___x_2490_;
v___y_2443_ = v_fst_2474_;
v___y_2444_ = v_fst_2484_;
v___y_2445_ = v_snd_2485_;
v___y_2446_ = v___x_2467_;
v___y_2447_ = v_snd_2485_;
v___y_2448_ = v_fst_2480_;
v___y_2449_ = v___y_2462_;
v___y_2450_ = v___y_2463_;
v___y_2451_ = v___y_2464_;
v___y_2452_ = v___y_2465_;
goto v___jp_2440_;
}
else
{
lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2510_; 
v___x_2507_ = lean_obj_once(&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__1, &l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__1_once, _init_l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__1);
lean_inc(v_snd_2485_);
v___x_2508_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2508_, 0, v_snd_2485_);
if (v_isShared_2503_ == 0)
{
lean_ctor_set_tag(v___x_2502_, 7);
lean_ctor_set(v___x_2502_, 1, v___x_2508_);
lean_ctor_set(v___x_2502_, 0, v___x_2507_);
v___x_2510_ = v___x_2502_;
goto v_reusejp_2509_;
}
else
{
lean_object* v_reuseFailAlloc_2520_; 
v_reuseFailAlloc_2520_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2520_, 0, v___x_2507_);
lean_ctor_set(v_reuseFailAlloc_2520_, 1, v___x_2508_);
v___x_2510_ = v_reuseFailAlloc_2520_;
goto v_reusejp_2509_;
}
v_reusejp_2509_:
{
lean_object* v___x_2511_; 
v___x_2511_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1(v_cls_2457_, v___x_2510_, v___y_2462_, v___y_2463_, v___y_2464_, v___y_2465_);
if (lean_obj_tag(v___x_2511_) == 0)
{
lean_dec_ref_known(v___x_2511_, 1);
lean_inc(v_snd_2485_);
v___y_2441_ = v_fst_2500_;
v___y_2442_ = v___x_2490_;
v___y_2443_ = v_fst_2474_;
v___y_2444_ = v_fst_2484_;
v___y_2445_ = v_snd_2485_;
v___y_2446_ = v___x_2467_;
v___y_2447_ = v_snd_2485_;
v___y_2448_ = v_fst_2480_;
v___y_2449_ = v___y_2462_;
v___y_2450_ = v___y_2463_;
v___y_2451_ = v___y_2464_;
v___y_2452_ = v___y_2465_;
goto v___jp_2440_;
}
else
{
lean_object* v_a_2512_; lean_object* v___x_2514_; uint8_t v_isShared_2515_; uint8_t v_isSharedCheck_2519_; 
lean_dec(v_fst_2500_);
lean_dec_ref(v___x_2490_);
lean_dec(v_snd_2485_);
lean_dec(v_fst_2484_);
lean_dec(v_fst_2480_);
lean_dec(v_fst_2474_);
lean_dec_ref(v_givenNames_2421_);
lean_dec_ref(v_a_2417_);
v_a_2512_ = lean_ctor_get(v___x_2511_, 0);
v_isSharedCheck_2519_ = !lean_is_exclusive(v___x_2511_);
if (v_isSharedCheck_2519_ == 0)
{
v___x_2514_ = v___x_2511_;
v_isShared_2515_ = v_isSharedCheck_2519_;
goto v_resetjp_2513_;
}
else
{
lean_inc(v_a_2512_);
lean_dec(v___x_2511_);
v___x_2514_ = lean_box(0);
v_isShared_2515_ = v_isSharedCheck_2519_;
goto v_resetjp_2513_;
}
v_resetjp_2513_:
{
lean_object* v___x_2517_; 
if (v_isShared_2515_ == 0)
{
v___x_2517_ = v___x_2514_;
goto v_reusejp_2516_;
}
else
{
lean_object* v_reuseFailAlloc_2518_; 
v_reuseFailAlloc_2518_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2518_, 0, v_a_2512_);
v___x_2517_ = v_reuseFailAlloc_2518_;
goto v_reusejp_2516_;
}
v_reusejp_2516_:
{
return v___x_2517_;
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
lean_object* v_a_2525_; lean_object* v___x_2527_; uint8_t v_isShared_2528_; uint8_t v_isSharedCheck_2532_; 
lean_dec(v_fst_2480_);
lean_dec(v_fst_2474_);
lean_dec(v_a_2460_);
lean_dec_ref(v_givenNames_2421_);
lean_dec(v_majorFVarId_2420_);
lean_dec_ref(v_a_2417_);
v_a_2525_ = lean_ctor_get(v___x_2482_, 0);
v_isSharedCheck_2532_ = !lean_is_exclusive(v___x_2482_);
if (v_isSharedCheck_2532_ == 0)
{
v___x_2527_ = v___x_2482_;
v_isShared_2528_ = v_isSharedCheck_2532_;
goto v_resetjp_2526_;
}
else
{
lean_inc(v_a_2525_);
lean_dec(v___x_2482_);
v___x_2527_ = lean_box(0);
v_isShared_2528_ = v_isSharedCheck_2532_;
goto v_resetjp_2526_;
}
v_resetjp_2526_:
{
lean_object* v___x_2530_; 
if (v_isShared_2528_ == 0)
{
v___x_2530_ = v___x_2527_;
goto v_reusejp_2529_;
}
else
{
lean_object* v_reuseFailAlloc_2531_; 
v_reuseFailAlloc_2531_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2531_, 0, v_a_2525_);
v___x_2530_ = v_reuseFailAlloc_2531_;
goto v_reusejp_2529_;
}
v_reusejp_2529_:
{
return v___x_2530_;
}
}
}
}
else
{
lean_object* v_a_2533_; lean_object* v___x_2535_; uint8_t v_isShared_2536_; uint8_t v_isSharedCheck_2540_; 
lean_dec(v_fst_2474_);
lean_dec(v_a_2460_);
lean_dec_ref(v_givenNames_2421_);
lean_dec(v_majorFVarId_2420_);
lean_dec_ref(v_a_2417_);
v_a_2533_ = lean_ctor_get(v___x_2478_, 0);
v_isSharedCheck_2540_ = !lean_is_exclusive(v___x_2478_);
if (v_isSharedCheck_2540_ == 0)
{
v___x_2535_ = v___x_2478_;
v_isShared_2536_ = v_isSharedCheck_2540_;
goto v_resetjp_2534_;
}
else
{
lean_inc(v_a_2533_);
lean_dec(v___x_2478_);
v___x_2535_ = lean_box(0);
v_isShared_2536_ = v_isSharedCheck_2540_;
goto v_resetjp_2534_;
}
v_resetjp_2534_:
{
lean_object* v___x_2538_; 
if (v_isShared_2536_ == 0)
{
v___x_2538_ = v___x_2535_;
goto v_reusejp_2537_;
}
else
{
lean_object* v_reuseFailAlloc_2539_; 
v_reuseFailAlloc_2539_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2539_, 0, v_a_2533_);
v___x_2538_ = v_reuseFailAlloc_2539_;
goto v_reusejp_2537_;
}
v_reusejp_2537_:
{
return v___x_2538_;
}
}
}
}
else
{
lean_object* v_a_2541_; lean_object* v___x_2543_; uint8_t v_isShared_2544_; uint8_t v_isSharedCheck_2548_; 
lean_dec(v_a_2460_);
lean_dec_ref(v_givenNames_2421_);
lean_dec(v_majorFVarId_2420_);
lean_dec_ref(v_a_2417_);
v_a_2541_ = lean_ctor_get(v___x_2472_, 0);
v_isSharedCheck_2548_ = !lean_is_exclusive(v___x_2472_);
if (v_isSharedCheck_2548_ == 0)
{
v___x_2543_ = v___x_2472_;
v_isShared_2544_ = v_isSharedCheck_2548_;
goto v_resetjp_2542_;
}
else
{
lean_inc(v_a_2541_);
lean_dec(v___x_2472_);
v___x_2543_ = lean_box(0);
v_isShared_2544_ = v_isSharedCheck_2548_;
goto v_resetjp_2542_;
}
v_resetjp_2542_:
{
lean_object* v___x_2546_; 
if (v_isShared_2544_ == 0)
{
v___x_2546_ = v___x_2543_;
goto v_reusejp_2545_;
}
else
{
lean_object* v_reuseFailAlloc_2547_; 
v_reuseFailAlloc_2547_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2547_, 0, v_a_2541_);
v___x_2546_ = v_reuseFailAlloc_2547_;
goto v_reusejp_2545_;
}
v_reusejp_2545_:
{
return v___x_2546_;
}
}
}
}
}
else
{
lean_object* v_a_2584_; lean_object* v___x_2586_; uint8_t v_isShared_2587_; uint8_t v_isSharedCheck_2591_; 
lean_dec(v_recursorName_2422_);
lean_dec_ref(v_givenNames_2421_);
lean_dec(v_majorFVarId_2420_);
lean_dec(v_mvarId_2418_);
lean_dec_ref(v_a_2417_);
v_a_2584_ = lean_ctor_get(v___x_2459_, 0);
v_isSharedCheck_2591_ = !lean_is_exclusive(v___x_2459_);
if (v_isSharedCheck_2591_ == 0)
{
v___x_2586_ = v___x_2459_;
v_isShared_2587_ = v_isSharedCheck_2591_;
goto v_resetjp_2585_;
}
else
{
lean_inc(v_a_2584_);
lean_dec(v___x_2459_);
v___x_2586_ = lean_box(0);
v_isShared_2587_ = v_isSharedCheck_2591_;
goto v_resetjp_2585_;
}
v_resetjp_2585_:
{
lean_object* v___x_2589_; 
if (v_isShared_2587_ == 0)
{
v___x_2589_ = v___x_2586_;
goto v_reusejp_2588_;
}
else
{
lean_object* v_reuseFailAlloc_2590_; 
v_reuseFailAlloc_2590_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2590_, 0, v_a_2584_);
v___x_2589_ = v_reuseFailAlloc_2590_;
goto v_reusejp_2588_;
}
v_reusejp_2588_:
{
return v___x_2589_;
}
}
}
}
else
{
lean_object* v_a_2592_; lean_object* v___x_2594_; uint8_t v_isShared_2595_; uint8_t v_isSharedCheck_2599_; 
lean_dec(v_recursorName_2422_);
lean_dec_ref(v_givenNames_2421_);
lean_dec(v_majorFVarId_2420_);
lean_dec_ref(v_val_2419_);
lean_dec(v_mvarId_2418_);
lean_dec_ref(v_a_2417_);
v_a_2592_ = lean_ctor_get(v___x_2458_, 0);
v_isSharedCheck_2599_ = !lean_is_exclusive(v___x_2458_);
if (v_isSharedCheck_2599_ == 0)
{
v___x_2594_ = v___x_2458_;
v_isShared_2595_ = v_isSharedCheck_2599_;
goto v_resetjp_2593_;
}
else
{
lean_inc(v_a_2592_);
lean_dec(v___x_2458_);
v___x_2594_ = lean_box(0);
v_isShared_2595_ = v_isSharedCheck_2599_;
goto v_resetjp_2593_;
}
v_resetjp_2593_:
{
lean_object* v___x_2597_; 
if (v_isShared_2595_ == 0)
{
v___x_2597_ = v___x_2594_;
goto v_reusejp_2596_;
}
else
{
lean_object* v_reuseFailAlloc_2598_; 
v_reuseFailAlloc_2598_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2598_, 0, v_a_2592_);
v___x_2597_ = v_reuseFailAlloc_2598_;
goto v_reusejp_2596_;
}
v_reusejp_2596_:
{
return v___x_2597_;
}
}
}
v___jp_2440_:
{
size_t v_sz_2453_; lean_object* v___x_2454_; lean_object* v___f_2455_; lean_object* v___x_2456_; 
v_sz_2453_ = lean_array_size(v___y_2448_);
v___x_2454_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__3(v_sz_2453_, v___y_2446_, v___y_2448_);
v___f_2455_ = lean_alloc_closure((void*)(l_Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4___lam__0___boxed), 14, 9);
lean_closure_set(v___f_2455_, 0, v___y_2445_);
lean_closure_set(v___f_2455_, 1, v___x_2439_);
lean_closure_set(v___f_2455_, 2, v___y_2444_);
lean_closure_set(v___f_2455_, 3, v_a_2417_);
lean_closure_set(v___f_2455_, 4, v___x_2454_);
lean_closure_set(v___f_2455_, 5, v_givenNames_2421_);
lean_closure_set(v___f_2455_, 6, v___y_2443_);
lean_closure_set(v___f_2455_, 7, v___y_2442_);
lean_closure_set(v___f_2455_, 8, v___y_2441_);
v___x_2456_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___redArg(v___y_2447_, v___f_2455_, v___y_2449_, v___y_2450_, v___y_2451_, v___y_2452_);
return v___x_2456_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___boxed(lean_object* v_a_2600_, lean_object* v_mvarId_2601_, lean_object* v_val_2602_, lean_object* v_majorFVarId_2603_, lean_object* v_givenNames_2604_, lean_object* v_recursorName_2605_, lean_object* v_x_2606_, lean_object* v_x_2607_, lean_object* v_x_2608_, lean_object* v___y_2609_, lean_object* v___y_2610_, lean_object* v___y_2611_, lean_object* v___y_2612_, lean_object* v___y_2613_){
_start:
{
lean_object* v_res_2614_; 
v_res_2614_ = l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4(v_a_2600_, v_mvarId_2601_, v_val_2602_, v_majorFVarId_2603_, v_givenNames_2604_, v_recursorName_2605_, v_x_2606_, v_x_2607_, v_x_2608_, v___y_2609_, v___y_2610_, v___y_2611_, v___y_2612_);
lean_dec(v___y_2612_);
lean_dec_ref(v___y_2611_);
lean_dec(v___y_2610_);
lean_dec_ref(v___y_2609_);
return v_res_2614_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4(lean_object* v_mvarId_2615_, lean_object* v_val_2616_, lean_object* v_a_2617_, lean_object* v_majorFVarId_2618_, lean_object* v_givenNames_2619_, lean_object* v_recursorName_2620_, lean_object* v_x_2621_, lean_object* v_x_2622_, lean_object* v_x_2623_, lean_object* v___y_2624_, lean_object* v___y_2625_, lean_object* v___y_2626_, lean_object* v___y_2627_){
_start:
{
if (lean_obj_tag(v_x_2621_) == 5)
{
lean_object* v_fn_2629_; lean_object* v_arg_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v___x_2633_; lean_object* v___x_2634_; 
v_fn_2629_ = lean_ctor_get(v_x_2621_, 0);
lean_inc_ref(v_fn_2629_);
v_arg_2630_ = lean_ctor_get(v_x_2621_, 1);
lean_inc_ref(v_arg_2630_);
lean_dec_ref_known(v_x_2621_, 2);
v___x_2631_ = lean_array_set(v_x_2622_, v_x_2623_, v_arg_2630_);
v___x_2632_ = lean_unsigned_to_nat(1u);
v___x_2633_ = lean_nat_sub(v_x_2623_, v___x_2632_);
v___x_2634_ = l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4(v_a_2617_, v_mvarId_2615_, v_val_2616_, v_majorFVarId_2618_, v_givenNames_2619_, v_recursorName_2620_, v_fn_2629_, v___x_2631_, v___x_2633_, v___y_2624_, v___y_2625_, v___y_2626_, v___y_2627_);
return v___x_2634_;
}
else
{
uint8_t v_depElim_2635_; lean_object* v_paramsPos_2636_; lean_object* v___x_2637_; lean_object* v___y_2639_; lean_object* v___y_2640_; lean_object* v___y_2641_; lean_object* v___y_2642_; lean_object* v___y_2643_; lean_object* v___y_2644_; size_t v___y_2645_; lean_object* v___y_2646_; lean_object* v___y_2647_; lean_object* v___y_2648_; lean_object* v___y_2649_; lean_object* v___y_2650_; lean_object* v_cls_2655_; lean_object* v___x_2656_; 
lean_dec_ref(v_x_2621_);
v_depElim_2635_ = lean_ctor_get_uint8(v_a_2617_, sizeof(void*)*8);
v_paramsPos_2636_ = lean_ctor_get(v_a_2617_, 5);
v___x_2637_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__1));
v_cls_2655_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__2));
lean_inc(v_paramsPos_2636_);
lean_inc_ref(v_val_2616_);
lean_inc(v_mvarId_2615_);
v___x_2656_ = l_List_forM___at___00Lean_MVarId_induction_spec__0(v_x_2622_, v_mvarId_2615_, v_val_2616_, v_paramsPos_2636_, v___y_2624_, v___y_2625_, v___y_2626_, v___y_2627_);
lean_dec_ref(v_x_2622_);
if (lean_obj_tag(v___x_2656_) == 0)
{
lean_object* v___x_2657_; 
lean_dec_ref_known(v___x_2656_, 1);
lean_inc_ref(v_a_2617_);
lean_inc(v_mvarId_2615_);
v___x_2657_ = l_Lean_Meta_getMajorTypeIndices(v_mvarId_2615_, v___x_2637_, v_a_2617_, v_val_2616_, v___y_2624_, v___y_2625_, v___y_2626_, v___y_2627_);
if (lean_obj_tag(v___x_2657_) == 0)
{
lean_object* v_a_2658_; lean_object* v___y_2660_; lean_object* v___y_2661_; lean_object* v___y_2662_; lean_object* v___y_2663_; lean_object* v___x_2747_; 
v_a_2658_ = lean_ctor_get(v___x_2657_, 0);
lean_inc(v_a_2658_);
lean_dec_ref_known(v___x_2657_, 1);
lean_inc(v_mvarId_2615_);
v___x_2747_ = l_Lean_MVarId_getType(v_mvarId_2615_, v___y_2624_, v___y_2625_, v___y_2626_, v___y_2627_);
if (lean_obj_tag(v___x_2747_) == 0)
{
if (v_depElim_2635_ == 0)
{
lean_object* v_a_2748_; lean_object* v___x_2749_; lean_object* v_a_2750_; lean_object* v___x_2752_; uint8_t v_isShared_2753_; uint8_t v_isSharedCheck_2773_; 
v_a_2748_ = lean_ctor_get(v___x_2747_, 0);
lean_inc(v_a_2748_);
lean_dec_ref_known(v___x_2747_, 1);
lean_inc(v_majorFVarId_2618_);
v___x_2749_ = l_Lean_exprDependsOn___at___00Lean_Meta_getMajorTypeIndices_spec__2___redArg(v_a_2748_, v_majorFVarId_2618_, v___y_2625_);
v_a_2750_ = lean_ctor_get(v___x_2749_, 0);
v_isSharedCheck_2773_ = !lean_is_exclusive(v___x_2749_);
if (v_isSharedCheck_2773_ == 0)
{
v___x_2752_ = v___x_2749_;
v_isShared_2753_ = v_isSharedCheck_2773_;
goto v_resetjp_2751_;
}
else
{
lean_inc(v_a_2750_);
lean_dec(v___x_2749_);
v___x_2752_ = lean_box(0);
v_isShared_2753_ = v_isSharedCheck_2773_;
goto v_resetjp_2751_;
}
v_resetjp_2751_:
{
uint8_t v___x_2754_; 
v___x_2754_ = lean_unbox(v_a_2750_);
lean_dec(v_a_2750_);
if (v___x_2754_ == 0)
{
lean_del_object(v___x_2752_);
lean_dec(v_recursorName_2620_);
v___y_2660_ = v___y_2624_;
v___y_2661_ = v___y_2625_;
v___y_2662_ = v___y_2626_;
v___y_2663_ = v___y_2627_;
goto v___jp_2659_;
}
else
{
lean_object* v___x_2756_; 
lean_inc(v_mvarId_2615_);
if (v_isShared_2753_ == 0)
{
lean_ctor_set_tag(v___x_2752_, 1);
lean_ctor_set(v___x_2752_, 0, v_mvarId_2615_);
v___x_2756_ = v___x_2752_;
goto v_reusejp_2755_;
}
else
{
lean_object* v_reuseFailAlloc_2772_; 
v_reuseFailAlloc_2772_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2772_, 0, v_mvarId_2615_);
v___x_2756_ = v_reuseFailAlloc_2772_;
goto v_reusejp_2755_;
}
v_reusejp_2755_:
{
lean_object* v___x_2757_; lean_object* v___x_2758_; lean_object* v___x_2759_; lean_object* v___x_2760_; lean_object* v___x_2761_; lean_object* v___x_2762_; lean_object* v___x_2763_; 
v___x_2757_ = lean_obj_once(&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__3, &l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__3_once, _init_l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__3);
v___x_2758_ = l_Lean_MessageData_ofName(v_recursorName_2620_);
v___x_2759_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2759_, 0, v___x_2757_);
lean_ctor_set(v___x_2759_, 1, v___x_2758_);
v___x_2760_ = lean_obj_once(&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__5, &l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__5_once, _init_l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__5);
v___x_2761_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2761_, 0, v___x_2759_);
lean_ctor_set(v___x_2761_, 1, v___x_2760_);
v___x_2762_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2762_, 0, v___x_2761_);
v___x_2763_ = l_Lean_Meta_throwTacticEx___redArg(v___x_2637_, v___x_2756_, v___x_2762_, v___y_2624_, v___y_2625_, v___y_2626_, v___y_2627_);
lean_dec_ref_known(v___x_2762_, 1);
if (lean_obj_tag(v___x_2763_) == 0)
{
lean_dec_ref_known(v___x_2763_, 1);
v___y_2660_ = v___y_2624_;
v___y_2661_ = v___y_2625_;
v___y_2662_ = v___y_2626_;
v___y_2663_ = v___y_2627_;
goto v___jp_2659_;
}
else
{
lean_object* v_a_2764_; lean_object* v___x_2766_; uint8_t v_isShared_2767_; uint8_t v_isSharedCheck_2771_; 
lean_dec(v_a_2658_);
lean_dec_ref(v_givenNames_2619_);
lean_dec(v_majorFVarId_2618_);
lean_dec_ref(v_a_2617_);
lean_dec(v_mvarId_2615_);
v_a_2764_ = lean_ctor_get(v___x_2763_, 0);
v_isSharedCheck_2771_ = !lean_is_exclusive(v___x_2763_);
if (v_isSharedCheck_2771_ == 0)
{
v___x_2766_ = v___x_2763_;
v_isShared_2767_ = v_isSharedCheck_2771_;
goto v_resetjp_2765_;
}
else
{
lean_inc(v_a_2764_);
lean_dec(v___x_2763_);
v___x_2766_ = lean_box(0);
v_isShared_2767_ = v_isSharedCheck_2771_;
goto v_resetjp_2765_;
}
v_resetjp_2765_:
{
lean_object* v___x_2769_; 
if (v_isShared_2767_ == 0)
{
v___x_2769_ = v___x_2766_;
goto v_reusejp_2768_;
}
else
{
lean_object* v_reuseFailAlloc_2770_; 
v_reuseFailAlloc_2770_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2770_, 0, v_a_2764_);
v___x_2769_ = v_reuseFailAlloc_2770_;
goto v_reusejp_2768_;
}
v_reusejp_2768_:
{
return v___x_2769_;
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v___x_2747_, 1);
lean_dec(v_recursorName_2620_);
v___y_2660_ = v___y_2624_;
v___y_2661_ = v___y_2625_;
v___y_2662_ = v___y_2626_;
v___y_2663_ = v___y_2627_;
goto v___jp_2659_;
}
}
else
{
lean_object* v_a_2774_; lean_object* v___x_2776_; uint8_t v_isShared_2777_; uint8_t v_isSharedCheck_2781_; 
lean_dec(v_a_2658_);
lean_dec(v_recursorName_2620_);
lean_dec_ref(v_givenNames_2619_);
lean_dec(v_majorFVarId_2618_);
lean_dec_ref(v_a_2617_);
lean_dec(v_mvarId_2615_);
v_a_2774_ = lean_ctor_get(v___x_2747_, 0);
v_isSharedCheck_2781_ = !lean_is_exclusive(v___x_2747_);
if (v_isSharedCheck_2781_ == 0)
{
v___x_2776_ = v___x_2747_;
v_isShared_2777_ = v_isSharedCheck_2781_;
goto v_resetjp_2775_;
}
else
{
lean_inc(v_a_2774_);
lean_dec(v___x_2747_);
v___x_2776_ = lean_box(0);
v_isShared_2777_ = v_isSharedCheck_2781_;
goto v_resetjp_2775_;
}
v_resetjp_2775_:
{
lean_object* v___x_2779_; 
if (v_isShared_2777_ == 0)
{
v___x_2779_ = v___x_2776_;
goto v_reusejp_2778_;
}
else
{
lean_object* v_reuseFailAlloc_2780_; 
v_reuseFailAlloc_2780_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2780_, 0, v_a_2774_);
v___x_2779_ = v_reuseFailAlloc_2780_;
goto v_reusejp_2778_;
}
v_reusejp_2778_:
{
return v___x_2779_;
}
}
}
v___jp_2659_:
{
size_t v_sz_2664_; size_t v___x_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; uint8_t v___x_2668_; uint8_t v___x_2669_; lean_object* v___x_2670_; 
v_sz_2664_ = lean_array_size(v_a_2658_);
v___x_2665_ = ((size_t)0ULL);
lean_inc(v_a_2658_);
v___x_2666_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_induction_spec__1(v_sz_2664_, v___x_2665_, v_a_2658_);
lean_inc(v_majorFVarId_2618_);
v___x_2667_ = lean_array_push(v___x_2666_, v_majorFVarId_2618_);
v___x_2668_ = 1;
v___x_2669_ = 0;
v___x_2670_ = l_Lean_MVarId_revert(v_mvarId_2615_, v___x_2667_, v___x_2668_, v___x_2669_, v___y_2660_, v___y_2661_, v___y_2662_, v___y_2663_);
if (lean_obj_tag(v___x_2670_) == 0)
{
lean_object* v_a_2671_; lean_object* v_fst_2672_; lean_object* v_snd_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; 
v_a_2671_ = lean_ctor_get(v___x_2670_, 0);
lean_inc(v_a_2671_);
lean_dec_ref_known(v___x_2670_, 1);
v_fst_2672_ = lean_ctor_get(v_a_2671_, 0);
lean_inc(v_fst_2672_);
v_snd_2673_ = lean_ctor_get(v_a_2671_, 1);
lean_inc(v_snd_2673_);
lean_dec(v_a_2671_);
v___x_2674_ = lean_array_get_size(v_a_2658_);
v___x_2675_ = lean_box(0);
v___x_2676_ = l_Lean_Meta_introNCore(v_snd_2673_, v___x_2674_, v___x_2675_, v___x_2669_, v___x_2668_, v___y_2660_, v___y_2661_, v___y_2662_, v___y_2663_);
if (lean_obj_tag(v___x_2676_) == 0)
{
lean_object* v_a_2677_; lean_object* v_fst_2678_; lean_object* v_snd_2679_; lean_object* v___x_2680_; 
v_a_2677_ = lean_ctor_get(v___x_2676_, 0);
lean_inc(v_a_2677_);
lean_dec_ref_known(v___x_2676_, 1);
v_fst_2678_ = lean_ctor_get(v_a_2677_, 0);
lean_inc(v_fst_2678_);
v_snd_2679_ = lean_ctor_get(v_a_2677_, 1);
lean_inc(v_snd_2679_);
lean_dec(v_a_2677_);
v___x_2680_ = l_Lean_Meta_intro1Core(v_snd_2679_, v___x_2668_, v___y_2660_, v___y_2661_, v___y_2662_, v___y_2663_);
if (lean_obj_tag(v___x_2680_) == 0)
{
lean_object* v_a_2681_; lean_object* v_fst_2682_; lean_object* v_snd_2683_; lean_object* v___x_2685_; uint8_t v_isShared_2686_; uint8_t v_isSharedCheck_2722_; 
v_a_2681_ = lean_ctor_get(v___x_2680_, 0);
lean_inc(v_a_2681_);
lean_dec_ref_known(v___x_2680_, 1);
v_fst_2682_ = lean_ctor_get(v_a_2681_, 0);
v_snd_2683_ = lean_ctor_get(v_a_2681_, 1);
v_isSharedCheck_2722_ = !lean_is_exclusive(v_a_2681_);
if (v_isSharedCheck_2722_ == 0)
{
v___x_2685_ = v_a_2681_;
v_isShared_2686_ = v_isSharedCheck_2722_;
goto v_resetjp_2684_;
}
else
{
lean_inc(v_snd_2683_);
lean_inc(v_fst_2682_);
lean_dec(v_a_2681_);
v___x_2685_ = lean_box(0);
v_isShared_2686_ = v_isSharedCheck_2722_;
goto v_resetjp_2684_;
}
v_resetjp_2684_:
{
lean_object* v___x_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; lean_object* v___x_2690_; lean_object* v___x_2692_; 
v___x_2687_ = lean_box(0);
lean_inc(v_fst_2682_);
v___x_2688_ = l_Lean_mkFVar(v_fst_2682_);
lean_inc_ref(v___x_2688_);
v___x_2689_ = l_Lean_Meta_FVarSubst_insert(v___x_2687_, v_majorFVarId_2618_, v___x_2688_);
v___x_2690_ = lean_unsigned_to_nat(0u);
if (v_isShared_2686_ == 0)
{
lean_ctor_set(v___x_2685_, 1, v___x_2690_);
lean_ctor_set(v___x_2685_, 0, v___x_2689_);
v___x_2692_ = v___x_2685_;
goto v_reusejp_2691_;
}
else
{
lean_object* v_reuseFailAlloc_2721_; 
v_reuseFailAlloc_2721_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2721_, 0, v___x_2689_);
lean_ctor_set(v_reuseFailAlloc_2721_, 1, v___x_2690_);
v___x_2692_ = v_reuseFailAlloc_2721_;
goto v_reusejp_2691_;
}
v_reusejp_2691_:
{
lean_object* v___x_2693_; lean_object* v_toCold_2694_; lean_object* v_options_2695_; uint8_t v_hasTrace_2696_; 
v___x_2693_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_induction_spec__2(v_fst_2678_, v_a_2658_, v_sz_2664_, v___x_2665_, v___x_2692_);
lean_dec(v_a_2658_);
v_toCold_2694_ = lean_ctor_get(v___y_2662_, 0);
v_options_2695_ = lean_ctor_get(v_toCold_2694_, 2);
v_hasTrace_2696_ = lean_ctor_get_uint8(v_options_2695_, sizeof(void*)*1);
if (v_hasTrace_2696_ == 0)
{
lean_object* v_fst_2697_; 
v_fst_2697_ = lean_ctor_get(v___x_2693_, 0);
lean_inc(v_fst_2697_);
lean_dec_ref(v___x_2693_);
lean_inc(v_snd_2683_);
v___y_2639_ = v_fst_2672_;
v___y_2640_ = v_fst_2682_;
v___y_2641_ = v_fst_2697_;
v___y_2642_ = v___x_2688_;
v___y_2643_ = v_snd_2683_;
v___y_2644_ = v_fst_2678_;
v___y_2645_ = v___x_2665_;
v___y_2646_ = v_snd_2683_;
v___y_2647_ = v___y_2660_;
v___y_2648_ = v___y_2661_;
v___y_2649_ = v___y_2662_;
v___y_2650_ = v___y_2663_;
goto v___jp_2638_;
}
else
{
lean_object* v_fst_2698_; lean_object* v___x_2700_; uint8_t v_isShared_2701_; uint8_t v_isSharedCheck_2719_; 
v_fst_2698_ = lean_ctor_get(v___x_2693_, 0);
v_isSharedCheck_2719_ = !lean_is_exclusive(v___x_2693_);
if (v_isSharedCheck_2719_ == 0)
{
lean_object* v_unused_2720_; 
v_unused_2720_ = lean_ctor_get(v___x_2693_, 1);
lean_dec(v_unused_2720_);
v___x_2700_ = v___x_2693_;
v_isShared_2701_ = v_isSharedCheck_2719_;
goto v_resetjp_2699_;
}
else
{
lean_inc(v_fst_2698_);
lean_dec(v___x_2693_);
v___x_2700_ = lean_box(0);
v_isShared_2701_ = v_isSharedCheck_2719_;
goto v_resetjp_2699_;
}
v_resetjp_2699_:
{
lean_object* v_inheritedTraceOptions_2702_; lean_object* v___x_2703_; uint8_t v___x_2704_; 
v_inheritedTraceOptions_2702_ = lean_ctor_get(v_toCold_2694_, 11);
v___x_2703_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__5, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__5_once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__5);
v___x_2704_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2702_, v_options_2695_, v___x_2703_);
if (v___x_2704_ == 0)
{
lean_del_object(v___x_2700_);
lean_inc(v_snd_2683_);
v___y_2639_ = v_fst_2672_;
v___y_2640_ = v_fst_2682_;
v___y_2641_ = v_fst_2698_;
v___y_2642_ = v___x_2688_;
v___y_2643_ = v_snd_2683_;
v___y_2644_ = v_fst_2678_;
v___y_2645_ = v___x_2665_;
v___y_2646_ = v_snd_2683_;
v___y_2647_ = v___y_2660_;
v___y_2648_ = v___y_2661_;
v___y_2649_ = v___y_2662_;
v___y_2650_ = v___y_2663_;
goto v___jp_2638_;
}
else
{
lean_object* v___x_2705_; lean_object* v___x_2706_; lean_object* v___x_2708_; 
v___x_2705_ = lean_obj_once(&l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__1, &l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__1_once, _init_l_Lean_Expr_withAppAux___at___00Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4_spec__4___closed__1);
lean_inc(v_snd_2683_);
v___x_2706_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2706_, 0, v_snd_2683_);
if (v_isShared_2701_ == 0)
{
lean_ctor_set_tag(v___x_2700_, 7);
lean_ctor_set(v___x_2700_, 1, v___x_2706_);
lean_ctor_set(v___x_2700_, 0, v___x_2705_);
v___x_2708_ = v___x_2700_;
goto v_reusejp_2707_;
}
else
{
lean_object* v_reuseFailAlloc_2718_; 
v_reuseFailAlloc_2718_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2718_, 0, v___x_2705_);
lean_ctor_set(v_reuseFailAlloc_2718_, 1, v___x_2706_);
v___x_2708_ = v_reuseFailAlloc_2718_;
goto v_reusejp_2707_;
}
v_reusejp_2707_:
{
lean_object* v___x_2709_; 
v___x_2709_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1(v_cls_2655_, v___x_2708_, v___y_2660_, v___y_2661_, v___y_2662_, v___y_2663_);
if (lean_obj_tag(v___x_2709_) == 0)
{
lean_dec_ref_known(v___x_2709_, 1);
lean_inc(v_snd_2683_);
v___y_2639_ = v_fst_2672_;
v___y_2640_ = v_fst_2682_;
v___y_2641_ = v_fst_2698_;
v___y_2642_ = v___x_2688_;
v___y_2643_ = v_snd_2683_;
v___y_2644_ = v_fst_2678_;
v___y_2645_ = v___x_2665_;
v___y_2646_ = v_snd_2683_;
v___y_2647_ = v___y_2660_;
v___y_2648_ = v___y_2661_;
v___y_2649_ = v___y_2662_;
v___y_2650_ = v___y_2663_;
goto v___jp_2638_;
}
else
{
lean_object* v_a_2710_; lean_object* v___x_2712_; uint8_t v_isShared_2713_; uint8_t v_isSharedCheck_2717_; 
lean_dec(v_fst_2698_);
lean_dec_ref(v___x_2688_);
lean_dec(v_snd_2683_);
lean_dec(v_fst_2682_);
lean_dec(v_fst_2678_);
lean_dec(v_fst_2672_);
lean_dec_ref(v_givenNames_2619_);
lean_dec_ref(v_a_2617_);
v_a_2710_ = lean_ctor_get(v___x_2709_, 0);
v_isSharedCheck_2717_ = !lean_is_exclusive(v___x_2709_);
if (v_isSharedCheck_2717_ == 0)
{
v___x_2712_ = v___x_2709_;
v_isShared_2713_ = v_isSharedCheck_2717_;
goto v_resetjp_2711_;
}
else
{
lean_inc(v_a_2710_);
lean_dec(v___x_2709_);
v___x_2712_ = lean_box(0);
v_isShared_2713_ = v_isSharedCheck_2717_;
goto v_resetjp_2711_;
}
v_resetjp_2711_:
{
lean_object* v___x_2715_; 
if (v_isShared_2713_ == 0)
{
v___x_2715_ = v___x_2712_;
goto v_reusejp_2714_;
}
else
{
lean_object* v_reuseFailAlloc_2716_; 
v_reuseFailAlloc_2716_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2716_, 0, v_a_2710_);
v___x_2715_ = v_reuseFailAlloc_2716_;
goto v_reusejp_2714_;
}
v_reusejp_2714_:
{
return v___x_2715_;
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
lean_object* v_a_2723_; lean_object* v___x_2725_; uint8_t v_isShared_2726_; uint8_t v_isSharedCheck_2730_; 
lean_dec(v_fst_2678_);
lean_dec(v_fst_2672_);
lean_dec(v_a_2658_);
lean_dec_ref(v_givenNames_2619_);
lean_dec(v_majorFVarId_2618_);
lean_dec_ref(v_a_2617_);
v_a_2723_ = lean_ctor_get(v___x_2680_, 0);
v_isSharedCheck_2730_ = !lean_is_exclusive(v___x_2680_);
if (v_isSharedCheck_2730_ == 0)
{
v___x_2725_ = v___x_2680_;
v_isShared_2726_ = v_isSharedCheck_2730_;
goto v_resetjp_2724_;
}
else
{
lean_inc(v_a_2723_);
lean_dec(v___x_2680_);
v___x_2725_ = lean_box(0);
v_isShared_2726_ = v_isSharedCheck_2730_;
goto v_resetjp_2724_;
}
v_resetjp_2724_:
{
lean_object* v___x_2728_; 
if (v_isShared_2726_ == 0)
{
v___x_2728_ = v___x_2725_;
goto v_reusejp_2727_;
}
else
{
lean_object* v_reuseFailAlloc_2729_; 
v_reuseFailAlloc_2729_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2729_, 0, v_a_2723_);
v___x_2728_ = v_reuseFailAlloc_2729_;
goto v_reusejp_2727_;
}
v_reusejp_2727_:
{
return v___x_2728_;
}
}
}
}
else
{
lean_object* v_a_2731_; lean_object* v___x_2733_; uint8_t v_isShared_2734_; uint8_t v_isSharedCheck_2738_; 
lean_dec(v_fst_2672_);
lean_dec(v_a_2658_);
lean_dec_ref(v_givenNames_2619_);
lean_dec(v_majorFVarId_2618_);
lean_dec_ref(v_a_2617_);
v_a_2731_ = lean_ctor_get(v___x_2676_, 0);
v_isSharedCheck_2738_ = !lean_is_exclusive(v___x_2676_);
if (v_isSharedCheck_2738_ == 0)
{
v___x_2733_ = v___x_2676_;
v_isShared_2734_ = v_isSharedCheck_2738_;
goto v_resetjp_2732_;
}
else
{
lean_inc(v_a_2731_);
lean_dec(v___x_2676_);
v___x_2733_ = lean_box(0);
v_isShared_2734_ = v_isSharedCheck_2738_;
goto v_resetjp_2732_;
}
v_resetjp_2732_:
{
lean_object* v___x_2736_; 
if (v_isShared_2734_ == 0)
{
v___x_2736_ = v___x_2733_;
goto v_reusejp_2735_;
}
else
{
lean_object* v_reuseFailAlloc_2737_; 
v_reuseFailAlloc_2737_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2737_, 0, v_a_2731_);
v___x_2736_ = v_reuseFailAlloc_2737_;
goto v_reusejp_2735_;
}
v_reusejp_2735_:
{
return v___x_2736_;
}
}
}
}
else
{
lean_object* v_a_2739_; lean_object* v___x_2741_; uint8_t v_isShared_2742_; uint8_t v_isSharedCheck_2746_; 
lean_dec(v_a_2658_);
lean_dec_ref(v_givenNames_2619_);
lean_dec(v_majorFVarId_2618_);
lean_dec_ref(v_a_2617_);
v_a_2739_ = lean_ctor_get(v___x_2670_, 0);
v_isSharedCheck_2746_ = !lean_is_exclusive(v___x_2670_);
if (v_isSharedCheck_2746_ == 0)
{
v___x_2741_ = v___x_2670_;
v_isShared_2742_ = v_isSharedCheck_2746_;
goto v_resetjp_2740_;
}
else
{
lean_inc(v_a_2739_);
lean_dec(v___x_2670_);
v___x_2741_ = lean_box(0);
v_isShared_2742_ = v_isSharedCheck_2746_;
goto v_resetjp_2740_;
}
v_resetjp_2740_:
{
lean_object* v___x_2744_; 
if (v_isShared_2742_ == 0)
{
v___x_2744_ = v___x_2741_;
goto v_reusejp_2743_;
}
else
{
lean_object* v_reuseFailAlloc_2745_; 
v_reuseFailAlloc_2745_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2745_, 0, v_a_2739_);
v___x_2744_ = v_reuseFailAlloc_2745_;
goto v_reusejp_2743_;
}
v_reusejp_2743_:
{
return v___x_2744_;
}
}
}
}
}
else
{
lean_object* v_a_2782_; lean_object* v___x_2784_; uint8_t v_isShared_2785_; uint8_t v_isSharedCheck_2789_; 
lean_dec(v_recursorName_2620_);
lean_dec_ref(v_givenNames_2619_);
lean_dec(v_majorFVarId_2618_);
lean_dec_ref(v_a_2617_);
lean_dec(v_mvarId_2615_);
v_a_2782_ = lean_ctor_get(v___x_2657_, 0);
v_isSharedCheck_2789_ = !lean_is_exclusive(v___x_2657_);
if (v_isSharedCheck_2789_ == 0)
{
v___x_2784_ = v___x_2657_;
v_isShared_2785_ = v_isSharedCheck_2789_;
goto v_resetjp_2783_;
}
else
{
lean_inc(v_a_2782_);
lean_dec(v___x_2657_);
v___x_2784_ = lean_box(0);
v_isShared_2785_ = v_isSharedCheck_2789_;
goto v_resetjp_2783_;
}
v_resetjp_2783_:
{
lean_object* v___x_2787_; 
if (v_isShared_2785_ == 0)
{
v___x_2787_ = v___x_2784_;
goto v_reusejp_2786_;
}
else
{
lean_object* v_reuseFailAlloc_2788_; 
v_reuseFailAlloc_2788_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2788_, 0, v_a_2782_);
v___x_2787_ = v_reuseFailAlloc_2788_;
goto v_reusejp_2786_;
}
v_reusejp_2786_:
{
return v___x_2787_;
}
}
}
}
else
{
lean_object* v_a_2790_; lean_object* v___x_2792_; uint8_t v_isShared_2793_; uint8_t v_isSharedCheck_2797_; 
lean_dec(v_recursorName_2620_);
lean_dec_ref(v_givenNames_2619_);
lean_dec(v_majorFVarId_2618_);
lean_dec_ref(v_a_2617_);
lean_dec_ref(v_val_2616_);
lean_dec(v_mvarId_2615_);
v_a_2790_ = lean_ctor_get(v___x_2656_, 0);
v_isSharedCheck_2797_ = !lean_is_exclusive(v___x_2656_);
if (v_isSharedCheck_2797_ == 0)
{
v___x_2792_ = v___x_2656_;
v_isShared_2793_ = v_isSharedCheck_2797_;
goto v_resetjp_2791_;
}
else
{
lean_inc(v_a_2790_);
lean_dec(v___x_2656_);
v___x_2792_ = lean_box(0);
v_isShared_2793_ = v_isSharedCheck_2797_;
goto v_resetjp_2791_;
}
v_resetjp_2791_:
{
lean_object* v___x_2795_; 
if (v_isShared_2793_ == 0)
{
v___x_2795_ = v___x_2792_;
goto v_reusejp_2794_;
}
else
{
lean_object* v_reuseFailAlloc_2796_; 
v_reuseFailAlloc_2796_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2796_, 0, v_a_2790_);
v___x_2795_ = v_reuseFailAlloc_2796_;
goto v_reusejp_2794_;
}
v_reusejp_2794_:
{
return v___x_2795_;
}
}
}
v___jp_2638_:
{
size_t v_sz_2651_; lean_object* v___x_2652_; lean_object* v___f_2653_; lean_object* v___x_2654_; 
v_sz_2651_ = lean_array_size(v___y_2644_);
v___x_2652_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__3(v_sz_2651_, v___y_2645_, v___y_2644_);
v___f_2653_ = lean_alloc_closure((void*)(l_Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4___lam__0___boxed), 14, 9);
lean_closure_set(v___f_2653_, 0, v___y_2643_);
lean_closure_set(v___f_2653_, 1, v___x_2637_);
lean_closure_set(v___f_2653_, 2, v___y_2640_);
lean_closure_set(v___f_2653_, 3, v_a_2617_);
lean_closure_set(v___f_2653_, 4, v___x_2652_);
lean_closure_set(v___f_2653_, 5, v_givenNames_2619_);
lean_closure_set(v___f_2653_, 6, v___y_2639_);
lean_closure_set(v___f_2653_, 7, v___y_2642_);
lean_closure_set(v___f_2653_, 8, v___y_2641_);
v___x_2654_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___redArg(v___y_2646_, v___f_2653_, v___y_2647_, v___y_2648_, v___y_2649_, v___y_2650_);
return v___x_2654_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4___boxed(lean_object* v_mvarId_2798_, lean_object* v_val_2799_, lean_object* v_a_2800_, lean_object* v_majorFVarId_2801_, lean_object* v_givenNames_2802_, lean_object* v_recursorName_2803_, lean_object* v_x_2804_, lean_object* v_x_2805_, lean_object* v_x_2806_, lean_object* v___y_2807_, lean_object* v___y_2808_, lean_object* v___y_2809_, lean_object* v___y_2810_, lean_object* v___y_2811_){
_start:
{
lean_object* v_res_2812_; 
v_res_2812_ = l_Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4(v_mvarId_2798_, v_val_2799_, v_a_2800_, v_majorFVarId_2801_, v_givenNames_2802_, v_recursorName_2803_, v_x_2804_, v_x_2805_, v_x_2806_, v___y_2807_, v___y_2808_, v___y_2809_, v___y_2810_);
lean_dec(v___y_2810_);
lean_dec_ref(v___y_2809_);
lean_dec(v___y_2808_);
lean_dec_ref(v___y_2807_);
lean_dec(v_x_2806_);
return v_res_2812_;
}
}
static lean_object* _init_l_Lean_MVarId_induction___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2814_; lean_object* v___x_2815_; 
v___x_2814_ = ((lean_object*)(l_Lean_MVarId_induction___lam__0___closed__0));
v___x_2815_ = l_Lean_stringToMessageData(v___x_2814_);
return v___x_2815_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_induction___lam__0(lean_object* v___x_2816_, lean_object* v_mvarId_2817_, lean_object* v_majorFVarId_2818_, lean_object* v_recursorName_2819_, lean_object* v_givenNames_2820_, lean_object* v_cls_2821_, lean_object* v___y_2822_, lean_object* v___y_2823_, lean_object* v___y_2824_, lean_object* v___y_2825_){
_start:
{
lean_object* v___y_2828_; lean_object* v___y_2829_; lean_object* v___y_2830_; lean_object* v___y_2831_; lean_object* v_toCold_2883_; lean_object* v_options_2884_; uint8_t v_hasTrace_2885_; 
v_toCold_2883_ = lean_ctor_get(v___y_2824_, 0);
v_options_2884_ = lean_ctor_get(v_toCold_2883_, 2);
v_hasTrace_2885_ = lean_ctor_get_uint8(v_options_2884_, sizeof(void*)*1);
if (v_hasTrace_2885_ == 0)
{
lean_dec(v_cls_2821_);
v___y_2828_ = v___y_2822_;
v___y_2829_ = v___y_2823_;
v___y_2830_ = v___y_2824_;
v___y_2831_ = v___y_2825_;
goto v___jp_2827_;
}
else
{
lean_object* v_inheritedTraceOptions_2886_; lean_object* v___x_2887_; lean_object* v___x_2888_; uint8_t v___x_2889_; 
v_inheritedTraceOptions_2886_ = lean_ctor_get(v_toCold_2883_, 11);
v___x_2887_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__4));
lean_inc(v_cls_2821_);
v___x_2888_ = l_Lean_Name_append(v___x_2887_, v_cls_2821_);
v___x_2889_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2886_, v_options_2884_, v___x_2888_);
lean_dec(v___x_2888_);
if (v___x_2889_ == 0)
{
lean_dec(v_cls_2821_);
v___y_2828_ = v___y_2822_;
v___y_2829_ = v___y_2823_;
v___y_2830_ = v___y_2824_;
v___y_2831_ = v___y_2825_;
goto v___jp_2827_;
}
else
{
lean_object* v___x_2890_; lean_object* v___x_2891_; lean_object* v___x_2892_; lean_object* v___x_2893_; 
v___x_2890_ = lean_obj_once(&l_Lean_MVarId_induction___lam__0___closed__1, &l_Lean_MVarId_induction___lam__0___closed__1_once, _init_l_Lean_MVarId_induction___lam__0___closed__1);
lean_inc(v_mvarId_2817_);
v___x_2891_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2891_, 0, v_mvarId_2817_);
v___x_2892_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2892_, 0, v___x_2890_);
lean_ctor_set(v___x_2892_, 1, v___x_2891_);
v___x_2893_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop_spec__1(v_cls_2821_, v___x_2892_, v___y_2822_, v___y_2823_, v___y_2824_, v___y_2825_);
if (lean_obj_tag(v___x_2893_) == 0)
{
lean_dec_ref_known(v___x_2893_, 1);
v___y_2828_ = v___y_2822_;
v___y_2829_ = v___y_2823_;
v___y_2830_ = v___y_2824_;
v___y_2831_ = v___y_2825_;
goto v___jp_2827_;
}
else
{
lean_object* v_a_2894_; lean_object* v___x_2896_; uint8_t v_isShared_2897_; uint8_t v_isSharedCheck_2901_; 
lean_dec_ref(v_givenNames_2820_);
lean_dec(v_recursorName_2819_);
lean_dec(v_majorFVarId_2818_);
lean_dec(v_mvarId_2817_);
lean_dec_ref(v___x_2816_);
v_a_2894_ = lean_ctor_get(v___x_2893_, 0);
v_isSharedCheck_2901_ = !lean_is_exclusive(v___x_2893_);
if (v_isSharedCheck_2901_ == 0)
{
v___x_2896_ = v___x_2893_;
v_isShared_2897_ = v_isSharedCheck_2901_;
goto v_resetjp_2895_;
}
else
{
lean_inc(v_a_2894_);
lean_dec(v___x_2893_);
v___x_2896_ = lean_box(0);
v_isShared_2897_ = v_isSharedCheck_2901_;
goto v_resetjp_2895_;
}
v_resetjp_2895_:
{
lean_object* v___x_2899_; 
if (v_isShared_2897_ == 0)
{
v___x_2899_ = v___x_2896_;
goto v_reusejp_2898_;
}
else
{
lean_object* v_reuseFailAlloc_2900_; 
v_reuseFailAlloc_2900_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2900_, 0, v_a_2894_);
v___x_2899_ = v_reuseFailAlloc_2900_;
goto v_reusejp_2898_;
}
v_reusejp_2898_:
{
return v___x_2899_;
}
}
}
}
}
v___jp_2827_:
{
lean_object* v___x_2832_; lean_object* v___x_2833_; 
v___x_2832_ = l_Lean_Name_mkStr1(v___x_2816_);
lean_inc(v___x_2832_);
lean_inc(v_mvarId_2817_);
v___x_2833_ = l_Lean_MVarId_checkNotAssigned(v_mvarId_2817_, v___x_2832_, v___y_2828_, v___y_2829_, v___y_2830_, v___y_2831_);
if (lean_obj_tag(v___x_2833_) == 0)
{
lean_object* v___x_2834_; 
lean_dec_ref_known(v___x_2833_, 1);
lean_inc(v_majorFVarId_2818_);
v___x_2834_ = l_Lean_FVarId_getDecl___redArg(v_majorFVarId_2818_, v___y_2828_, v___y_2830_, v___y_2831_);
if (lean_obj_tag(v___x_2834_) == 0)
{
lean_object* v_a_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; 
v_a_2835_ = lean_ctor_get(v___x_2834_, 0);
lean_inc(v_a_2835_);
lean_dec_ref_known(v___x_2834_, 1);
v___x_2836_ = lean_box(0);
lean_inc(v_recursorName_2819_);
v___x_2837_ = l_Lean_Meta_mkRecursorInfo(v_recursorName_2819_, v___x_2836_, v___y_2828_, v___y_2829_, v___y_2830_, v___y_2831_);
if (lean_obj_tag(v___x_2837_) == 0)
{
lean_object* v_a_2838_; lean_object* v_typeName_2839_; lean_object* v___x_2840_; lean_object* v___x_2841_; 
v_a_2838_ = lean_ctor_get(v___x_2837_, 0);
lean_inc(v_a_2838_);
lean_dec_ref_known(v___x_2837_, 1);
v_typeName_2839_ = lean_ctor_get(v_a_2838_, 1);
v___x_2840_ = l_Lean_LocalDecl_type(v_a_2835_);
lean_dec(v_a_2835_);
lean_inc_ref(v___x_2840_);
v___x_2841_ = l_Lean_Meta_whnfUntil(v___x_2840_, v_typeName_2839_, v___y_2828_, v___y_2829_, v___y_2830_, v___y_2831_);
if (lean_obj_tag(v___x_2841_) == 0)
{
lean_object* v_a_2842_; 
v_a_2842_ = lean_ctor_get(v___x_2841_, 0);
lean_inc(v_a_2842_);
lean_dec_ref_known(v___x_2841_, 1);
if (lean_obj_tag(v_a_2842_) == 1)
{
lean_object* v_val_2843_; lean_object* v_dummy_2844_; lean_object* v_nargs_2845_; lean_object* v___x_2846_; lean_object* v___x_2847_; lean_object* v___x_2848_; lean_object* v___x_2849_; 
lean_dec_ref(v___x_2840_);
lean_dec(v___x_2832_);
v_val_2843_ = lean_ctor_get(v_a_2842_, 0);
lean_inc_n(v_val_2843_, 2);
lean_dec_ref_known(v_a_2842_, 1);
v_dummy_2844_ = lean_obj_once(&l_Lean_Meta_getMajorTypeIndices___closed__0, &l_Lean_Meta_getMajorTypeIndices___closed__0_once, _init_l_Lean_Meta_getMajorTypeIndices___closed__0);
v_nargs_2845_ = l_Lean_Expr_getAppNumArgs(v_val_2843_);
lean_inc(v_nargs_2845_);
v___x_2846_ = lean_mk_array(v_nargs_2845_, v_dummy_2844_);
v___x_2847_ = lean_unsigned_to_nat(1u);
v___x_2848_ = lean_nat_sub(v_nargs_2845_, v___x_2847_);
lean_dec(v_nargs_2845_);
v___x_2849_ = l_Lean_Expr_withAppAux___at___00Lean_MVarId_induction_spec__4(v_mvarId_2817_, v_val_2843_, v_a_2838_, v_majorFVarId_2818_, v_givenNames_2820_, v_recursorName_2819_, v_val_2843_, v___x_2846_, v___x_2848_, v___y_2828_, v___y_2829_, v___y_2830_, v___y_2831_);
lean_dec(v___x_2848_);
return v___x_2849_;
}
else
{
lean_object* v___x_2850_; 
lean_dec(v_a_2842_);
lean_dec(v_a_2838_);
lean_dec_ref(v_givenNames_2820_);
lean_dec(v_recursorName_2819_);
lean_dec(v_majorFVarId_2818_);
v___x_2850_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_throwUnexpectedMajorType___redArg(v___x_2832_, v_mvarId_2817_, v___x_2840_, v___y_2828_, v___y_2829_, v___y_2830_, v___y_2831_);
return v___x_2850_;
}
}
else
{
lean_object* v_a_2851_; lean_object* v___x_2853_; uint8_t v_isShared_2854_; uint8_t v_isSharedCheck_2858_; 
lean_dec_ref(v___x_2840_);
lean_dec(v_a_2838_);
lean_dec(v___x_2832_);
lean_dec_ref(v_givenNames_2820_);
lean_dec(v_recursorName_2819_);
lean_dec(v_majorFVarId_2818_);
lean_dec(v_mvarId_2817_);
v_a_2851_ = lean_ctor_get(v___x_2841_, 0);
v_isSharedCheck_2858_ = !lean_is_exclusive(v___x_2841_);
if (v_isSharedCheck_2858_ == 0)
{
v___x_2853_ = v___x_2841_;
v_isShared_2854_ = v_isSharedCheck_2858_;
goto v_resetjp_2852_;
}
else
{
lean_inc(v_a_2851_);
lean_dec(v___x_2841_);
v___x_2853_ = lean_box(0);
v_isShared_2854_ = v_isSharedCheck_2858_;
goto v_resetjp_2852_;
}
v_resetjp_2852_:
{
lean_object* v___x_2856_; 
if (v_isShared_2854_ == 0)
{
v___x_2856_ = v___x_2853_;
goto v_reusejp_2855_;
}
else
{
lean_object* v_reuseFailAlloc_2857_; 
v_reuseFailAlloc_2857_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2857_, 0, v_a_2851_);
v___x_2856_ = v_reuseFailAlloc_2857_;
goto v_reusejp_2855_;
}
v_reusejp_2855_:
{
return v___x_2856_;
}
}
}
}
else
{
lean_object* v_a_2859_; lean_object* v___x_2861_; uint8_t v_isShared_2862_; uint8_t v_isSharedCheck_2866_; 
lean_dec(v_a_2835_);
lean_dec(v___x_2832_);
lean_dec_ref(v_givenNames_2820_);
lean_dec(v_recursorName_2819_);
lean_dec(v_majorFVarId_2818_);
lean_dec(v_mvarId_2817_);
v_a_2859_ = lean_ctor_get(v___x_2837_, 0);
v_isSharedCheck_2866_ = !lean_is_exclusive(v___x_2837_);
if (v_isSharedCheck_2866_ == 0)
{
v___x_2861_ = v___x_2837_;
v_isShared_2862_ = v_isSharedCheck_2866_;
goto v_resetjp_2860_;
}
else
{
lean_inc(v_a_2859_);
lean_dec(v___x_2837_);
v___x_2861_ = lean_box(0);
v_isShared_2862_ = v_isSharedCheck_2866_;
goto v_resetjp_2860_;
}
v_resetjp_2860_:
{
lean_object* v___x_2864_; 
if (v_isShared_2862_ == 0)
{
v___x_2864_ = v___x_2861_;
goto v_reusejp_2863_;
}
else
{
lean_object* v_reuseFailAlloc_2865_; 
v_reuseFailAlloc_2865_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2865_, 0, v_a_2859_);
v___x_2864_ = v_reuseFailAlloc_2865_;
goto v_reusejp_2863_;
}
v_reusejp_2863_:
{
return v___x_2864_;
}
}
}
}
else
{
lean_object* v_a_2867_; lean_object* v___x_2869_; uint8_t v_isShared_2870_; uint8_t v_isSharedCheck_2874_; 
lean_dec(v___x_2832_);
lean_dec_ref(v_givenNames_2820_);
lean_dec(v_recursorName_2819_);
lean_dec(v_majorFVarId_2818_);
lean_dec(v_mvarId_2817_);
v_a_2867_ = lean_ctor_get(v___x_2834_, 0);
v_isSharedCheck_2874_ = !lean_is_exclusive(v___x_2834_);
if (v_isSharedCheck_2874_ == 0)
{
v___x_2869_ = v___x_2834_;
v_isShared_2870_ = v_isSharedCheck_2874_;
goto v_resetjp_2868_;
}
else
{
lean_inc(v_a_2867_);
lean_dec(v___x_2834_);
v___x_2869_ = lean_box(0);
v_isShared_2870_ = v_isSharedCheck_2874_;
goto v_resetjp_2868_;
}
v_resetjp_2868_:
{
lean_object* v___x_2872_; 
if (v_isShared_2870_ == 0)
{
v___x_2872_ = v___x_2869_;
goto v_reusejp_2871_;
}
else
{
lean_object* v_reuseFailAlloc_2873_; 
v_reuseFailAlloc_2873_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2873_, 0, v_a_2867_);
v___x_2872_ = v_reuseFailAlloc_2873_;
goto v_reusejp_2871_;
}
v_reusejp_2871_:
{
return v___x_2872_;
}
}
}
}
else
{
lean_object* v_a_2875_; lean_object* v___x_2877_; uint8_t v_isShared_2878_; uint8_t v_isSharedCheck_2882_; 
lean_dec(v___x_2832_);
lean_dec_ref(v_givenNames_2820_);
lean_dec(v_recursorName_2819_);
lean_dec(v_majorFVarId_2818_);
lean_dec(v_mvarId_2817_);
v_a_2875_ = lean_ctor_get(v___x_2833_, 0);
v_isSharedCheck_2882_ = !lean_is_exclusive(v___x_2833_);
if (v_isSharedCheck_2882_ == 0)
{
v___x_2877_ = v___x_2833_;
v_isShared_2878_ = v_isSharedCheck_2882_;
goto v_resetjp_2876_;
}
else
{
lean_inc(v_a_2875_);
lean_dec(v___x_2833_);
v___x_2877_ = lean_box(0);
v_isShared_2878_ = v_isSharedCheck_2882_;
goto v_resetjp_2876_;
}
v_resetjp_2876_:
{
lean_object* v___x_2880_; 
if (v_isShared_2878_ == 0)
{
v___x_2880_ = v___x_2877_;
goto v_reusejp_2879_;
}
else
{
lean_object* v_reuseFailAlloc_2881_; 
v_reuseFailAlloc_2881_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2881_, 0, v_a_2875_);
v___x_2880_ = v_reuseFailAlloc_2881_;
goto v_reusejp_2879_;
}
v_reusejp_2879_:
{
return v___x_2880_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_induction___lam__0___boxed(lean_object* v___x_2902_, lean_object* v_mvarId_2903_, lean_object* v_majorFVarId_2904_, lean_object* v_recursorName_2905_, lean_object* v_givenNames_2906_, lean_object* v_cls_2907_, lean_object* v___y_2908_, lean_object* v___y_2909_, lean_object* v___y_2910_, lean_object* v___y_2911_, lean_object* v___y_2912_){
_start:
{
lean_object* v_res_2913_; 
v_res_2913_ = l_Lean_MVarId_induction___lam__0(v___x_2902_, v_mvarId_2903_, v_majorFVarId_2904_, v_recursorName_2905_, v_givenNames_2906_, v_cls_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
lean_dec(v___y_2911_);
lean_dec_ref(v___y_2910_);
lean_dec(v___y_2909_);
lean_dec_ref(v___y_2908_);
return v_res_2913_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_induction(lean_object* v_mvarId_2914_, lean_object* v_majorFVarId_2915_, lean_object* v_recursorName_2916_, lean_object* v_givenNames_2917_, lean_object* v_a_2918_, lean_object* v_a_2919_, lean_object* v_a_2920_, lean_object* v_a_2921_){
_start:
{
lean_object* v___x_2923_; lean_object* v_cls_2924_; lean_object* v___f_2925_; lean_object* v___x_2926_; 
v___x_2923_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_addRecParams___closed__0));
v_cls_2924_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__2));
lean_inc(v_mvarId_2914_);
v___f_2925_ = lean_alloc_closure((void*)(l_Lean_MVarId_induction___lam__0___boxed), 11, 6);
lean_closure_set(v___f_2925_, 0, v___x_2923_);
lean_closure_set(v___f_2925_, 1, v_mvarId_2914_);
lean_closure_set(v___f_2925_, 2, v_majorFVarId_2915_);
lean_closure_set(v___f_2925_, 3, v_recursorName_2916_);
lean_closure_set(v___f_2925_, 4, v_givenNames_2917_);
lean_closure_set(v___f_2925_, 5, v_cls_2924_);
v___x_2926_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_induction_spec__3___redArg(v_mvarId_2914_, v___f_2925_, v_a_2918_, v_a_2919_, v_a_2920_, v_a_2921_);
return v___x_2926_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_induction___boxed(lean_object* v_mvarId_2927_, lean_object* v_majorFVarId_2928_, lean_object* v_recursorName_2929_, lean_object* v_givenNames_2930_, lean_object* v_a_2931_, lean_object* v_a_2932_, lean_object* v_a_2933_, lean_object* v_a_2934_, lean_object* v_a_2935_){
_start:
{
lean_object* v_res_2936_; 
v_res_2936_ = l_Lean_MVarId_induction(v_mvarId_2927_, v_majorFVarId_2928_, v_recursorName_2929_, v_givenNames_2930_, v_a_2931_, v_a_2932_, v_a_2933_, v_a_2934_);
lean_dec(v_a_2934_);
lean_dec_ref(v_a_2933_);
lean_dec(v_a_2932_);
lean_dec_ref(v_a_2931_);
return v_res_2936_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2984_; lean_object* v___x_2985_; lean_object* v___x_2986_; 
v___x_2984_ = lean_unsigned_to_nat(2221195325u);
v___x_2985_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_));
v___x_2986_ = l_Lean_Name_num___override(v___x_2985_, v___x_2984_);
return v___x_2986_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2988_; lean_object* v___x_2989_; lean_object* v___x_2990_; 
v___x_2988_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_));
v___x_2989_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_);
v___x_2990_ = l_Lean_Name_str___override(v___x_2989_, v___x_2988_);
return v___x_2990_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2992_; lean_object* v___x_2993_; lean_object* v___x_2994_; 
v___x_2992_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_));
v___x_2993_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_);
v___x_2994_ = l_Lean_Name_str___override(v___x_2993_, v___x_2992_);
return v___x_2994_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2995_; lean_object* v___x_2996_; lean_object* v___x_2997_; 
v___x_2995_ = lean_unsigned_to_nat(2u);
v___x_2996_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_);
v___x_2997_ = l_Lean_Name_num___override(v___x_2996_, v___x_2995_);
return v___x_2997_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2999_; uint8_t v___x_3000_; lean_object* v___x_3001_; lean_object* v___x_3002_; 
v___x_2999_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_finalize_loop___closed__2));
v___x_3000_ = 0;
v___x_3001_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_);
v___x_3002_ = l_Lean_registerTraceClass(v___x_2999_, v___x_3000_, v___x_3001_);
return v___x_3002_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2____boxed(lean_object* v_a_3003_){
_start:
{
lean_object* v_res_3004_; 
v_res_3004_ = l___private_Lean_Meta_Tactic_Induction_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Induction_2221195325____hygCtx___hyg_2_();
return v_res_3004_;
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
