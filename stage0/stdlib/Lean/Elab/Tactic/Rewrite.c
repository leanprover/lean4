// Lean compiler output
// Module: Lean.Elab.Tactic.Rewrite
// Imports: public import Lean.Meta.Tactic.Rewrite public import Lean.Meta.Tactic.Replace public import Lean.Elab.Tactic.Location import Lean.Elab.ConfigEval import Lean.Meta.Eqns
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
struct lean_results_1 l_Lean_Elab_Tactic_getMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_getMainTarget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_elabTerm(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_rewrite(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_check(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_MessageData_nil;
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofLazyM(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mapErrorImp___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_MetavarContext_getDecl(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasExprMVar(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_MetavarContext_getExprAssignmentCore_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MetavarContext_getDelayedMVarAssignmentCore_x3f(lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_Expr_mvar___override(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
uint8_t l_Lean_Expr_hasSyntheticSorry(lean_object*);
extern lean_object* l_Lean_Elab_abortTacticExceptionId;
lean_object* l_Lean_Elab_Tactic_withMainContext___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_setKind___redArg(lean_object*, uint8_t, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_replaceTargetEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_replaceMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqMP(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_replace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_withMainContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_mkCIdentFrom(lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Elab_Tactic_saveState___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_withoutRecover___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_SavedState_restore___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_mkInitialTacticInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_isLocalIdent_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_realizeGlobalConstNoOverload(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getEqnsFor_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkConstWithFreshMVarLevels(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_addTermInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_unfoldThmSuffix;
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_MessageData_hint_x27(lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
struct lean_results_1 l_Lean_Elab_ConfigEval_instEvalTermApplyNewGoals_evalTerm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqInternalExceptionId_beq(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Term_elabTermEnsuringType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_instEvalExprApplyNewGoals_evalExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getMVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_logUnassignedUsingErrorInfos(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_abortTermExceptionId;
uint8_t l_Lean_Expr_hasSorry(lean_object*);
struct lean_results_1 l_Lean_Meta_throwTacticEx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(lean_object*);
lean_object* l_Lean_Elab_ConfigEval_ConfigItem_getRootStr(lean_object*);
lean_object* l_Lean_Elab_ConfigEval_ConfigItem_shift(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_instEvalTermTransparencyMode_evalTerm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_instEvalExprTransparencyMode_evalExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_evalBoolItem(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_instEvalTermOccurrences_evalTerm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_instEvalExprOccurrences_evalExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_ConfigEval_unsupportedExprExceptionId;
struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_withSimpleEvalExpr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_expandOptLocation(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_withLocation(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_addBuiltinDeclarationRanges(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Tactic_tacticElabAttribute;
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 311, .m_capacity = 311, .m_length = 310, .m_data = "The target expression is not type-correct under the `implicit` transparency level, which may have triggered the failure. This is usually caused by unfolding of semireducible definitions in prior tactic steps. Use `set_option linter.tacticCheckInstances true` to investigate the source of the issue.\nFull error:"};
static const lean_object* l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg___lam__1___closed__0_value;
static lean_once_cell_t l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg___lam__1___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg___lam__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwAbortTactic___at___00Lean_Elab_Tactic_elabRewrite_spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwAbortTactic___at___00Lean_Elab_Tactic_elabRewrite_spec__4___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortTactic___at___00Lean_Elab_Tactic_elabRewrite_spec__4___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortTactic___at___00Lean_Elab_Tactic_elabRewrite_spec__4___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortTactic___at___00Lean_Elab_Tactic_elabRewrite_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortTactic___at___00Lean_Elab_Tactic_elabRewrite_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabRewrite___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabRewrite___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__4_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6_spec__10___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__5_spec__8_spec__11_spec__15___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__5_spec__8_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__5_spec__8___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__5___redArg(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6___closed__0 = (const lean_object*)&l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6___closed__0_value;
static const lean_ctor_object l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6___closed__1 = (const lean_object*)&l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2___closed__0;
static lean_once_cell_t l_Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_Elab_Tactic_elabRewrite_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_Elab_Tactic_elabRewrite_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3_spec__4_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3_spec__4_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_elabRewrite___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Occurs check failed: Expression"};
static const lean_object* l_Lean_Elab_Tactic_elabRewrite___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_elabRewrite___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_elabRewrite___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_elabRewrite___closed__1;
static const lean_string_object l_Lean_Elab_Tactic_elabRewrite___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "\ncontains the goal "};
static const lean_object* l_Lean_Elab_Tactic_elabRewrite___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_elabRewrite___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Tactic_elabRewrite___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_elabRewrite___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabRewrite(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabRewrite___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__4_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__5_spec__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__5_spec__8_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__5_spec__8_spec__11_spec__15(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_finishElabRewrite_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_finishElabRewrite_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_finishElabRewrite_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_finishElabRewrite_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_Elab_Tactic_finishElabRewrite_spec__3___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Elab_Tactic_finishElabRewrite_spec__3___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_Elab_Tactic_finishElabRewrite_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Elab_Tactic_finishElabRewrite_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0_spec__2_spec__5___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0_spec__2___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_filterAuxM___at___00Lean_Elab_Tactic_finishElabRewrite_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Lean_Elab_Tactic_finishElabRewrite_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_finishElabRewrite(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_finishElabRewrite___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0_spec__2(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_rewriteTarget___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_rewriteTarget___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_rewriteTarget(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_rewriteTarget___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_rewriteLocalDeclCore___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_rewriteLocalDeclCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_rewriteLocalDeclCore___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_rewriteLocalDeclCore___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_rewriteLocalDeclCore___lam__2(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_rewriteLocalDeclCore___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_rewriteLocalDeclCore(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_rewriteLocalDeclCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_rewriteLocalDecl(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_rewriteLocalDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "Failed to rewrite using equation theorems for `"};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__1;
static const lean_string_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_foldRWRulesSeq___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_foldRWRulesSeq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_foldRWRulesSeq___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_foldRWRulesSeq___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0_spec__0___redArg___closed__0;
static lean_once_cell_t l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0_spec__0___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Try rewriting with `"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__1___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__1___closed__0_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__1___closed__1;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__1___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__1___closed__2_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__1___closed__3;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__0_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__1_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__2_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "explicit"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__3 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__3_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__4_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__4_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__4_value_aux_2),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__3_value),LEAN_SCALAR_PTR_LITERAL(141, 201, 75, 195, 250, 223, 114, 184)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__4 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___boxed(lean_object**);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___closed__0_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___closed__1_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___closed__2_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___closed__3 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_foldRWRulesSeq___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_foldRWRulesSeq___redArg___lam__0___boxed, .m_arity = 10, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Elab_Tactic_foldRWRulesSeq___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_foldRWRulesSeq___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_foldRWRulesSeq___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_foldRWRulesSeq___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_foldRWRulesSeq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_foldRWRulesSeq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_withRWRulesSeq___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_withRWRulesSeq___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_withRWRulesSeq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_withRWRulesSeq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mk"};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "failed"};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___lam__0___closed__1_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___lam__0___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__0;
static const lean_string_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Rewrite"};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Config"};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(172, 52, 185, 71, 227, 101, 217, 44)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__4_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__3_value),LEAN_SCALAR_PTR_LITERAL(11, 82, 208, 43, 125, 37, 174, 61)}};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig___closed__1;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig___closed__2;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__10___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__8___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__8___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__8___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__8___redArg___boxed(lean_object*);
static const lean_string_object l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "ApplyNewGoals"};
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__0_value),LEAN_SCALAR_PTR_LITERAL(136, 184, 156, 67, 64, 216, 140, 26)}};
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__1 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__1_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__2;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__3;
static const lean_string_object l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "\nof type `"};
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__4 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__4_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__5;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__6;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__7;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__8;
static const lean_string_object l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Could not evaluate the expression"};
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__9 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__9_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__10;
static const lean_string_object l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Expression contains `sorry`:"};
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__11 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__11_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__12;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Occurrences"};
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(244, 174, 204, 146, 85, 200, 104, 141)}};
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__1 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__1_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__2;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__3;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__4;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__5;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3___closed__0;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3___closed__1;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "TransparencyMode"};
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 50, 227, 172, 92, 117, 235, 109)}};
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__1 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__1_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__2;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__3;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__4;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__5;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__4_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "config"};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "newGoals"};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "occs"};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__3_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "offsetCnstrs"};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__4_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "transparency"};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__6_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(172, 52, 185, 71, 227, 101, 217, 44)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__6_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__6_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__3_value),LEAN_SCALAR_PTR_LITERAL(11, 82, 208, 43, 125, 37, 174, 61)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__6_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__5_value),LEAN_SCALAR_PTR_LITERAL(137, 107, 61, 219, 24, 145, 46, 188)}};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__6_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__7_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(172, 52, 185, 71, 227, 101, 217, 44)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__7_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__7_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__3_value),LEAN_SCALAR_PTR_LITERAL(11, 82, 208, 43, 125, 37, 174, 61)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__7_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(240, 84, 11, 37, 124, 73, 156, 182)}};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__7 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__7_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__8_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(172, 52, 185, 71, 227, 101, 217, 44)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__8_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__8_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__3_value),LEAN_SCALAR_PTR_LITERAL(11, 82, 208, 43, 125, 37, 174, 61)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__8_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(196, 125, 72, 83, 103, 118, 157, 9)}};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__8 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__8_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__9_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__9_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__9_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(172, 52, 185, 71, 227, 101, 217, 44)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__9_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__9_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__3_value),LEAN_SCALAR_PTR_LITERAL(11, 82, 208, 43, 125, 37, 174, 61)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__9_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(79, 238, 52, 164, 167, 101, 229, 245)}};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__9 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__9_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_Tactic_elabRewriteConfig___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_elabRewriteConfig___redArg___lam__0___closed__0;
static lean_once_cell_t l_Lean_Elab_Tactic_elabRewriteConfig___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_elabRewriteConfig___redArg___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabRewriteConfig___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabRewriteConfig___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_elabRewriteConfig___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_elabRewriteConfig___redArg___lam__0___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_elabRewriteConfig___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_elabRewriteConfig___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabRewriteConfig___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabRewriteConfig___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabRewriteConfig(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabRewriteConfig___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_evalRewriteSeq___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "rewrite"};
static const lean_object* l_Lean_Elab_Tactic_evalRewriteSeq___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_evalRewriteSeq___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_evalRewriteSeq___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_evalRewriteSeq___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(109, 67, 55, 19, 78, 216, 184, 166)}};
static const lean_object* l_Lean_Elab_Tactic_evalRewriteSeq___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_evalRewriteSeq___lam__0___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_evalRewriteSeq___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 62, .m_capacity = 62, .m_length = 61, .m_data = "Did not find an occurrence of the pattern in the current goal"};
static const lean_object* l_Lean_Elab_Tactic_evalRewriteSeq___lam__0___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_evalRewriteSeq___lam__0___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Tactic_evalRewriteSeq___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalRewriteSeq___lam__0___closed__2_value)}};
static const lean_object* l_Lean_Elab_Tactic_evalRewriteSeq___lam__0___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_evalRewriteSeq___lam__0___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Tactic_evalRewriteSeq___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalRewriteSeq___lam__0___closed__3_value)}};
static const lean_object* l_Lean_Elab_Tactic_evalRewriteSeq___lam__0___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_evalRewriteSeq___lam__0___closed__4_value;
static const lean_ctor_object l_Lean_Elab_Tactic_evalRewriteSeq___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalRewriteSeq___lam__0___closed__4_value)}};
static const lean_object* l_Lean_Elab_Tactic_evalRewriteSeq___lam__0___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_evalRewriteSeq___lam__0___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalRewriteSeq___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalRewriteSeq___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalRewriteSeq___lam__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalRewriteSeq___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalRewriteSeq___lam__2(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalRewriteSeq___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_evalRewriteSeq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_evalRewriteSeq___lam__0___boxed, .m_arity = 10, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_evalRewriteSeq___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_evalRewriteSeq___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_evalRewriteSeq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(2, 1, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Elab_Tactic_evalRewriteSeq___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_evalRewriteSeq___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalRewriteSeq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalRewriteSeq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "rewriteSeq"};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__2_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(197, 231, 198, 107, 115, 169, 96, 174)}};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__3_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "evalRewriteSeq"};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__5_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(131, 252, 0, 80, 225, 242, 251, 126)}};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(71) << 1) | 1)),((lean_object*)(((size_t)(48) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(78) << 1) | 1)),((lean_object*)(((size_t)(91) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___closed__0_value),((lean_object*)(((size_t)(48) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___closed__1_value),((lean_object*)(((size_t)(91) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(71) << 1) | 1)),((lean_object*)(((size_t)(52) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(71) << 1) | 1)),((lean_object*)(((size_t)(66) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___closed__3_value),((lean_object*)(((size_t)(52) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___closed__4_value),((lean_object*)(((size_t)(66) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg___lam__0(lean_object* v_x_1_, lean_object* v___y_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_, lean_object* v___y_9_){
_start:
{
lean_object* v___x_11_; 
lean_inc(v___y_5_);
lean_inc_ref(v___y_4_);
lean_inc(v___y_3_);
lean_inc_ref(v___y_2_);
v___x_11_ = lean_apply_9(v_x_1_, v___y_2_, v___y_3_, v___y_4_, v___y_5_, v___y_6_, v___y_7_, v___y_8_, v___y_9_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_11_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_11_);
lean_dec_ref(v___x_11_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg___lam__0___boxed(lean_object* v_x_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_, lean_object* v___y_19_, lean_object* v___y_20_, lean_object* v___y_21_){
_start:
{
lean_object* v_res_22_; 
{
struct lean_results_1 _res = l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg___lam__0(v_x_12_, v___y_13_, v___y_14_, v___y_15_, v___y_16_, v___y_17_, v___y_18_, v___y_19_, v___y_20_);
v_res_22_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_22_, 0, _res.v0);
}
lean_dec(v___y_16_);
lean_dec_ref(v___y_15_);
lean_dec(v___y_14_);
lean_dec_ref(v___y_13_);
return v_res_22_;
}
}
static lean_object* _init_l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg___lam__1___closed__1(void){
_start:
{
lean_object* v___x_24_; lean_object* v___x_25_; 
v___x_24_ = ((lean_object*)(l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg___lam__1___closed__0));
v___x_25_ = l_Lean_stringToMessageData(v___x_24_);
return v___x_25_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg___lam__1(lean_object* v_e_26_, uint8_t v___x_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_, lean_object* v___y_31_){
_start:
{
lean_object* v___y_33_; uint8_t v___y_34_; 
{
struct lean_results_1 _res = l_Lean_Meta_check(v_e_26_, v___x_27_, v___y_28_, v___y_29_, v___y_30_, v___y_31_);
v___y_33_ = _res.v0;
v___y_34_ = _res.v1;
}
if (v___y_34_ == 0)
{
lean_object* v___x_35_; uint8_t v_tag_36_; 
lean_dec(v___y_33_);
v___x_35_ = l_Lean_MessageData_nil;
v_tag_36_ = 0;
struct lean_results_1 _res = {v___x_35_, v_tag_36_};
return _res;
}
else
{
uint8_t v___x_37_; 
v___x_37_ = l_Lean_Exception_isInterrupt(v___y_33_);
if (v___x_37_ == 0)
{
uint8_t v___x_38_; 
lean_inc(v___y_33_);
v___x_38_ = l_Lean_Exception_isRuntime(v___y_33_);
if (v___x_38_ == 0)
{
lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; uint8_t v_tag_44_; 
v___x_39_ = lean_obj_once(&l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg___lam__1___closed__1, &l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg___lam__1___closed__1_once, _init_l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg___lam__1___closed__1);
v___x_40_ = l_Lean_Exception_toMessageData(v___y_33_);
lean_dec(v___y_33_);
v___x_41_ = l_Lean_indentD(v___x_40_);
v___x_42_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_42_, 0, v___x_39_);
lean_ctor_set(v___x_42_, 1, v___x_41_);
v___x_43_ = l_Lean_MessageData_note(v___x_42_);
v_tag_44_ = 0;
struct lean_results_1 _res = {v___x_43_, v_tag_44_};
return _res;
}
else
{
uint8_t v_tag_45_; 
v_tag_45_ = 1;
struct lean_results_1 _res = {v___y_33_, v_tag_45_};
return _res;
}
}
else
{
uint8_t v_tag_46_; 
v_tag_46_ = 1;
struct lean_results_1 _res = {v___y_33_, v_tag_46_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg___lam__1___boxed(lean_object* v_e_47_, lean_object* v___x_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_){
_start:
{
uint8_t v___x_8702__boxed_54_; lean_object* v_res_55_; 
v___x_8702__boxed_54_ = lean_unbox(v___x_48_);
{
struct lean_results_1 _res = l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg___lam__1(v_e_47_, v___x_8702__boxed_54_, v___y_49_, v___y_50_, v___y_51_, v___y_52_);
v_res_55_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_55_, 0, _res.v0);
}
lean_dec(v___y_52_);
lean_dec_ref(v___y_51_);
lean_dec(v___y_50_);
lean_dec_ref(v___y_49_);
return v_res_55_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg___lam__2(lean_object* v_typeCheckNote_56_, lean_object* v_x_57_){
_start:
{
lean_object* v___x_58_; 
v___x_58_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_58_, 0, v_x_57_);
lean_ctor_set(v___x_58_, 1, v_typeCheckNote_56_);
return v___x_58_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg(lean_object* v_e_59_, lean_object* v_x_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_){
_start:
{
lean_object* v___f_70_; uint8_t v___x_71_; lean_object* v___x_72_; lean_object* v___f_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v_typeCheckNote_77_; lean_object* v___f_78_; lean_object* v___y_79_; uint8_t v___y_80_; 
lean_inc(v___y_64_);
lean_inc_ref(v___y_63_);
lean_inc(v___y_62_);
lean_inc_ref(v___y_61_);
v___f_70_ = lean_alloc_closure((void*)(l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg___lam__0___boxed), 10, 5);
lean_closure_set(v___f_70_, 0, v_x_60_);
lean_closure_set(v___f_70_, 1, v___y_61_);
lean_closure_set(v___f_70_, 2, v___y_62_);
lean_closure_set(v___f_70_, 3, v___y_63_);
lean_closure_set(v___f_70_, 4, v___y_64_);
v___x_71_ = 5;
v___x_72_ = lean_box(v___x_71_);
lean_inc_ref(v_e_59_);
v___f_73_ = lean_alloc_closure((void*)(l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg___lam__1___boxed), 7, 2);
lean_closure_set(v___f_73_, 0, v_e_59_);
lean_closure_set(v___f_73_, 1, v___x_72_);
v___x_74_ = lean_unsigned_to_nat(1u);
v___x_75_ = lean_mk_empty_array_with_capacity(v___x_74_);
v___x_76_ = lean_array_push(v___x_75_, v_e_59_);
v_typeCheckNote_77_ = l_Lean_MessageData_ofLazyM(v___f_73_, v___x_76_);
v___f_78_ = lean_alloc_closure((void*)(l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg___lam__2), 2, 1);
lean_closure_set(v___f_78_, 0, v_typeCheckNote_77_);
{
struct lean_results_1 _res = l_Lean_Meta_mapErrorImp___redArg(v___f_70_, v___f_78_, v___y_65_, v___y_66_, v___y_67_, v___y_68_);
v___y_79_ = _res.v0;
v___y_80_ = _res.v1;
}
if (v___y_80_ == 0)
{
struct lean_results_1 _res = {v___y_79_, v___y_80_};
return _res;
}
else
{
uint8_t v_tag_81_; 
v_tag_81_ = 1;
struct lean_results_1 _res = {v___y_79_, v_tag_81_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg___boxed(lean_object* v_e_82_, lean_object* v_x_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_){
_start:
{
lean_object* v_res_93_; 
{
struct lean_results_1 _res = l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg(v_e_82_, v_x_83_, v___y_84_, v___y_85_, v___y_86_, v___y_87_, v___y_88_, v___y_89_, v___y_90_, v___y_91_);
v_res_93_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_93_, 0, _res.v0);
}
lean_dec(v___y_91_);
lean_dec_ref(v___y_90_);
lean_dec(v___y_89_);
lean_dec_ref(v___y_88_);
lean_dec(v___y_87_);
lean_dec_ref(v___y_86_);
lean_dec(v___y_85_);
lean_dec_ref(v___y_84_);
return v_res_93_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0(lean_object* v_00_u03b1_94_, lean_object* v_e_95_, lean_object* v_x_96_, lean_object* v___y_97_, lean_object* v___y_98_, lean_object* v___y_99_, lean_object* v___y_100_, lean_object* v___y_101_, lean_object* v___y_102_, lean_object* v___y_103_, lean_object* v___y_104_){
_start:
{
return l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg(v_e_95_, v_x_96_, v___y_97_, v___y_98_, v___y_99_, v___y_100_, v___y_101_, v___y_102_, v___y_103_, v___y_104_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___boxed(lean_object* v_00_u03b1_108_, lean_object* v_e_109_, lean_object* v_x_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_){
_start:
{
lean_object* v_res_120_; 
{
struct lean_results_1 _res = l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0(v_00_u03b1_108_, v_e_109_, v_x_110_, v___y_111_, v___y_112_, v___y_113_, v___y_114_, v___y_115_, v___y_116_, v___y_117_, v___y_118_);
v_res_120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_120_, 0, _res.v0);
}
lean_dec(v___y_118_);
lean_dec_ref(v___y_117_);
lean_dec(v___y_116_);
lean_dec_ref(v___y_115_);
lean_dec(v___y_114_);
lean_dec_ref(v___y_113_);
lean_dec(v___y_112_);
lean_dec_ref(v___y_111_);
return v_res_120_;
}
}
static lean_object* _init_l_Lean_Elab_throwAbortTactic___at___00Lean_Elab_Tactic_elabRewrite_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; 
v___x_121_ = lean_box(0);
v___x_122_ = l_Lean_Elab_abortTacticExceptionId;
v___x_123_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_123_, 0, v___x_122_);
lean_ctor_set(v___x_123_, 1, v___x_121_);
return v___x_123_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortTactic___at___00Lean_Elab_Tactic_elabRewrite_spec__4___redArg(){
_start:
{
lean_object* v___x_125_; uint8_t v_tag_126_; 
v___x_125_ = lean_obj_once(&l_Lean_Elab_throwAbortTactic___at___00Lean_Elab_Tactic_elabRewrite_spec__4___redArg___closed__0, &l_Lean_Elab_throwAbortTactic___at___00Lean_Elab_Tactic_elabRewrite_spec__4___redArg___closed__0_once, _init_l_Lean_Elab_throwAbortTactic___at___00Lean_Elab_Tactic_elabRewrite_spec__4___redArg___closed__0);
v_tag_126_ = 1;
struct lean_results_1 _res = {v___x_125_, v_tag_126_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortTactic___at___00Lean_Elab_Tactic_elabRewrite_spec__4___redArg___boxed(lean_object* v___y_127_){
_start:
{
lean_object* v_res_128_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTactic___at___00Lean_Elab_Tactic_elabRewrite_spec__4___redArg();
v_res_128_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_128_, 0, _res.v0);
}
return v_res_128_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortTactic___at___00Lean_Elab_Tactic_elabRewrite_spec__4(lean_object* v_00_u03b1_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_){
_start:
{
return l_Lean_Elab_throwAbortTactic___at___00Lean_Elab_Tactic_elabRewrite_spec__4___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortTactic___at___00Lean_Elab_Tactic_elabRewrite_spec__4___boxed(lean_object* v_00_u03b1_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_, lean_object* v___y_149_, lean_object* v___y_150_){
_start:
{
lean_object* v_res_151_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTactic___at___00Lean_Elab_Tactic_elabRewrite_spec__4(v_00_u03b1_141_, v___y_142_, v___y_143_, v___y_144_, v___y_145_, v___y_146_, v___y_147_, v___y_148_, v___y_149_);
v_res_151_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_151_, 0, _res.v0);
}
lean_dec(v___y_149_);
lean_dec_ref(v___y_148_);
lean_dec(v___y_147_);
lean_dec_ref(v___y_146_);
lean_dec(v___y_145_);
lean_dec_ref(v___y_144_);
lean_dec(v___y_143_);
lean_dec_ref(v___y_142_);
return v_res_151_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabRewrite___lam__0(lean_object* v_mvarId_152_, lean_object* v_e_153_, lean_object* v_a_154_, uint8_t v_symm_155_, lean_object* v_config_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_, lean_object* v___y_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_){
_start:
{
return l_Lean_MVarId_rewrite(v_mvarId_152_, v_e_153_, v_a_154_, v_symm_155_, v_config_156_, v___y_161_, v___y_162_, v___y_163_, v___y_164_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabRewrite___lam__0___boxed(lean_object* v_mvarId_168_, lean_object* v_e_169_, lean_object* v_a_170_, lean_object* v_symm_171_, lean_object* v_config_172_, lean_object* v___y_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_){
_start:
{
uint8_t v_symm_boxed_182_; lean_object* v_res_183_; 
v_symm_boxed_182_ = lean_unbox(v_symm_171_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabRewrite___lam__0(v_mvarId_168_, v_e_169_, v_a_170_, v_symm_boxed_182_, v_config_172_, v___y_173_, v___y_174_, v___y_175_, v___y_176_, v___y_177_, v___y_178_, v___y_179_, v___y_180_);
v_res_183_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_183_, 0, _res.v0);
}
lean_dec(v___y_180_);
lean_dec_ref(v___y_179_);
lean_dec(v___y_178_);
lean_dec_ref(v___y_177_);
lean_dec(v___y_176_);
lean_dec_ref(v___y_175_);
lean_dec(v___y_174_);
lean_dec_ref(v___y_173_);
return v_res_183_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__4_spec__6___redArg(lean_object* v_a_184_, lean_object* v_x_185_){
_start:
{
if (!lean_is_scalar(v_x_185_))
{
lean_object* v_key_187_; lean_object* v_tail_188_; uint8_t v___x_189_; 
v_key_187_ = lean_ctor_get(v_x_185_, 0);
v_tail_188_ = lean_ctor_get(v_x_185_, 2);
v___x_189_ = lean_expr_eqv(v_key_187_, v_a_184_);
if (v___x_189_ == 0)
{
v_x_185_ = v_tail_188_;
goto _start;
}
else
{
return v___x_189_;
}
}
else
{
uint8_t v___x_186_; 
v___x_186_ = 0;
return v___x_186_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__4_spec__6___redArg___boxed(lean_object* v_a_191_, lean_object* v_x_192_){
_start:
{
uint8_t v_res_193_; lean_object* v_r_194_; 
v_res_193_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__4_spec__6___redArg(v_a_191_, v_x_192_);
lean_dec(v_x_192_);
lean_dec_ref(v_a_191_);
v_r_194_ = lean_box(v_res_193_);
return v_r_194_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__4___redArg(lean_object* v_m_195_, lean_object* v_a_196_){
_start:
{
lean_object* v_buckets_197_; lean_object* v___x_198_; uint64_t v___x_199_; uint64_t v___x_200_; uint64_t v___x_201_; uint64_t v_fold_202_; uint64_t v___x_203_; uint64_t v___x_204_; uint64_t v___x_205_; size_t v___x_206_; size_t v___x_207_; size_t v___x_208_; size_t v___x_209_; size_t v___x_210_; lean_object* v___x_211_; uint8_t v___x_212_; 
v_buckets_197_ = lean_ctor_get(v_m_195_, 1);
v___x_198_ = lean_array_get_size(v_buckets_197_);
v___x_199_ = l_Lean_Expr_hash(v_a_196_);
v___x_200_ = 32ULL;
v___x_201_ = lean_uint64_shift_right(v___x_199_, v___x_200_);
v_fold_202_ = lean_uint64_xor(v___x_199_, v___x_201_);
v___x_203_ = 16ULL;
v___x_204_ = lean_uint64_shift_right(v_fold_202_, v___x_203_);
v___x_205_ = lean_uint64_xor(v_fold_202_, v___x_204_);
v___x_206_ = lean_uint64_to_usize(v___x_205_);
v___x_207_ = lean_usize_of_nat(v___x_198_);
v___x_208_ = ((size_t)1ULL);
v___x_209_ = lean_usize_sub(v___x_207_, v___x_208_);
v___x_210_ = lean_usize_land(v___x_206_, v___x_209_);
v___x_211_ = lean_array_uget_borrowed(v_buckets_197_, v___x_210_);
v___x_212_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__4_spec__6___redArg(v_a_196_, v___x_211_);
return v___x_212_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__4___redArg___boxed(lean_object* v_m_213_, lean_object* v_a_214_){
_start:
{
uint8_t v_res_215_; lean_object* v_r_216_; 
v_res_215_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__4___redArg(v_m_213_, v_a_214_);
lean_dec_ref(v_a_214_);
lean_dec_ref(v_m_213_);
v_r_216_ = lean_box(v_res_215_);
return v_r_216_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6_spec__11___redArg(lean_object* v_mvarId_217_, lean_object* v___y_218_, lean_object* v___y_219_){
_start:
{
lean_object* v___x_221_; lean_object* v_mctx_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; uint8_t v_tag_226_; 
v___x_221_ = lean_st_ref_get(v___y_219_);
v_mctx_222_ = lean_ctor_get(v___x_221_, 0);
lean_inc_ref(v_mctx_222_);
lean_dec(v___x_221_);
v___x_223_ = l_Lean_MetavarContext_getDelayedMVarAssignmentCore_x3f(v_mctx_222_, v_mvarId_217_);
lean_dec_ref(v_mctx_222_);
v___x_224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_224_, 0, v___x_223_);
v___x_225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_225_, 0, v___x_224_);
lean_ctor_set(v___x_225_, 1, v___y_218_);
v_tag_226_ = 0;
struct lean_results_1 _res = {v___x_225_, v_tag_226_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6_spec__11___redArg___boxed(lean_object* v_mvarId_227_, lean_object* v___y_228_, lean_object* v___y_229_, lean_object* v___y_230_){
_start:
{
lean_object* v_res_231_; 
{
struct lean_results_1 _res = l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6_spec__11___redArg(v_mvarId_227_, v___y_228_, v___y_229_);
v_res_231_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_231_, 0, _res.v0);
}
lean_dec(v___y_229_);
lean_dec(v_mvarId_227_);
return v_res_231_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6_spec__10___redArg(lean_object* v_mvarId_232_, lean_object* v___y_233_, lean_object* v___y_234_){
_start:
{
lean_object* v___x_236_; lean_object* v_mctx_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; uint8_t v_tag_241_; 
v___x_236_ = lean_st_ref_get(v___y_234_);
v_mctx_237_ = lean_ctor_get(v___x_236_, 0);
lean_inc_ref(v_mctx_237_);
lean_dec(v___x_236_);
v___x_238_ = l_Lean_MetavarContext_getExprAssignmentCore_x3f(v_mctx_237_, v_mvarId_232_);
lean_dec_ref(v_mctx_237_);
v___x_239_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_239_, 0, v___x_238_);
v___x_240_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_240_, 0, v___x_239_);
lean_ctor_set(v___x_240_, 1, v___y_233_);
v_tag_241_ = 0;
struct lean_results_1 _res = {v___x_240_, v_tag_241_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6_spec__10___redArg___boxed(lean_object* v_mvarId_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_){
_start:
{
lean_object* v_res_246_; 
{
struct lean_results_1 _res = l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6_spec__10___redArg(v_mvarId_242_, v___y_243_, v___y_244_);
v_res_246_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_246_, 0, _res.v0);
}
lean_dec(v___y_244_);
lean_dec(v_mvarId_242_);
return v_res_246_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__5_spec__8_spec__11_spec__15___redArg(lean_object* v_x_247_, lean_object* v_x_248_){
_start:
{
if (!lean_is_scalar(v_x_248_))
{
lean_object* v_key_249_; lean_object* v_value_250_; lean_object* v_tail_251_; lean_object* v___x_253_; uint8_t v_isShared_254_; uint8_t v_isSharedCheck_274_; 
v_key_249_ = lean_ctor_get(v_x_248_, 0);
v_value_250_ = lean_ctor_get(v_x_248_, 1);
v_tail_251_ = lean_ctor_get(v_x_248_, 2);
v_isSharedCheck_274_ = !lean_is_exclusive(v_x_248_);
if (v_isSharedCheck_274_ == 0)
{
v___x_253_ = v_x_248_;
v_isShared_254_ = v_isSharedCheck_274_;
goto v_resetjp_252_;
}
else
{
lean_inc(v_tail_251_);
lean_inc(v_value_250_);
lean_inc(v_key_249_);
lean_dec(v_x_248_);
v___x_253_ = lean_box(0);
v_isShared_254_ = v_isSharedCheck_274_;
goto v_resetjp_252_;
}
v_resetjp_252_:
{
lean_object* v___x_255_; uint64_t v___x_256_; uint64_t v___x_257_; uint64_t v___x_258_; uint64_t v_fold_259_; uint64_t v___x_260_; uint64_t v___x_261_; uint64_t v___x_262_; size_t v___x_263_; size_t v___x_264_; size_t v___x_265_; size_t v___x_266_; size_t v___x_267_; lean_object* v___x_268_; lean_object* v___x_270_; 
v___x_255_ = lean_array_get_size(v_x_247_);
v___x_256_ = l_Lean_Expr_hash(v_key_249_);
v___x_257_ = 32ULL;
v___x_258_ = lean_uint64_shift_right(v___x_256_, v___x_257_);
v_fold_259_ = lean_uint64_xor(v___x_256_, v___x_258_);
v___x_260_ = 16ULL;
v___x_261_ = lean_uint64_shift_right(v_fold_259_, v___x_260_);
v___x_262_ = lean_uint64_xor(v_fold_259_, v___x_261_);
v___x_263_ = lean_uint64_to_usize(v___x_262_);
v___x_264_ = lean_usize_of_nat(v___x_255_);
v___x_265_ = ((size_t)1ULL);
v___x_266_ = lean_usize_sub(v___x_264_, v___x_265_);
v___x_267_ = lean_usize_land(v___x_263_, v___x_266_);
v___x_268_ = lean_array_uget_borrowed(v_x_247_, v___x_267_);
lean_inc(v___x_268_);
if (v_isShared_254_ == 0)
{
lean_ctor_set(v___x_253_, 2, v___x_268_);
v___x_270_ = v___x_253_;
goto v_reusejp_269_;
}
else
{
lean_object* v_reuseFailAlloc_273_; 
v_reuseFailAlloc_273_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_273_, 0, v_key_249_);
lean_ctor_set(v_reuseFailAlloc_273_, 1, v_value_250_);
lean_ctor_set(v_reuseFailAlloc_273_, 2, v___x_268_);
v___x_270_ = v_reuseFailAlloc_273_;
goto v_reusejp_269_;
}
v_reusejp_269_:
{
lean_object* v___x_271_; 
v___x_271_ = lean_array_uset(v_x_247_, v___x_267_, v___x_270_);
v_x_247_ = v___x_271_;
v_x_248_ = v_tail_251_;
goto _start;
}
}
}
else
{
return v_x_247_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__5_spec__8_spec__11___redArg(lean_object* v_i_275_, lean_object* v_source_276_, lean_object* v_target_277_){
_start:
{
lean_object* v___x_278_; uint8_t v___x_279_; 
v___x_278_ = lean_array_get_size(v_source_276_);
v___x_279_ = lean_nat_dec_lt(v_i_275_, v___x_278_);
if (v___x_279_ == 0)
{
lean_dec_ref(v_source_276_);
lean_dec(v_i_275_);
return v_target_277_;
}
else
{
lean_object* v_xs_280_; lean_object* v_es_281_; lean_object* v___x_282_; lean_object* v_source_283_; lean_object* v_target_284_; lean_object* v___x_285_; lean_object* v___x_286_; 
v_xs_280_ = lean_ensure_exclusive_array(v_source_276_);
v_es_281_ = lean_array_fget_borrowed(v_xs_280_, v_i_275_);
v___x_282_ = lean_box(0);
v_source_283_ = lean_array_fset_exclusive_no_dec(v_xs_280_, v_i_275_, v___x_282_);
v_target_284_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__5_spec__8_spec__11_spec__15___redArg(v_target_277_, v_es_281_);
v___x_285_ = lean_unsigned_to_nat(1u);
v___x_286_ = lean_nat_add(v_i_275_, v___x_285_);
lean_dec(v_i_275_);
v_i_275_ = v___x_286_;
v_source_276_ = v_source_283_;
v_target_277_ = v_target_284_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__5_spec__8___redArg(lean_object* v_data_288_){
_start:
{
lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v_nbuckets_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; 
v___x_289_ = lean_array_get_size(v_data_288_);
v___x_290_ = lean_unsigned_to_nat(2u);
v_nbuckets_291_ = lean_nat_mul(v___x_289_, v___x_290_);
v___x_292_ = lean_unsigned_to_nat(0u);
v___x_293_ = lean_box(0);
v___x_294_ = lean_mk_array(v_nbuckets_291_, v___x_293_);
v___x_295_ = lean_array_propagate_mark(v_data_288_, v___x_294_);
v___x_296_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__5_spec__8_spec__11___redArg(v___x_292_, v_data_288_, v___x_295_);
return v___x_296_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__5___redArg(lean_object* v_m_297_, lean_object* v_a_298_, lean_object* v_b_299_){
_start:
{
lean_object* v_size_300_; lean_object* v_buckets_301_; lean_object* v___x_302_; uint64_t v___x_303_; uint64_t v___x_304_; uint64_t v___x_305_; uint64_t v_fold_306_; uint64_t v___x_307_; uint64_t v___x_308_; uint64_t v___x_309_; size_t v___x_310_; size_t v___x_311_; size_t v___x_312_; size_t v___x_313_; size_t v___x_314_; lean_object* v_bkt_315_; uint8_t v___x_316_; 
v_size_300_ = lean_ctor_get(v_m_297_, 0);
v_buckets_301_ = lean_ctor_get(v_m_297_, 1);
v___x_302_ = lean_array_get_size(v_buckets_301_);
v___x_303_ = l_Lean_Expr_hash(v_a_298_);
v___x_304_ = 32ULL;
v___x_305_ = lean_uint64_shift_right(v___x_303_, v___x_304_);
v_fold_306_ = lean_uint64_xor(v___x_303_, v___x_305_);
v___x_307_ = 16ULL;
v___x_308_ = lean_uint64_shift_right(v_fold_306_, v___x_307_);
v___x_309_ = lean_uint64_xor(v_fold_306_, v___x_308_);
v___x_310_ = lean_uint64_to_usize(v___x_309_);
v___x_311_ = lean_usize_of_nat(v___x_302_);
v___x_312_ = ((size_t)1ULL);
v___x_313_ = lean_usize_sub(v___x_311_, v___x_312_);
v___x_314_ = lean_usize_land(v___x_310_, v___x_313_);
v_bkt_315_ = lean_array_uget_borrowed(v_buckets_301_, v___x_314_);
v___x_316_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__4_spec__6___redArg(v_a_298_, v_bkt_315_);
if (v___x_316_ == 0)
{
lean_object* v___x_318_; uint8_t v_isShared_319_; uint8_t v_isSharedCheck_337_; 
lean_inc_ref(v_buckets_301_);
lean_inc(v_size_300_);
v_isSharedCheck_337_ = !lean_is_exclusive(v_m_297_);
if (v_isSharedCheck_337_ == 0)
{
lean_object* v_unused_338_; lean_object* v_unused_339_; 
v_unused_338_ = lean_ctor_get(v_m_297_, 1);
lean_dec(v_unused_338_);
v_unused_339_ = lean_ctor_get(v_m_297_, 0);
lean_dec(v_unused_339_);
v___x_318_ = v_m_297_;
v_isShared_319_ = v_isSharedCheck_337_;
goto v_resetjp_317_;
}
else
{
lean_dec(v_m_297_);
v___x_318_ = lean_box(0);
v_isShared_319_ = v_isSharedCheck_337_;
goto v_resetjp_317_;
}
v_resetjp_317_:
{
lean_object* v___x_320_; lean_object* v_size_x27_321_; lean_object* v___x_322_; lean_object* v_buckets_x27_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; uint8_t v___x_329_; 
v___x_320_ = lean_unsigned_to_nat(1u);
v_size_x27_321_ = lean_nat_add(v_size_300_, v___x_320_);
lean_dec(v_size_300_);
lean_inc(v_bkt_315_);
v___x_322_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_322_, 0, v_a_298_);
lean_ctor_set(v___x_322_, 1, v_b_299_);
lean_ctor_set(v___x_322_, 2, v_bkt_315_);
v_buckets_x27_323_ = lean_array_uset(v_buckets_301_, v___x_314_, v___x_322_);
v___x_324_ = lean_unsigned_to_nat(4u);
v___x_325_ = lean_nat_mul(v_size_x27_321_, v___x_324_);
v___x_326_ = lean_unsigned_to_nat(3u);
v___x_327_ = lean_nat_div(v___x_325_, v___x_326_);
lean_dec(v___x_325_);
v___x_328_ = lean_array_get_size(v_buckets_x27_323_);
v___x_329_ = lean_nat_dec_le(v___x_327_, v___x_328_);
lean_dec(v___x_327_);
if (v___x_329_ == 0)
{
lean_object* v_val_330_; lean_object* v___x_332_; 
v_val_330_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__5_spec__8___redArg(v_buckets_x27_323_);
if (v_isShared_319_ == 0)
{
lean_ctor_set(v___x_318_, 1, v_val_330_);
lean_ctor_set(v___x_318_, 0, v_size_x27_321_);
v___x_332_ = v___x_318_;
goto v_reusejp_331_;
}
else
{
lean_object* v_reuseFailAlloc_333_; 
v_reuseFailAlloc_333_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_333_, 0, v_size_x27_321_);
lean_ctor_set(v_reuseFailAlloc_333_, 1, v_val_330_);
v___x_332_ = v_reuseFailAlloc_333_;
goto v_reusejp_331_;
}
v_reusejp_331_:
{
return v___x_332_;
}
}
else
{
lean_object* v___x_335_; 
if (v_isShared_319_ == 0)
{
lean_ctor_set(v___x_318_, 1, v_buckets_x27_323_);
lean_ctor_set(v___x_318_, 0, v_size_x27_321_);
v___x_335_ = v___x_318_;
goto v_reusejp_334_;
}
else
{
lean_object* v_reuseFailAlloc_336_; 
v_reuseFailAlloc_336_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_336_, 0, v_size_x27_321_);
lean_ctor_set(v_reuseFailAlloc_336_, 1, v_buckets_x27_323_);
v___x_335_ = v_reuseFailAlloc_336_;
goto v_reusejp_334_;
}
v_reusejp_334_:
{
return v___x_335_;
}
}
}
}
else
{
lean_dec(v_b_299_);
lean_dec_ref(v_a_298_);
return v_m_297_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2(lean_object* v_mvarId_344_, lean_object* v_e_345_, lean_object* v_a_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_){
_start:
{
lean_object* v_d_357_; lean_object* v_b_358_; lean_object* v___y_359_; uint8_t v___x_366_; 
v___x_366_ = l_Lean_Expr_hasExprMVar(v_e_345_);
if (v___x_366_ == 0)
{
lean_object* v___x_367_; lean_object* v___x_368_; uint8_t v_tag_369_; 
lean_dec_ref(v_e_345_);
v___x_367_ = ((lean_object*)(l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6___closed__0));
v___x_368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_368_, 0, v___x_367_);
lean_ctor_set(v___x_368_, 1, v_a_346_);
v_tag_369_ = 0;
struct lean_results_1 _res = {v___x_368_, v_tag_369_};
return _res;
}
else
{
uint8_t v___x_370_; 
v___x_370_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__4___redArg(v_a_346_, v_e_345_);
if (v___x_370_ == 0)
{
lean_object* v___x_371_; lean_object* v___x_372_; 
v___x_371_ = lean_box(0);
lean_inc_ref(v_e_345_);
v___x_372_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__5___redArg(v_a_346_, v_e_345_, v___x_371_);
switch(lean_ptr_tag(v_e_345_))
{
case 11:
{
lean_object* v_struct_373_; 
v_struct_373_ = lean_ctor_get(v_e_345_, 2);
lean_inc_ref(v_struct_373_);
lean_dec_ref_known(v_e_345_, 3);
v_e_345_ = v_struct_373_;
v_a_346_ = v___x_372_;
goto _start;
}
case 7:
{
lean_object* v_binderType_376_; lean_object* v_body_377_; 
v_binderType_376_ = lean_ctor_get(v_e_345_, 1);
lean_inc_ref(v_binderType_376_);
v_body_377_ = lean_ctor_get(v_e_345_, 2);
lean_inc_ref(v_body_377_);
lean_dec_ref_known(v_e_345_, 3);
v_d_357_ = v_binderType_376_;
v_b_358_ = v_body_377_;
v___y_359_ = v___x_372_;
goto v___jp_356_;
}
case 6:
{
lean_object* v_binderType_378_; lean_object* v_body_379_; 
v_binderType_378_ = lean_ctor_get(v_e_345_, 1);
lean_inc_ref(v_binderType_378_);
v_body_379_ = lean_ctor_get(v_e_345_, 2);
lean_inc_ref(v_body_379_);
lean_dec_ref_known(v_e_345_, 3);
v_d_357_ = v_binderType_378_;
v_b_358_ = v_body_379_;
v___y_359_ = v___x_372_;
goto v___jp_356_;
}
case 8:
{
lean_object* v_type_380_; lean_object* v_value_381_; lean_object* v_body_382_; lean_object* v___y_383_; uint8_t v___y_384_; 
v_type_380_ = lean_ctor_get(v_e_345_, 1);
lean_inc_ref(v_type_380_);
v_value_381_ = lean_ctor_get(v_e_345_, 2);
lean_inc_ref(v_value_381_);
v_body_382_ = lean_ctor_get(v_e_345_, 3);
lean_inc_ref(v_body_382_);
lean_dec_ref_known(v_e_345_, 4);
{
struct lean_results_1 _res = l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2(v_mvarId_344_, v_type_380_, v___x_372_, v___y_347_, v___y_348_, v___y_349_, v___y_350_, v___y_351_, v___y_352_, v___y_353_, v___y_354_);
v___y_383_ = _res.v0;
v___y_384_ = _res.v1;
}
if (v___y_384_ == 0)
{
lean_object* v_fst_385_; 
v_fst_385_ = lean_ctor_get(v___y_383_, 0);
if (lean_obj_tag(v_fst_385_) == 0)
{
lean_dec_ref(v_body_382_);
lean_dec_ref(v_value_381_);
struct lean_results_1 _res = {v___y_383_, v___y_384_};
return _res;
}
else
{
lean_object* v_snd_386_; lean_object* v___y_387_; uint8_t v___y_388_; 
v_snd_386_ = lean_ctor_get(v___y_383_, 1);
lean_inc(v_snd_386_);
lean_dec(v___y_383_);
{
struct lean_results_1 _res = l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2(v_mvarId_344_, v_value_381_, v_snd_386_, v___y_347_, v___y_348_, v___y_349_, v___y_350_, v___y_351_, v___y_352_, v___y_353_, v___y_354_);
v___y_387_ = _res.v0;
v___y_388_ = _res.v1;
}
if (v___y_388_ == 0)
{
lean_object* v_fst_389_; 
v_fst_389_ = lean_ctor_get(v___y_387_, 0);
if (lean_obj_tag(v_fst_389_) == 0)
{
lean_dec_ref(v_body_382_);
struct lean_results_1 _res = {v___y_387_, v___y_388_};
return _res;
}
else
{
lean_object* v_snd_390_; 
v_snd_390_ = lean_ctor_get(v___y_387_, 1);
lean_inc(v_snd_390_);
lean_dec(v___y_387_);
v_e_345_ = v_body_382_;
v_a_346_ = v_snd_390_;
goto _start;
}
}
else
{
lean_dec_ref(v_body_382_);
struct lean_results_1 _res = {v___y_387_, v___y_388_};
return _res;
}
}
}
else
{
lean_dec_ref(v_body_382_);
lean_dec_ref(v_value_381_);
struct lean_results_1 _res = {v___y_383_, v___y_384_};
return _res;
}
}
case 10:
{
lean_object* v_expr_393_; 
v_expr_393_ = lean_ctor_get(v_e_345_, 1);
lean_inc_ref(v_expr_393_);
lean_dec_ref_known(v_e_345_, 2);
v_e_345_ = v_expr_393_;
v_a_346_ = v___x_372_;
goto _start;
}
case 5:
{
lean_object* v_fn_396_; lean_object* v_arg_397_; lean_object* v___y_398_; uint8_t v___y_399_; 
v_fn_396_ = lean_ctor_get(v_e_345_, 0);
lean_inc_ref(v_fn_396_);
v_arg_397_ = lean_ctor_get(v_e_345_, 1);
lean_inc_ref(v_arg_397_);
lean_dec_ref_known(v_e_345_, 2);
{
struct lean_results_1 _res = l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2(v_mvarId_344_, v_fn_396_, v___x_372_, v___y_347_, v___y_348_, v___y_349_, v___y_350_, v___y_351_, v___y_352_, v___y_353_, v___y_354_);
v___y_398_ = _res.v0;
v___y_399_ = _res.v1;
}
if (v___y_399_ == 0)
{
lean_object* v_fst_400_; 
v_fst_400_ = lean_ctor_get(v___y_398_, 0);
if (lean_obj_tag(v_fst_400_) == 0)
{
lean_dec_ref(v_arg_397_);
struct lean_results_1 _res = {v___y_398_, v___y_399_};
return _res;
}
else
{
lean_object* v_snd_401_; 
v_snd_401_ = lean_ctor_get(v___y_398_, 1);
lean_inc(v_snd_401_);
lean_dec(v___y_398_);
v_e_345_ = v_arg_397_;
v_a_346_ = v_snd_401_;
goto _start;
}
}
else
{
lean_dec_ref(v_arg_397_);
struct lean_results_1 _res = {v___y_398_, v___y_399_};
return _res;
}
}
case 2:
{
lean_object* v_mvarId_404_; 
v_mvarId_404_ = lean_ctor_get(v_e_345_, 0);
lean_inc(v_mvarId_404_);
lean_dec_ref_known(v_e_345_, 1);
return l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6(v_mvarId_344_, v_mvarId_404_, v___x_372_, v___y_347_, v___y_348_, v___y_349_, v___y_350_, v___y_351_, v___y_352_, v___y_353_, v___y_354_);
}
default: 
{
lean_object* v___x_407_; lean_object* v___x_408_; uint8_t v_tag_409_; 
lean_dec_ref(v_e_345_);
v___x_407_ = ((lean_object*)(l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6___closed__0));
v___x_408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_408_, 0, v___x_407_);
lean_ctor_set(v___x_408_, 1, v___x_372_);
v_tag_409_ = 0;
struct lean_results_1 _res = {v___x_408_, v_tag_409_};
return _res;
}
}
}
else
{
lean_object* v___x_410_; lean_object* v___x_411_; uint8_t v_tag_412_; 
lean_dec_ref(v_e_345_);
v___x_410_ = ((lean_object*)(l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6___closed__0));
v___x_411_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_411_, 0, v___x_410_);
lean_ctor_set(v___x_411_, 1, v_a_346_);
v_tag_412_ = 0;
struct lean_results_1 _res = {v___x_411_, v_tag_412_};
return _res;
}
}
v___jp_356_:
{
lean_object* v___y_360_; uint8_t v___y_361_; 
{
struct lean_results_1 _res = l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2(v_mvarId_344_, v_d_357_, v___y_359_, v___y_347_, v___y_348_, v___y_349_, v___y_350_, v___y_351_, v___y_352_, v___y_353_, v___y_354_);
v___y_360_ = _res.v0;
v___y_361_ = _res.v1;
}
if (v___y_361_ == 0)
{
lean_object* v_fst_362_; 
v_fst_362_ = lean_ctor_get(v___y_360_, 0);
if (lean_obj_tag(v_fst_362_) == 0)
{
lean_dec_ref(v_b_358_);
struct lean_results_1 _res = {v___y_360_, v___y_361_};
return _res;
}
else
{
lean_object* v_snd_363_; 
v_snd_363_ = lean_ctor_get(v___y_360_, 1);
lean_inc(v_snd_363_);
lean_dec(v___y_360_);
v_e_345_ = v_b_358_;
v_a_346_ = v_snd_363_;
goto _start;
}
}
else
{
lean_dec_ref(v_b_358_);
struct lean_results_1 _res = {v___y_360_, v___y_361_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6(lean_object* v_mvarId_413_, lean_object* v_mvarId_x27_414_, lean_object* v_a_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_, lean_object* v___y_421_, lean_object* v___y_422_, lean_object* v___y_423_){
_start:
{
uint8_t v___x_425_; 
v___x_425_ = l_Lean_instBEqMVarId_beq(v_mvarId_413_, v_mvarId_x27_414_);
if (v___x_425_ == 0)
{
lean_object* v___y_426_; uint8_t v___y_427_; 
{
struct lean_results_1 _res = l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6_spec__10___redArg(v_mvarId_x27_414_, v_a_415_, v___y_421_);
v___y_426_ = _res.v0;
v___y_427_ = _res.v1;
}
if (v___y_427_ == 0)
{
lean_object* v_fst_428_; 
v_fst_428_ = lean_ctor_get(v___y_426_, 0);
lean_inc(v_fst_428_);
if (lean_obj_tag(v_fst_428_) == 0)
{
lean_object* v_snd_429_; lean_object* v___x_431_; uint8_t v_isShared_432_; uint8_t v_isSharedCheck_445_; 
lean_dec(v_mvarId_x27_414_);
v_snd_429_ = lean_ctor_get(v___y_426_, 1);
v_isSharedCheck_445_ = !lean_is_exclusive(v___y_426_);
if (v_isSharedCheck_445_ == 0)
{
lean_object* v_unused_446_; 
v_unused_446_ = lean_ctor_get(v___y_426_, 0);
lean_dec(v_unused_446_);
v___x_431_ = v___y_426_;
v_isShared_432_ = v_isSharedCheck_445_;
goto v_resetjp_430_;
}
else
{
lean_inc(v_snd_429_);
lean_dec(v___y_426_);
v___x_431_ = lean_box(0);
v_isShared_432_ = v_isSharedCheck_445_;
goto v_resetjp_430_;
}
v_resetjp_430_:
{
lean_object* v_a_433_; lean_object* v___x_435_; uint8_t v_isShared_436_; uint8_t v_isSharedCheck_444_; 
v_a_433_ = lean_ctor_get(v_fst_428_, 0);
v_isSharedCheck_444_ = !lean_is_exclusive(v_fst_428_);
if (v_isSharedCheck_444_ == 0)
{
v___x_435_ = v_fst_428_;
v_isShared_436_ = v_isSharedCheck_444_;
goto v_resetjp_434_;
}
else
{
lean_inc(v_a_433_);
lean_dec(v_fst_428_);
v___x_435_ = lean_box(0);
v_isShared_436_ = v_isSharedCheck_444_;
goto v_resetjp_434_;
}
v_resetjp_434_:
{
lean_object* v___x_438_; 
if (v_isShared_436_ == 0)
{
v___x_438_ = v___x_435_;
goto v_reusejp_437_;
}
else
{
lean_object* v_reuseFailAlloc_443_; 
v_reuseFailAlloc_443_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_443_, 0, v_a_433_);
v___x_438_ = v_reuseFailAlloc_443_;
goto v_reusejp_437_;
}
v_reusejp_437_:
{
lean_object* v___x_440_; 
if (v_isShared_432_ == 0)
{
lean_ctor_set(v___x_431_, 0, v___x_438_);
v___x_440_ = v___x_431_;
goto v_reusejp_439_;
}
else
{
lean_object* v_reuseFailAlloc_442_; 
v_reuseFailAlloc_442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_442_, 0, v___x_438_);
lean_ctor_set(v_reuseFailAlloc_442_, 1, v_snd_429_);
v___x_440_ = v_reuseFailAlloc_442_;
goto v_reusejp_439_;
}
v_reusejp_439_:
{
uint8_t v_tag_441_; 
v_tag_441_ = 0;
struct lean_results_1 _res = {v___x_440_, v_tag_441_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_447_; 
v_a_447_ = lean_ctor_get(v_fst_428_, 0);
lean_inc(v_a_447_);
lean_dec_ref_known(v_fst_428_, 1);
if (!lean_is_scalar(v_a_447_))
{
lean_object* v_snd_488_; lean_object* v_val_489_; 
lean_dec(v_mvarId_x27_414_);
v_snd_488_ = lean_ctor_get(v___y_426_, 1);
lean_inc(v_snd_488_);
lean_dec(v___y_426_);
v_val_489_ = lean_ctor_get(v_a_447_, 0);
lean_inc(v_val_489_);
lean_dec_ref_known(v_a_447_, 1);
return l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2(v_mvarId_413_, v_val_489_, v_snd_488_, v___y_416_, v___y_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_, v___y_423_);
}
else
{
lean_object* v_snd_448_; lean_object* v___y_449_; uint8_t v___y_450_; 
v_snd_448_ = lean_ctor_get(v___y_426_, 1);
lean_inc(v_snd_448_);
lean_dec(v___y_426_);
{
struct lean_results_1 _res = l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6_spec__11___redArg(v_mvarId_x27_414_, v_snd_448_, v___y_421_);
v___y_449_ = _res.v0;
v___y_450_ = _res.v1;
}
lean_dec(v_mvarId_x27_414_);
if (v___y_450_ == 0)
{
lean_object* v_fst_451_; 
v_fst_451_ = lean_ctor_get(v___y_449_, 0);
lean_inc(v_fst_451_);
if (lean_obj_tag(v_fst_451_) == 0)
{
lean_object* v_snd_452_; lean_object* v___x_454_; uint8_t v_isShared_455_; uint8_t v_isSharedCheck_468_; 
v_snd_452_ = lean_ctor_get(v___y_449_, 1);
v_isSharedCheck_468_ = !lean_is_exclusive(v___y_449_);
if (v_isSharedCheck_468_ == 0)
{
lean_object* v_unused_469_; 
v_unused_469_ = lean_ctor_get(v___y_449_, 0);
lean_dec(v_unused_469_);
v___x_454_ = v___y_449_;
v_isShared_455_ = v_isSharedCheck_468_;
goto v_resetjp_453_;
}
else
{
lean_inc(v_snd_452_);
lean_dec(v___y_449_);
v___x_454_ = lean_box(0);
v_isShared_455_ = v_isSharedCheck_468_;
goto v_resetjp_453_;
}
v_resetjp_453_:
{
lean_object* v_a_456_; lean_object* v___x_458_; uint8_t v_isShared_459_; uint8_t v_isSharedCheck_467_; 
v_a_456_ = lean_ctor_get(v_fst_451_, 0);
v_isSharedCheck_467_ = !lean_is_exclusive(v_fst_451_);
if (v_isSharedCheck_467_ == 0)
{
v___x_458_ = v_fst_451_;
v_isShared_459_ = v_isSharedCheck_467_;
goto v_resetjp_457_;
}
else
{
lean_inc(v_a_456_);
lean_dec(v_fst_451_);
v___x_458_ = lean_box(0);
v_isShared_459_ = v_isSharedCheck_467_;
goto v_resetjp_457_;
}
v_resetjp_457_:
{
lean_object* v___x_461_; 
if (v_isShared_459_ == 0)
{
v___x_461_ = v___x_458_;
goto v_reusejp_460_;
}
else
{
lean_object* v_reuseFailAlloc_466_; 
v_reuseFailAlloc_466_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_466_, 0, v_a_456_);
v___x_461_ = v_reuseFailAlloc_466_;
goto v_reusejp_460_;
}
v_reusejp_460_:
{
lean_object* v___x_463_; 
if (v_isShared_455_ == 0)
{
lean_ctor_set(v___x_454_, 0, v___x_461_);
v___x_463_ = v___x_454_;
goto v_reusejp_462_;
}
else
{
lean_object* v_reuseFailAlloc_465_; 
v_reuseFailAlloc_465_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_465_, 0, v___x_461_);
lean_ctor_set(v_reuseFailAlloc_465_, 1, v_snd_452_);
v___x_463_ = v_reuseFailAlloc_465_;
goto v_reusejp_462_;
}
v_reusejp_462_:
{
uint8_t v_tag_464_; 
v_tag_464_ = 0;
struct lean_results_1 _res = {v___x_463_, v_tag_464_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_470_; 
v_a_470_ = lean_ctor_get(v_fst_451_, 0);
lean_inc(v_a_470_);
lean_dec_ref_known(v_fst_451_, 1);
if (!lean_is_scalar(v_a_470_))
{
lean_object* v_val_482_; lean_object* v_snd_483_; lean_object* v_mvarIdPending_484_; 
v_val_482_ = lean_ctor_get(v_a_470_, 0);
lean_inc(v_val_482_);
lean_dec_ref_known(v_a_470_, 1);
v_snd_483_ = lean_ctor_get(v___y_449_, 1);
lean_inc(v_snd_483_);
lean_dec(v___y_449_);
v_mvarIdPending_484_ = lean_ctor_get(v_val_482_, 1);
lean_inc(v_mvarIdPending_484_);
lean_dec(v_val_482_);
v_mvarId_x27_414_ = v_mvarIdPending_484_;
v_a_415_ = v_snd_483_;
goto _start;
}
else
{
lean_object* v_snd_471_; lean_object* v___x_473_; uint8_t v_isShared_474_; uint8_t v_isSharedCheck_480_; 
v_snd_471_ = lean_ctor_get(v___y_449_, 1);
v_isSharedCheck_480_ = !lean_is_exclusive(v___y_449_);
if (v_isSharedCheck_480_ == 0)
{
lean_object* v_unused_481_; 
v_unused_481_ = lean_ctor_get(v___y_449_, 0);
lean_dec(v_unused_481_);
v___x_473_ = v___y_449_;
v_isShared_474_ = v_isSharedCheck_480_;
goto v_resetjp_472_;
}
else
{
lean_inc(v_snd_471_);
lean_dec(v___y_449_);
v___x_473_ = lean_box(0);
v_isShared_474_ = v_isSharedCheck_480_;
goto v_resetjp_472_;
}
v_resetjp_472_:
{
lean_object* v___x_475_; lean_object* v___x_477_; 
v___x_475_ = ((lean_object*)(l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6___closed__0));
if (v_isShared_474_ == 0)
{
lean_ctor_set(v___x_473_, 0, v___x_475_);
v___x_477_ = v___x_473_;
goto v_reusejp_476_;
}
else
{
lean_object* v_reuseFailAlloc_479_; 
v_reuseFailAlloc_479_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_479_, 0, v___x_475_);
lean_ctor_set(v_reuseFailAlloc_479_, 1, v_snd_471_);
v___x_477_ = v_reuseFailAlloc_479_;
goto v_reusejp_476_;
}
v_reusejp_476_:
{
uint8_t v_tag_478_; 
v_tag_478_ = 0;
struct lean_results_1 _res = {v___x_477_, v_tag_478_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_487_; 
v_tag_487_ = 1;
struct lean_results_1 _res = {v___y_449_, v_tag_487_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_492_; 
lean_dec(v_mvarId_x27_414_);
v_tag_492_ = 1;
struct lean_results_1 _res = {v___y_426_, v_tag_492_};
return _res;
}
}
else
{
lean_object* v___x_493_; lean_object* v___x_494_; uint8_t v_tag_495_; 
lean_dec(v_mvarId_x27_414_);
v___x_493_ = ((lean_object*)(l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6___closed__1));
v___x_494_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_494_, 0, v___x_493_);
lean_ctor_set(v___x_494_, 1, v_a_415_);
v_tag_495_ = 0;
struct lean_results_1 _res = {v___x_494_, v_tag_495_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6___boxed(lean_object* v_mvarId_496_, lean_object* v_mvarId_x27_497_, lean_object* v_a_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_, lean_object* v___y_503_, lean_object* v___y_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_){
_start:
{
lean_object* v_res_508_; 
{
struct lean_results_1 _res = l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6(v_mvarId_496_, v_mvarId_x27_497_, v_a_498_, v___y_499_, v___y_500_, v___y_501_, v___y_502_, v___y_503_, v___y_504_, v___y_505_, v___y_506_);
v_res_508_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_508_, 0, _res.v0);
}
lean_dec(v___y_506_);
lean_dec_ref(v___y_505_);
lean_dec(v___y_504_);
lean_dec_ref(v___y_503_);
lean_dec(v___y_502_);
lean_dec_ref(v___y_501_);
lean_dec(v___y_500_);
lean_dec_ref(v___y_499_);
lean_dec(v_mvarId_496_);
return v_res_508_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2___boxed(lean_object* v_mvarId_509_, lean_object* v_e_510_, lean_object* v_a_511_, lean_object* v___y_512_, lean_object* v___y_513_, lean_object* v___y_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_, lean_object* v___y_519_, lean_object* v___y_520_){
_start:
{
lean_object* v_res_521_; 
{
struct lean_results_1 _res = l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2(v_mvarId_509_, v_e_510_, v_a_511_, v___y_512_, v___y_513_, v___y_514_, v___y_515_, v___y_516_, v___y_517_, v___y_518_, v___y_519_);
v_res_521_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_521_, 0, _res.v0);
}
lean_dec(v___y_519_);
lean_dec_ref(v___y_518_);
lean_dec(v___y_517_);
lean_dec_ref(v___y_516_);
lean_dec(v___y_515_);
lean_dec_ref(v___y_514_);
lean_dec(v___y_513_);
lean_dec_ref(v___y_512_);
lean_dec(v_mvarId_509_);
return v_res_521_;
}
}
static lean_object* _init_l_Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2___closed__0(void){
_start:
{
lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; 
v___x_522_ = lean_box(0);
v___x_523_ = lean_unsigned_to_nat(16u);
v___x_524_ = lean_mk_array(v___x_523_, v___x_522_);
return v___x_524_;
}
}
static lean_object* _init_l_Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2___closed__1(void){
_start:
{
lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; 
v___x_525_ = lean_obj_once(&l_Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2___closed__0, &l_Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2___closed__0_once, _init_l_Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2___closed__0);
v___x_526_ = lean_unsigned_to_nat(0u);
v___x_527_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_527_, 0, v___x_526_);
lean_ctor_set(v___x_527_, 1, v___x_525_);
return v___x_527_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2(lean_object* v_mvarId_528_, lean_object* v_e_529_, lean_object* v___y_530_, lean_object* v___y_531_, lean_object* v___y_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_, lean_object* v___y_537_){
_start:
{
uint8_t v___x_539_; 
v___x_539_ = l_Lean_Expr_hasExprMVar(v_e_529_);
if (v___x_539_ == 0)
{
uint8_t v___x_540_; uint8_t v_tag_541_; lean_object* v___x_542_; 
lean_dec_ref(v_e_529_);
v___x_540_ = 1;
v_tag_541_ = 0;
v___x_542_ = lean_box(v___x_540_);
struct lean_results_1 _res = {v___x_542_, v_tag_541_};
return _res;
}
else
{
uint8_t v___x_543_; lean_object* v___x_544_; lean_object* v___y_545_; uint8_t v___y_546_; 
v___x_543_ = 0;
v___x_544_ = lean_obj_once(&l_Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2___closed__1, &l_Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2___closed__1_once, _init_l_Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2___closed__1);
{
struct lean_results_1 _res = l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2(v_mvarId_528_, v_e_529_, v___x_544_, v___y_530_, v___y_531_, v___y_532_, v___y_533_, v___y_534_, v___y_535_, v___y_536_, v___y_537_);
v___y_545_ = _res.v0;
v___y_546_ = _res.v1;
}
if (v___y_546_ == 0)
{
lean_object* v_fst_547_; 
v_fst_547_ = lean_ctor_get(v___y_545_, 0);
lean_inc(v_fst_547_);
lean_dec(v___y_545_);
if (lean_obj_tag(v_fst_547_) == 0)
{
uint8_t v_tag_548_; lean_object* v___x_549_; 
lean_dec_ref_known(v_fst_547_, 1);
v_tag_548_ = 0;
v___x_549_ = lean_box(v___x_543_);
struct lean_results_1 _res = {v___x_549_, v_tag_548_};
return _res;
}
else
{
uint8_t v_tag_550_; lean_object* v___x_551_; 
lean_dec_ref_known(v_fst_547_, 1);
v_tag_550_ = 0;
v___x_551_ = lean_box(v___x_539_);
struct lean_results_1 _res = {v___x_551_, v_tag_550_};
return _res;
}
}
else
{
uint8_t v_tag_552_; 
v_tag_552_ = 1;
struct lean_results_1 _res = {v___y_545_, v_tag_552_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2___boxed(lean_object* v_mvarId_553_, lean_object* v_e_554_, lean_object* v___y_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_, lean_object* v___y_562_, lean_object* v___y_563_){
_start:
{
lean_object* v_res_564_; 
{
struct lean_results_1 _res = l_Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2(v_mvarId_553_, v_e_554_, v___y_555_, v___y_556_, v___y_557_, v___y_558_, v___y_559_, v___y_560_, v___y_561_, v___y_562_);
v_res_564_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_564_, 0, _res.v0);
}
lean_dec(v___y_562_);
lean_dec_ref(v___y_561_);
lean_dec(v___y_560_);
lean_dec_ref(v___y_559_);
lean_dec(v___y_558_);
lean_dec_ref(v___y_557_);
lean_dec(v___y_556_);
lean_dec_ref(v___y_555_);
lean_dec(v_mvarId_553_);
return v_res_564_;
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_Elab_Tactic_elabRewrite_spec__1(lean_object* v___x_565_, lean_object* v___x_566_, lean_object* v_a_567_, lean_object* v_a_568_){
_start:
{
if (!lean_is_scalar(v_a_567_))
{
lean_object* v_head_570_; lean_object* v_tail_571_; lean_object* v___x_573_; uint8_t v_isShared_574_; uint8_t v_isSharedCheck_583_; 
v_head_570_ = lean_ctor_get(v_a_567_, 0);
v_tail_571_ = lean_ctor_get(v_a_567_, 1);
v_isSharedCheck_583_ = !lean_is_exclusive(v_a_567_);
if (v_isSharedCheck_583_ == 0)
{
v___x_573_ = v_a_567_;
v_isShared_574_ = v_isSharedCheck_583_;
goto v_resetjp_572_;
}
else
{
lean_inc(v_tail_571_);
lean_inc(v_head_570_);
lean_dec(v_a_567_);
v___x_573_ = lean_box(0);
v_isShared_574_ = v_isSharedCheck_583_;
goto v_resetjp_572_;
}
v_resetjp_572_:
{
lean_object* v___x_575_; lean_object* v_index_576_; uint8_t v___x_577_; 
lean_inc(v_head_570_);
v___x_575_ = l_Lean_MetavarContext_getDecl(v___x_565_, v_head_570_);
v_index_576_ = lean_ctor_get(v___x_575_, 6);
lean_inc(v_index_576_);
lean_dec_ref(v___x_575_);
v___x_577_ = lean_nat_dec_le(v___x_566_, v_index_576_);
lean_dec(v_index_576_);
if (v___x_577_ == 0)
{
lean_del_object(v___x_573_);
lean_dec(v_head_570_);
v_a_567_ = v_tail_571_;
goto _start;
}
else
{
lean_object* v___x_580_; 
if (v_isShared_574_ == 0)
{
lean_ctor_set(v___x_573_, 1, v_a_568_);
v___x_580_ = v___x_573_;
goto v_reusejp_579_;
}
else
{
lean_object* v_reuseFailAlloc_582_; 
v_reuseFailAlloc_582_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_582_, 0, v_head_570_);
lean_ctor_set(v_reuseFailAlloc_582_, 1, v_a_568_);
v___x_580_ = v_reuseFailAlloc_582_;
goto v_reusejp_579_;
}
v_reusejp_579_:
{
v_a_567_ = v_tail_571_;
v_a_568_ = v___x_580_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_569_; 
v___x_569_ = l_List_reverse___redArg(v_a_568_);
return v___x_569_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_Elab_Tactic_elabRewrite_spec__1___boxed(lean_object* v___x_584_, lean_object* v___x_585_, lean_object* v_a_586_, lean_object* v_a_587_){
_start:
{
lean_object* v_res_588_; 
v_res_588_ = l_List_filterTR_loop___at___00Lean_Elab_Tactic_elabRewrite_spec__1(v___x_584_, v___x_585_, v_a_586_, v_a_587_);
lean_dec(v___x_585_);
lean_dec_ref(v___x_584_);
return v_res_588_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3_spec__4_spec__9(lean_object* v_msgData_589_, lean_object* v___y_590_, lean_object* v___y_591_, lean_object* v___y_592_, lean_object* v___y_593_){
_start:
{
lean_object* v___x_595_; lean_object* v_env_596_; uint8_t v___x_597_; lean_object* v_env_598_; lean_object* v___x_599_; lean_object* v_toCold_600_; lean_object* v_mctx_601_; lean_object* v_lctx_602_; lean_object* v_options_603_; lean_object* v___x_604_; lean_object* v___x_605_; uint8_t v_tag_606_; 
v___x_595_ = lean_st_ref_get(v___y_593_);
v_env_596_ = lean_ctor_get(v___x_595_, 0);
lean_inc_ref(v_env_596_);
lean_dec(v___x_595_);
v___x_597_ = 0;
v_env_598_ = l_Lean_Environment_setRecordingDeps(v_env_596_, v___x_597_);
v___x_599_ = lean_st_ref_get(v___y_591_);
v_toCold_600_ = lean_ctor_get(v___y_592_, 0);
v_mctx_601_ = lean_ctor_get(v___x_599_, 0);
lean_inc_ref(v_mctx_601_);
lean_dec(v___x_599_);
v_lctx_602_ = lean_ctor_get(v___y_590_, 2);
v_options_603_ = lean_ctor_get(v_toCold_600_, 2);
lean_inc_ref(v_options_603_);
lean_inc_ref(v_lctx_602_);
v___x_604_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_604_, 0, v_env_598_);
lean_ctor_set(v___x_604_, 1, v_mctx_601_);
lean_ctor_set(v___x_604_, 2, v_lctx_602_);
lean_ctor_set(v___x_604_, 3, v_options_603_);
v___x_605_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_605_, 0, v___x_604_);
lean_ctor_set(v___x_605_, 1, v_msgData_589_);
v_tag_606_ = 0;
struct lean_results_1 _res = {v___x_605_, v_tag_606_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3_spec__4_spec__9___boxed(lean_object* v_msgData_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_, lean_object* v___y_612_){
_start:
{
lean_object* v_res_613_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3_spec__4_spec__9(v_msgData_607_, v___y_608_, v___y_609_, v___y_610_, v___y_611_);
v_res_613_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_613_, 0, _res.v0);
}
lean_dec(v___y_611_);
lean_dec_ref(v___y_610_);
lean_dec(v___y_609_);
lean_dec_ref(v___y_608_);
return v_res_613_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3_spec__4___redArg(lean_object* v_msg_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_, lean_object* v___y_618_){
_start:
{
lean_object* v_ref_620_; lean_object* v___y_621_; uint8_t v___y_622_; lean_object* v___x_623_; uint8_t v_tag_624_; 
v_ref_620_ = lean_ctor_get(v___y_617_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3_spec__4_spec__9(v_msg_614_, v___y_615_, v___y_616_, v___y_617_, v___y_618_);
v___y_621_ = _res.v0;
v___y_622_ = _res.v1;
}
lean_inc(v_ref_620_);
v___x_623_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_623_, 0, v_ref_620_);
lean_ctor_set(v___x_623_, 1, v___y_621_);
v_tag_624_ = 1;
struct lean_results_1 _res = {v___x_623_, v_tag_624_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3_spec__4___redArg___boxed(lean_object* v_msg_625_, lean_object* v___y_626_, lean_object* v___y_627_, lean_object* v___y_628_, lean_object* v___y_629_, lean_object* v___y_630_){
_start:
{
lean_object* v_res_631_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3_spec__4___redArg(v_msg_625_, v___y_626_, v___y_627_, v___y_628_, v___y_629_);
v_res_631_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_631_, 0, _res.v0);
}
lean_dec(v___y_629_);
lean_dec_ref(v___y_628_);
lean_dec(v___y_627_);
lean_dec_ref(v___y_626_);
return v_res_631_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3___redArg(lean_object* v_ref_632_, lean_object* v_msg_633_, lean_object* v___y_634_, lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v___y_637_, lean_object* v___y_638_, lean_object* v___y_639_, lean_object* v___y_640_, lean_object* v___y_641_){
_start:
{
lean_object* v_toCold_643_; lean_object* v_currRecDepth_644_; lean_object* v_ref_645_; uint16_t v_optionFlags_646_; uint8_t v_suppressElabErrors_647_; uint8_t v_checkDeprecated_648_; uint8_t v_isRecordingDeps_649_; lean_object* v_ref_650_; lean_object* v___x_651_; lean_object* v___y_652_; uint8_t v___y_653_; 
v_toCold_643_ = lean_ctor_get(v___y_640_, 0);
v_currRecDepth_644_ = lean_ctor_get(v___y_640_, 1);
v_ref_645_ = lean_ctor_get(v___y_640_, 2);
v_optionFlags_646_ = lean_ctor_get_uint16(v___y_640_, sizeof(void*)*3);
v_suppressElabErrors_647_ = lean_ctor_get_uint8(v___y_640_, sizeof(void*)*3 + 2);
v_checkDeprecated_648_ = lean_ctor_get_uint8(v___y_640_, sizeof(void*)*3 + 3);
v_isRecordingDeps_649_ = lean_ctor_get_uint8(v___y_640_, sizeof(void*)*3 + 4);
v_ref_650_ = l_Lean_replaceRef(v_ref_632_, v_ref_645_);
lean_inc(v_currRecDepth_644_);
lean_inc_ref(v_toCold_643_);
v___x_651_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_651_, 0, v_toCold_643_);
lean_ctor_set(v___x_651_, 1, v_currRecDepth_644_);
lean_ctor_set(v___x_651_, 2, v_ref_650_);
lean_ctor_set_uint16(v___x_651_, sizeof(void*)*3, v_optionFlags_646_);
lean_ctor_set_uint8(v___x_651_, sizeof(void*)*3 + 2, v_suppressElabErrors_647_);
lean_ctor_set_uint8(v___x_651_, sizeof(void*)*3 + 3, v_checkDeprecated_648_);
lean_ctor_set_uint8(v___x_651_, sizeof(void*)*3 + 4, v_isRecordingDeps_649_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3_spec__4___redArg(v_msg_633_, v___y_638_, v___y_639_, v___x_651_, v___y_641_);
v___y_652_ = _res.v0;
v___y_653_ = _res.v1;
}
lean_dec_ref_known(v___x_651_, 3);
struct lean_results_1 _res = {v___y_652_, v___y_653_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3___redArg___boxed(lean_object* v_ref_654_, lean_object* v_msg_655_, lean_object* v___y_656_, lean_object* v___y_657_, lean_object* v___y_658_, lean_object* v___y_659_, lean_object* v___y_660_, lean_object* v___y_661_, lean_object* v___y_662_, lean_object* v___y_663_, lean_object* v___y_664_){
_start:
{
lean_object* v_res_665_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3___redArg(v_ref_654_, v_msg_655_, v___y_656_, v___y_657_, v___y_658_, v___y_659_, v___y_660_, v___y_661_, v___y_662_, v___y_663_);
v_res_665_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_665_, 0, _res.v0);
}
lean_dec(v___y_663_);
lean_dec_ref(v___y_662_);
lean_dec(v___y_661_);
lean_dec_ref(v___y_660_);
lean_dec(v___y_659_);
lean_dec_ref(v___y_658_);
lean_dec(v___y_657_);
lean_dec_ref(v___y_656_);
lean_dec(v_ref_654_);
return v_res_665_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_elabRewrite___closed__1(void){
_start:
{
lean_object* v___x_667_; lean_object* v___x_668_; 
v___x_667_ = ((lean_object*)(l_Lean_Elab_Tactic_elabRewrite___closed__0));
v___x_668_ = l_Lean_stringToMessageData(v___x_667_);
return v___x_668_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_elabRewrite___closed__3(void){
_start:
{
lean_object* v___x_670_; lean_object* v___x_671_; 
v___x_670_ = ((lean_object*)(l_Lean_Elab_Tactic_elabRewrite___closed__2));
v___x_671_ = l_Lean_stringToMessageData(v___x_670_);
return v___x_671_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabRewrite(lean_object* v_mvarId_672_, lean_object* v_e_673_, lean_object* v_stx_674_, uint8_t v_symm_675_, lean_object* v_config_676_, lean_object* v_a_677_, lean_object* v_a_678_, lean_object* v_a_679_, lean_object* v_a_680_, lean_object* v_a_681_, lean_object* v_a_682_, lean_object* v_a_683_, lean_object* v_a_684_){
_start:
{
lean_object* v___x_686_; lean_object* v_mctx_687_; lean_object* v_mvarCounter_688_; lean_object* v___x_689_; uint8_t v___x_690_; lean_object* v___y_691_; uint8_t v___y_692_; 
v___x_686_ = lean_st_ref_get(v_a_682_);
v_mctx_687_ = lean_ctor_get(v___x_686_, 0);
lean_inc_ref(v_mctx_687_);
lean_dec(v___x_686_);
v_mvarCounter_688_ = lean_ctor_get(v_mctx_687_, 3);
lean_inc(v_mvarCounter_688_);
lean_dec_ref(v_mctx_687_);
v___x_689_ = lean_box(0);
v___x_690_ = 1;
lean_inc(v_stx_674_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabTerm(v_stx_674_, v___x_689_, v___x_690_, v_a_677_, v_a_678_, v_a_679_, v_a_680_, v_a_681_, v_a_682_, v_a_683_, v_a_684_);
v___y_691_ = _res.v0;
v___y_692_ = _res.v1;
}
if (v___y_692_ == 0)
{
lean_object* v___x_693_; lean_object* v___f_694_; lean_object* v___y_696_; lean_object* v___y_697_; lean_object* v___y_698_; lean_object* v___y_699_; lean_object* v___y_700_; lean_object* v___y_701_; lean_object* v___y_702_; lean_object* v___y_703_; lean_object* v___y_722_; lean_object* v___y_723_; lean_object* v___y_724_; lean_object* v___y_725_; lean_object* v___y_726_; lean_object* v___y_727_; lean_object* v___y_728_; lean_object* v___y_729_; uint8_t v___x_745_; 
v___x_693_ = lean_box(v_symm_675_);
lean_inc(v___y_691_);
lean_inc_ref(v_e_673_);
lean_inc(v_mvarId_672_);
v___f_694_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_elabRewrite___lam__0___boxed), 14, 5);
lean_closure_set(v___f_694_, 0, v_mvarId_672_);
lean_closure_set(v___f_694_, 1, v_e_673_);
lean_closure_set(v___f_694_, 2, v___y_691_);
lean_closure_set(v___f_694_, 3, v___x_693_);
lean_closure_set(v___f_694_, 4, v_config_676_);
v___x_745_ = l_Lean_Expr_hasSyntheticSorry(v___y_691_);
if (v___x_745_ == 0)
{
v___y_722_ = v_a_677_;
v___y_723_ = v_a_678_;
v___y_724_ = v_a_679_;
v___y_725_ = v_a_680_;
v___y_726_ = v_a_681_;
v___y_727_ = v_a_682_;
v___y_728_ = v_a_683_;
v___y_729_ = v_a_684_;
goto v___jp_721_;
}
else
{
lean_object* v___y_746_; uint8_t v___y_747_; uint8_t v_tag_748_; 
lean_dec_ref(v___f_694_);
lean_dec(v___y_691_);
lean_dec(v_mvarCounter_688_);
lean_dec(v_stx_674_);
lean_dec_ref(v_e_673_);
lean_dec(v_mvarId_672_);
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTactic___at___00Lean_Elab_Tactic_elabRewrite_spec__4___redArg();
v___y_746_ = _res.v0;
v___y_747_ = _res.v1;
}
v_tag_748_ = 1;
struct lean_results_1 _res = {v___y_746_, v_tag_748_};
return _res;
}
v___jp_695_:
{
lean_object* v___y_704_; uint8_t v___y_705_; 
{
struct lean_results_1 _res = l_Lean_Meta_withInstancesTypeCheckNote___at___00Lean_Elab_Tactic_elabRewrite_spec__0___redArg(v_e_673_, v___f_694_, v___y_696_, v___y_697_, v___y_698_, v___y_699_, v___y_700_, v___y_701_, v___y_702_, v___y_703_);
v___y_704_ = _res.v0;
v___y_705_ = _res.v1;
}
if (v___y_705_ == 0)
{
lean_object* v___x_706_; lean_object* v_mctx_707_; lean_object* v_eNew_708_; lean_object* v_eqProof_709_; lean_object* v_mvarIds_710_; lean_object* v___x_712_; uint8_t v_isShared_713_; uint8_t v_isSharedCheck_720_; 
v___x_706_ = lean_st_ref_get(v___y_701_);
v_mctx_707_ = lean_ctor_get(v___x_706_, 0);
lean_inc_ref(v_mctx_707_);
lean_dec(v___x_706_);
v_eNew_708_ = lean_ctor_get(v___y_704_, 0);
v_eqProof_709_ = lean_ctor_get(v___y_704_, 1);
v_mvarIds_710_ = lean_ctor_get(v___y_704_, 2);
v_isSharedCheck_720_ = !lean_is_exclusive(v___y_704_);
if (v_isSharedCheck_720_ == 0)
{
v___x_712_ = v___y_704_;
v_isShared_713_ = v_isSharedCheck_720_;
goto v_resetjp_711_;
}
else
{
lean_inc(v_mvarIds_710_);
lean_inc(v_eqProof_709_);
lean_inc(v_eNew_708_);
lean_dec(v___y_704_);
v___x_712_ = lean_box(0);
v_isShared_713_ = v_isSharedCheck_720_;
goto v_resetjp_711_;
}
v_resetjp_711_:
{
lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_717_; 
v___x_714_ = lean_box(0);
v___x_715_ = l_List_filterTR_loop___at___00Lean_Elab_Tactic_elabRewrite_spec__1(v_mctx_707_, v_mvarCounter_688_, v_mvarIds_710_, v___x_714_);
lean_dec(v_mvarCounter_688_);
lean_dec_ref(v_mctx_707_);
if (v_isShared_713_ == 0)
{
lean_ctor_set(v___x_712_, 2, v___x_715_);
v___x_717_ = v___x_712_;
goto v_reusejp_716_;
}
else
{
lean_object* v_reuseFailAlloc_719_; 
v_reuseFailAlloc_719_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_719_, 0, v_eNew_708_);
lean_ctor_set(v_reuseFailAlloc_719_, 1, v_eqProof_709_);
lean_ctor_set(v_reuseFailAlloc_719_, 2, v___x_715_);
v___x_717_ = v_reuseFailAlloc_719_;
goto v_reusejp_716_;
}
v_reusejp_716_:
{
uint8_t v_tag_718_; 
v_tag_718_ = 0;
struct lean_results_1 _res = {v___x_717_, v_tag_718_};
return _res;
}
}
}
else
{
lean_dec(v_mvarCounter_688_);
struct lean_results_1 _res = {v___y_704_, v___y_705_};
return _res;
}
}
v___jp_721_:
{
lean_object* v___y_730_; uint8_t v___y_731_; 
lean_inc(v___y_691_);
{
struct lean_results_1 _res = l_Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2(v_mvarId_672_, v___y_691_, v___y_722_, v___y_723_, v___y_724_, v___y_725_, v___y_726_, v___y_727_, v___y_728_, v___y_729_);
v___y_730_ = _res.v0;
v___y_731_ = _res.v1;
}
if (v___y_731_ == 0)
{
uint8_t v___x_732_; 
v___x_732_ = lean_unbox(v___y_730_);
lean_dec(v___y_730_);
if (v___x_732_ == 0)
{
lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___y_741_; uint8_t v___y_742_; uint8_t v_tag_743_; 
lean_dec_ref(v___f_694_);
lean_dec(v_mvarCounter_688_);
lean_dec_ref(v_e_673_);
v___x_733_ = lean_obj_once(&l_Lean_Elab_Tactic_elabRewrite___closed__1, &l_Lean_Elab_Tactic_elabRewrite___closed__1_once, _init_l_Lean_Elab_Tactic_elabRewrite___closed__1);
v___x_734_ = l_Lean_indentExpr(v___y_691_);
v___x_735_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_735_, 0, v___x_733_);
lean_ctor_set(v___x_735_, 1, v___x_734_);
v___x_736_ = lean_obj_once(&l_Lean_Elab_Tactic_elabRewrite___closed__3, &l_Lean_Elab_Tactic_elabRewrite___closed__3_once, _init_l_Lean_Elab_Tactic_elabRewrite___closed__3);
v___x_737_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_737_, 0, v___x_735_);
lean_ctor_set(v___x_737_, 1, v___x_736_);
v___x_738_ = l_Lean_Expr_mvar___override(v_mvarId_672_);
v___x_739_ = l_Lean_MessageData_ofExpr(v___x_738_);
v___x_740_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_740_, 0, v___x_737_);
lean_ctor_set(v___x_740_, 1, v___x_739_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3___redArg(v_stx_674_, v___x_740_, v___y_722_, v___y_723_, v___y_724_, v___y_725_, v___y_726_, v___y_727_, v___y_728_, v___y_729_);
v___y_741_ = _res.v0;
v___y_742_ = _res.v1;
}
lean_dec(v_stx_674_);
v_tag_743_ = 1;
struct lean_results_1 _res = {v___y_741_, v_tag_743_};
return _res;
}
else
{
lean_dec(v___y_691_);
lean_dec(v_stx_674_);
lean_dec(v_mvarId_672_);
v___y_696_ = v___y_722_;
v___y_697_ = v___y_723_;
v___y_698_ = v___y_724_;
v___y_699_ = v___y_725_;
v___y_700_ = v___y_726_;
v___y_701_ = v___y_727_;
v___y_702_ = v___y_728_;
v___y_703_ = v___y_729_;
goto v___jp_695_;
}
}
else
{
uint8_t v_tag_744_; 
lean_dec_ref(v___f_694_);
lean_dec(v___y_691_);
lean_dec(v_mvarCounter_688_);
lean_dec(v_stx_674_);
lean_dec_ref(v_e_673_);
lean_dec(v_mvarId_672_);
v_tag_744_ = 1;
struct lean_results_1 _res = {v___y_730_, v_tag_744_};
return _res;
}
}
}
else
{
uint8_t v_tag_749_; 
lean_dec(v_mvarCounter_688_);
lean_dec_ref(v_config_676_);
lean_dec(v_stx_674_);
lean_dec_ref(v_e_673_);
lean_dec(v_mvarId_672_);
v_tag_749_ = 1;
struct lean_results_1 _res = {v___y_691_, v_tag_749_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabRewrite___boxed(lean_object* v_mvarId_750_, lean_object* v_e_751_, lean_object* v_stx_752_, lean_object* v_symm_753_, lean_object* v_config_754_, lean_object* v_a_755_, lean_object* v_a_756_, lean_object* v_a_757_, lean_object* v_a_758_, lean_object* v_a_759_, lean_object* v_a_760_, lean_object* v_a_761_, lean_object* v_a_762_, lean_object* v_a_763_){
_start:
{
uint8_t v_symm_boxed_764_; lean_object* v_res_765_; 
v_symm_boxed_764_ = lean_unbox(v_symm_753_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabRewrite(v_mvarId_750_, v_e_751_, v_stx_752_, v_symm_boxed_764_, v_config_754_, v_a_755_, v_a_756_, v_a_757_, v_a_758_, v_a_759_, v_a_760_, v_a_761_, v_a_762_);
v_res_765_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_765_, 0, _res.v0);
}
lean_dec(v_a_762_);
lean_dec_ref(v_a_761_);
lean_dec(v_a_760_);
lean_dec_ref(v_a_759_);
lean_dec(v_a_758_);
lean_dec_ref(v_a_757_);
lean_dec(v_a_756_);
lean_dec_ref(v_a_755_);
return v_res_765_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3(lean_object* v_00_u03b1_766_, lean_object* v_ref_767_, lean_object* v_msg_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_, lean_object* v___y_773_, lean_object* v___y_774_, lean_object* v___y_775_, lean_object* v___y_776_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3___redArg(v_ref_767_, v_msg_768_, v___y_769_, v___y_770_, v___y_771_, v___y_772_, v___y_773_, v___y_774_, v___y_775_, v___y_776_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3___boxed(lean_object* v_00_u03b1_780_, lean_object* v_ref_781_, lean_object* v_msg_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_){
_start:
{
lean_object* v_res_792_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3(v_00_u03b1_780_, v_ref_781_, v_msg_782_, v___y_783_, v___y_784_, v___y_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_, v___y_790_);
v_res_792_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_792_, 0, _res.v0);
}
lean_dec(v___y_790_);
lean_dec_ref(v___y_789_);
lean_dec(v___y_788_);
lean_dec_ref(v___y_787_);
lean_dec(v___y_786_);
lean_dec_ref(v___y_785_);
lean_dec(v___y_784_);
lean_dec_ref(v___y_783_);
lean_dec(v_ref_781_);
return v_res_792_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3_spec__4(lean_object* v_00_u03b1_793_, lean_object* v_msg_794_, lean_object* v___y_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_, lean_object* v___y_801_, lean_object* v___y_802_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3_spec__4___redArg(v_msg_794_, v___y_799_, v___y_800_, v___y_801_, v___y_802_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3_spec__4___boxed(lean_object* v_00_u03b1_806_, lean_object* v_msg_807_, lean_object* v___y_808_, lean_object* v___y_809_, lean_object* v___y_810_, lean_object* v___y_811_, lean_object* v___y_812_, lean_object* v___y_813_, lean_object* v___y_814_, lean_object* v___y_815_, lean_object* v___y_816_){
_start:
{
lean_object* v_res_817_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3_spec__4(v_00_u03b1_806_, v_msg_807_, v___y_808_, v___y_809_, v___y_810_, v___y_811_, v___y_812_, v___y_813_, v___y_814_, v___y_815_);
v_res_817_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_817_, 0, _res.v0);
}
lean_dec(v___y_815_);
lean_dec_ref(v___y_814_);
lean_dec(v___y_813_);
lean_dec_ref(v___y_812_);
lean_dec(v___y_811_);
lean_dec_ref(v___y_810_);
lean_dec(v___y_809_);
lean_dec_ref(v___y_808_);
return v_res_817_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__4(lean_object* v_00_u03b2_818_, lean_object* v_m_819_, lean_object* v_a_820_){
_start:
{
uint8_t v___x_821_; 
v___x_821_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__4___redArg(v_m_819_, v_a_820_);
return v___x_821_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__4___boxed(lean_object* v_00_u03b2_822_, lean_object* v_m_823_, lean_object* v_a_824_){
_start:
{
uint8_t v_res_825_; lean_object* v_r_826_; 
v_res_825_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__4(v_00_u03b2_822_, v_m_823_, v_a_824_);
lean_dec_ref(v_a_824_);
lean_dec_ref(v_m_823_);
v_r_826_ = lean_box(v_res_825_);
return v_r_826_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__5(lean_object* v_00_u03b2_827_, lean_object* v_m_828_, lean_object* v_a_829_, lean_object* v_b_830_){
_start:
{
lean_object* v___x_831_; 
v___x_831_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__5___redArg(v_m_828_, v_a_829_, v_b_830_);
return v___x_831_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6_spec__10(lean_object* v_mvarId_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_, lean_object* v___y_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_){
_start:
{
return l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6_spec__10___redArg(v_mvarId_832_, v___y_833_, v___y_839_);
}
}
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6_spec__10___boxed(lean_object* v_mvarId_845_, lean_object* v___y_846_, lean_object* v___y_847_, lean_object* v___y_848_, lean_object* v___y_849_, lean_object* v___y_850_, lean_object* v___y_851_, lean_object* v___y_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_){
_start:
{
lean_object* v_res_856_; 
{
struct lean_results_1 _res = l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6_spec__10(v_mvarId_845_, v___y_846_, v___y_847_, v___y_848_, v___y_849_, v___y_850_, v___y_851_, v___y_852_, v___y_853_, v___y_854_);
v_res_856_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_856_, 0, _res.v0);
}
lean_dec(v___y_854_);
lean_dec_ref(v___y_853_);
lean_dec(v___y_852_);
lean_dec_ref(v___y_851_);
lean_dec(v___y_850_);
lean_dec_ref(v___y_849_);
lean_dec(v___y_848_);
lean_dec_ref(v___y_847_);
lean_dec(v_mvarId_845_);
return v_res_856_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6_spec__11(lean_object* v_mvarId_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_, lean_object* v___y_866_){
_start:
{
return l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6_spec__11___redArg(v_mvarId_857_, v___y_858_, v___y_864_);
}
}
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6_spec__11___boxed(lean_object* v_mvarId_870_, lean_object* v___y_871_, lean_object* v___y_872_, lean_object* v___y_873_, lean_object* v___y_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_){
_start:
{
lean_object* v_res_881_; 
{
struct lean_results_1 _res = l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__6_spec__11(v_mvarId_870_, v___y_871_, v___y_872_, v___y_873_, v___y_874_, v___y_875_, v___y_876_, v___y_877_, v___y_878_, v___y_879_);
v_res_881_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_881_, 0, _res.v0);
}
lean_dec(v___y_879_);
lean_dec_ref(v___y_878_);
lean_dec(v___y_877_);
lean_dec_ref(v___y_876_);
lean_dec(v___y_875_);
lean_dec_ref(v___y_874_);
lean_dec(v___y_873_);
lean_dec_ref(v___y_872_);
lean_dec(v_mvarId_870_);
return v_res_881_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__4_spec__6(lean_object* v_00_u03b2_882_, lean_object* v_a_883_, lean_object* v_x_884_){
_start:
{
uint8_t v___x_885_; 
v___x_885_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__4_spec__6___redArg(v_a_883_, v_x_884_);
return v___x_885_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__4_spec__6___boxed(lean_object* v_00_u03b2_886_, lean_object* v_a_887_, lean_object* v_x_888_){
_start:
{
uint8_t v_res_889_; lean_object* v_r_890_; 
v_res_889_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__4_spec__6(v_00_u03b2_886_, v_a_887_, v_x_888_);
lean_dec(v_x_888_);
lean_dec_ref(v_a_887_);
v_r_890_ = lean_box(v_res_889_);
return v_r_890_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__5_spec__8(lean_object* v_00_u03b2_891_, lean_object* v_data_892_){
_start:
{
lean_object* v___x_893_; 
v___x_893_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__5_spec__8___redArg(v_data_892_);
return v___x_893_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__5_spec__8_spec__11(lean_object* v_00_u03b2_894_, lean_object* v_i_895_, lean_object* v_source_896_, lean_object* v_target_897_){
_start:
{
lean_object* v___x_898_; 
v___x_898_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__5_spec__8_spec__11___redArg(v_i_895_, v_source_896_, v_target_897_);
return v___x_898_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__5_spec__8_spec__11_spec__15(lean_object* v_00_u03b2_899_, lean_object* v_x_900_, lean_object* v_x_901_){
_start:
{
lean_object* v___x_902_; 
v___x_902_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00Lean_Elab_Tactic_elabRewrite_spec__2_spec__2_spec__5_spec__8_spec__11_spec__15___redArg(v_x_900_, v_x_901_);
return v___x_902_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_finishElabRewrite_spec__1___redArg(lean_object* v_mvarId_903_, lean_object* v_x_904_, lean_object* v___y_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_){
_start:
{
lean_object* v___y_910_; uint8_t v___y_911_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_903_, v_x_904_, v___y_905_, v___y_906_, v___y_907_, v___y_908_);
v___y_910_ = _res.v0;
v___y_911_ = _res.v1;
}
if (v___y_911_ == 0)
{
uint8_t v_tag_912_; 
v_tag_912_ = 0;
struct lean_results_1 _res = {v___y_910_, v_tag_912_};
return _res;
}
else
{
uint8_t v_tag_913_; 
v_tag_913_ = 1;
struct lean_results_1 _res = {v___y_910_, v_tag_913_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_finishElabRewrite_spec__1___redArg___boxed(lean_object* v_mvarId_914_, lean_object* v_x_915_, lean_object* v___y_916_, lean_object* v___y_917_, lean_object* v___y_918_, lean_object* v___y_919_, lean_object* v___y_920_){
_start:
{
lean_object* v_res_921_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_finishElabRewrite_spec__1___redArg(v_mvarId_914_, v_x_915_, v___y_916_, v___y_917_, v___y_918_, v___y_919_);
v_res_921_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_921_, 0, _res.v0);
}
lean_dec(v___y_919_);
lean_dec_ref(v___y_918_);
lean_dec(v___y_917_);
lean_dec_ref(v___y_916_);
return v_res_921_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_finishElabRewrite_spec__1(lean_object* v_00_u03b1_922_, lean_object* v_mvarId_923_, lean_object* v_x_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_finishElabRewrite_spec__1___redArg(v_mvarId_923_, v_x_924_, v___y_925_, v___y_926_, v___y_927_, v___y_928_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_finishElabRewrite_spec__1___boxed(lean_object* v_00_u03b1_932_, lean_object* v_mvarId_933_, lean_object* v_x_934_, lean_object* v___y_935_, lean_object* v___y_936_, lean_object* v___y_937_, lean_object* v___y_938_, lean_object* v___y_939_){
_start:
{
lean_object* v_res_940_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_finishElabRewrite_spec__1(v_00_u03b1_932_, v_mvarId_933_, v_x_934_, v___y_935_, v___y_936_, v___y_937_, v___y_938_);
v_res_940_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_940_, 0, _res.v0);
}
lean_dec(v___y_938_);
lean_dec_ref(v___y_937_);
lean_dec(v___y_936_);
lean_dec_ref(v___y_935_);
return v_res_940_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_Elab_Tactic_finishElabRewrite_spec__3___lam__0(lean_object* v_head_941_, lean_object* v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v___y_945_){
_start:
{
lean_object* v___y_947_; uint8_t v___y_948_; 
lean_inc(v_head_941_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_head_941_, v___y_942_, v___y_943_, v___y_944_, v___y_945_);
v___y_947_ = _res.v0;
v___y_948_ = _res.v1;
}
if (v___y_948_ == 0)
{
lean_object* v___y_949_; uint8_t v___y_950_; 
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___y_947_, v___y_942_, v___y_943_, v___y_944_, v___y_945_);
v___y_949_ = _res.v0;
v___y_950_ = _res.v1;
}
if (v___y_950_ == 0)
{
uint8_t v___x_951_; 
v___x_951_ = lean_unbox(v___y_949_);
lean_dec(v___y_949_);
if (v___x_951_ == 0)
{
lean_object* v___x_952_; uint8_t v_tag_953_; 
lean_dec(v_head_941_);
v___x_952_ = lean_box(0);
v_tag_953_ = 0;
struct lean_results_1 _res = {v___x_952_, v_tag_953_};
return _res;
}
else
{
uint8_t v___x_954_; 
v___x_954_ = 2;
return l_Lean_MVarId_setKind___redArg(v_head_941_, v___x_954_, v___y_943_);
}
}
else
{
uint8_t v_tag_957_; 
lean_dec(v_head_941_);
v_tag_957_ = 1;
struct lean_results_1 _res = {v___y_949_, v_tag_957_};
return _res;
}
}
else
{
uint8_t v_tag_958_; 
lean_dec(v_head_941_);
v_tag_958_ = 1;
struct lean_results_1 _res = {v___y_947_, v_tag_958_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Elab_Tactic_finishElabRewrite_spec__3___lam__0___boxed(lean_object* v_head_959_, lean_object* v___y_960_, lean_object* v___y_961_, lean_object* v___y_962_, lean_object* v___y_963_, lean_object* v___y_964_){
_start:
{
lean_object* v_res_965_; 
{
struct lean_results_1 _res = l_List_forM___at___00Lean_Elab_Tactic_finishElabRewrite_spec__3___lam__0(v_head_959_, v___y_960_, v___y_961_, v___y_962_, v___y_963_);
v_res_965_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_965_, 0, _res.v0);
}
lean_dec(v___y_963_);
lean_dec_ref(v___y_962_);
lean_dec(v___y_961_);
lean_dec_ref(v___y_960_);
return v_res_965_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_Elab_Tactic_finishElabRewrite_spec__3(lean_object* v_as_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_){
_start:
{
if (!lean_is_scalar(v_as_966_))
{
lean_object* v_head_974_; lean_object* v_tail_975_; lean_object* v___f_976_; lean_object* v___y_977_; uint8_t v___y_978_; 
v_head_974_ = lean_ctor_get(v_as_966_, 0);
lean_inc_n(v_head_974_, 2);
v_tail_975_ = lean_ctor_get(v_as_966_, 1);
lean_inc(v_tail_975_);
lean_dec_ref_known(v_as_966_, 2);
v___f_976_ = lean_alloc_closure((void*)(l_List_forM___at___00Lean_Elab_Tactic_finishElabRewrite_spec__3___lam__0___boxed), 6, 1);
lean_closure_set(v___f_976_, 0, v_head_974_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_finishElabRewrite_spec__1___redArg(v_head_974_, v___f_976_, v___y_967_, v___y_968_, v___y_969_, v___y_970_);
v___y_977_ = _res.v0;
v___y_978_ = _res.v1;
}
if (v___y_978_ == 0)
{
lean_dec(v___y_977_);
v_as_966_ = v_tail_975_;
goto _start;
}
else
{
lean_dec(v_tail_975_);
struct lean_results_1 _res = {v___y_977_, v___y_978_};
return _res;
}
}
else
{
lean_object* v___x_972_; uint8_t v_tag_973_; 
v___x_972_ = lean_box(0);
v_tag_973_ = 0;
struct lean_results_1 _res = {v___x_972_, v_tag_973_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Elab_Tactic_finishElabRewrite_spec__3___boxed(lean_object* v_as_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_){
_start:
{
lean_object* v_res_987_; 
{
struct lean_results_1 _res = l_List_forM___at___00Lean_Elab_Tactic_finishElabRewrite_spec__3(v_as_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_);
v_res_987_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_987_, 0, _res.v0);
}
lean_dec(v___y_985_);
lean_dec_ref(v___y_984_);
lean_dec(v___y_983_);
lean_dec_ref(v___y_982_);
return v_res_987_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0_spec__2_spec__5___redArg(lean_object* v_keys_988_, lean_object* v_k_989_, uint8_t v_miss_990_, size_t v_i_991_){
_start:
{
size_t v___x_992_; uint8_t v___x_993_; 
v___x_992_ = lean_array_size(v_keys_988_);
v___x_993_ = lean_usize_dec_lt(v_i_991_, v___x_992_);
if (v___x_993_ == 0)
{
return v_miss_990_;
}
else
{
lean_object* v_key_994_; uint8_t v___x_995_; 
v_key_994_ = lean_array_uget_borrowed(v_keys_988_, v_i_991_);
v___x_995_ = l_Lean_instBEqMVarId_beq(v_k_989_, v_key_994_);
if (v___x_995_ == 0)
{
size_t v___x_996_; size_t v___x_997_; 
v___x_996_ = ((size_t)1ULL);
v___x_997_ = lean_usize_add(v_i_991_, v___x_996_);
v_i_991_ = v___x_997_;
goto _start;
}
else
{
return v___x_995_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0_spec__2_spec__5___redArg___boxed(lean_object* v_keys_999_, lean_object* v_k_1000_, lean_object* v_miss_1001_, lean_object* v_i_1002_){
_start:
{
uint8_t v_miss_boxed_1003_; size_t v_i_boxed_1004_; uint8_t v_res_1005_; lean_object* v_r_1006_; 
v_miss_boxed_1003_ = lean_unbox(v_miss_1001_);
v_i_boxed_1004_ = lean_unbox_usize(v_i_1002_);
lean_dec(v_i_1002_);
v_res_1005_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0_spec__2_spec__5___redArg(v_keys_999_, v_k_1000_, v_miss_boxed_1003_, v_i_boxed_1004_);
lean_dec(v_k_1000_);
lean_dec_ref(v_keys_999_);
v_r_1006_ = lean_box(v_res_1005_);
return v_r_1006_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0_spec__2___redArg(lean_object* v_x_1007_, size_t v_x_1008_, lean_object* v_x_1009_){
_start:
{
if (lean_ptr_tag(v_x_1007_) == 0)
{
lean_object* v_es_1010_; lean_object* v___x_1011_; size_t v___x_1012_; size_t v___x_1013_; lean_object* v_j_1014_; lean_object* v___x_1015_; 
v_es_1010_ = lean_ctor_get(v_x_1007_, 0);
v___x_1011_ = lean_box(2);
v___x_1012_ = ((size_t)31ULL);
v___x_1013_ = lean_usize_land(v_x_1008_, v___x_1012_);
v_j_1014_ = lean_usize_to_nat(v___x_1013_);
v___x_1015_ = lean_array_get_borrowed(v___x_1011_, v_es_1010_, v_j_1014_);
lean_dec(v_j_1014_);
switch(lean_obj_tag(v___x_1015_))
{
case 0:
{
lean_object* v_key_1016_; uint8_t v___x_1017_; 
v_key_1016_ = lean_ctor_get(v___x_1015_, 0);
v___x_1017_ = l_Lean_instBEqMVarId_beq(v_x_1009_, v_key_1016_);
return v___x_1017_;
}
case 1:
{
lean_object* v_node_1018_; size_t v___x_1019_; size_t v___x_1020_; 
v_node_1018_ = lean_ctor_get(v___x_1015_, 0);
v___x_1019_ = ((size_t)5ULL);
v___x_1020_ = lean_usize_shift_right(v_x_1008_, v___x_1019_);
v_x_1007_ = v_node_1018_;
v_x_1008_ = v___x_1020_;
goto _start;
}
case 2:
{
uint8_t v___x_1022_; 
v___x_1022_ = 0;
return v___x_1022_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1023_; uint8_t v___x_1024_; size_t v_i_1025_; uint8_t v___x_1026_; 
v_ks_1023_ = lean_ctor_get(v_x_1007_, 0);
v___x_1024_ = 0;
v_i_1025_ = ((size_t)0ULL);
v___x_1026_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0_spec__2_spec__5___redArg(v_ks_1023_, v_x_1009_, v___x_1024_, v_i_1025_);
return v___x_1026_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_x_1027_, lean_object* v_x_1028_, lean_object* v_x_1029_){
_start:
{
size_t v_x_1527__boxed_1030_; uint8_t v_res_1031_; lean_object* v_r_1032_; 
v_x_1527__boxed_1030_ = lean_unbox_usize(v_x_1028_);
lean_dec(v_x_1028_);
v_res_1031_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0_spec__2___redArg(v_x_1027_, v_x_1527__boxed_1030_, v_x_1029_);
lean_dec(v_x_1029_);
lean_dec_ref(v_x_1027_);
v_r_1032_ = lean_box(v_res_1031_);
return v_r_1032_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0___redArg(lean_object* v_x_1033_, lean_object* v_x_1034_){
_start:
{
uint64_t v___x_1035_; size_t v___x_1036_; uint8_t v___x_1037_; 
v___x_1035_ = l_Lean_instHashableMVarId_hash(v_x_1034_);
v___x_1036_ = lean_uint64_to_usize(v___x_1035_);
v___x_1037_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0_spec__2___redArg(v_x_1033_, v___x_1036_, v_x_1034_);
return v___x_1037_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0___redArg___boxed(lean_object* v_x_1038_, lean_object* v_x_1039_){
_start:
{
uint8_t v_res_1040_; lean_object* v_r_1041_; 
v_res_1040_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0___redArg(v_x_1038_, v_x_1039_);
lean_dec(v_x_1039_);
lean_dec_ref(v_x_1038_);
v_r_1041_ = lean_box(v_res_1040_);
return v_r_1041_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0___redArg(lean_object* v_mvarId_1042_, lean_object* v___y_1043_){
_start:
{
lean_object* v___x_1045_; lean_object* v_mctx_1046_; lean_object* v_eAssignment_1047_; uint8_t v___x_1048_; uint8_t v_tag_1049_; lean_object* v___x_1050_; 
v___x_1045_ = lean_st_ref_get(v___y_1043_);
v_mctx_1046_ = lean_ctor_get(v___x_1045_, 0);
lean_inc_ref(v_mctx_1046_);
lean_dec(v___x_1045_);
v_eAssignment_1047_ = lean_ctor_get(v_mctx_1046_, 8);
lean_inc_ref(v_eAssignment_1047_);
lean_dec_ref(v_mctx_1046_);
v___x_1048_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0___redArg(v_eAssignment_1047_, v_mvarId_1042_);
lean_dec_ref(v_eAssignment_1047_);
v_tag_1049_ = 0;
v___x_1050_ = lean_box(v___x_1048_);
struct lean_results_1 _res = {v___x_1050_, v_tag_1049_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0___redArg___boxed(lean_object* v_mvarId_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_){
_start:
{
lean_object* v_res_1054_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0___redArg(v_mvarId_1051_, v___y_1052_);
v_res_1054_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1054_, 0, _res.v0);
}
lean_dec(v___y_1052_);
lean_dec(v_mvarId_1051_);
return v_res_1054_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_filterAuxM___at___00Lean_Elab_Tactic_finishElabRewrite_spec__2(lean_object* v_x_1055_, lean_object* v_x_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_){
_start:
{
if (!lean_is_scalar(v_x_1055_))
{
lean_object* v_head_1063_; lean_object* v_tail_1064_; lean_object* v___x_1066_; uint8_t v_isShared_1067_; uint8_t v_isSharedCheck_1078_; 
v_head_1063_ = lean_ctor_get(v_x_1055_, 0);
v_tail_1064_ = lean_ctor_get(v_x_1055_, 1);
v_isSharedCheck_1078_ = !lean_is_exclusive(v_x_1055_);
if (v_isSharedCheck_1078_ == 0)
{
v___x_1066_ = v_x_1055_;
v_isShared_1067_ = v_isSharedCheck_1078_;
goto v_resetjp_1065_;
}
else
{
lean_inc(v_tail_1064_);
lean_inc(v_head_1063_);
lean_dec(v_x_1055_);
v___x_1066_ = lean_box(0);
v_isShared_1067_ = v_isSharedCheck_1078_;
goto v_resetjp_1065_;
}
v_resetjp_1065_:
{
lean_object* v___y_1068_; uint8_t v___y_1069_; uint8_t v___x_1070_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0___redArg(v_head_1063_, v___y_1058_);
v___y_1068_ = _res.v0;
v___y_1069_ = _res.v1;
}
v___x_1070_ = lean_unbox(v___y_1068_);
lean_dec(v___y_1068_);
if (v___x_1070_ == 0)
{
lean_object* v___x_1072_; 
if (v_isShared_1067_ == 0)
{
lean_ctor_set(v___x_1066_, 1, v_x_1056_);
v___x_1072_ = v___x_1066_;
goto v_reusejp_1071_;
}
else
{
lean_object* v_reuseFailAlloc_1075_; 
v_reuseFailAlloc_1075_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1075_, 0, v_head_1063_);
lean_ctor_set(v_reuseFailAlloc_1075_, 1, v_x_1056_);
v___x_1072_ = v_reuseFailAlloc_1075_;
goto v_reusejp_1071_;
}
v_reusejp_1071_:
{
v_x_1055_ = v_tail_1064_;
v_x_1056_ = v___x_1072_;
goto _start;
}
}
else
{
lean_del_object(v___x_1066_);
lean_dec(v_head_1063_);
v_x_1055_ = v_tail_1064_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1062_; 
v_tag_1062_ = 0;
struct lean_results_1 _res = {v_x_1056_, v_tag_1062_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Lean_Elab_Tactic_finishElabRewrite_spec__2___boxed(lean_object* v_x_1079_, lean_object* v_x_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_){
_start:
{
lean_object* v_res_1086_; 
{
struct lean_results_1 _res = l_List_filterAuxM___at___00Lean_Elab_Tactic_finishElabRewrite_spec__2(v_x_1079_, v_x_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_);
v_res_1086_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1086_, 0, _res.v0);
}
lean_dec(v___y_1084_);
lean_dec_ref(v___y_1083_);
lean_dec(v___y_1082_);
lean_dec_ref(v___y_1081_);
return v_res_1086_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_finishElabRewrite(lean_object* v_r_1087_, lean_object* v_a_1088_, lean_object* v_a_1089_, lean_object* v_a_1090_, lean_object* v_a_1091_){
_start:
{
lean_object* v_eNew_1093_; lean_object* v_eqProof_1094_; lean_object* v_mvarIds_1095_; lean_object* v___x_1097_; uint8_t v_isShared_1098_; uint8_t v_isSharedCheck_1111_; 
v_eNew_1093_ = lean_ctor_get(v_r_1087_, 0);
v_eqProof_1094_ = lean_ctor_get(v_r_1087_, 1);
v_mvarIds_1095_ = lean_ctor_get(v_r_1087_, 2);
v_isSharedCheck_1111_ = !lean_is_exclusive(v_r_1087_);
if (v_isSharedCheck_1111_ == 0)
{
v___x_1097_ = v_r_1087_;
v_isShared_1098_ = v_isSharedCheck_1111_;
goto v_resetjp_1096_;
}
else
{
lean_inc(v_mvarIds_1095_);
lean_inc(v_eqProof_1094_);
lean_inc(v_eNew_1093_);
lean_dec(v_r_1087_);
v___x_1097_ = lean_box(0);
v_isShared_1098_ = v_isSharedCheck_1111_;
goto v_resetjp_1096_;
}
v_resetjp_1096_:
{
lean_object* v___x_1099_; lean_object* v___y_1100_; uint8_t v___y_1101_; 
v___x_1099_ = lean_box(0);
{
struct lean_results_1 _res = l_List_filterAuxM___at___00Lean_Elab_Tactic_finishElabRewrite_spec__2(v_mvarIds_1095_, v___x_1099_, v_a_1088_, v_a_1089_, v_a_1090_, v_a_1091_);
v___y_1100_ = _res.v0;
v___y_1101_ = _res.v1;
}
if (v___y_1101_ == 0)
{
lean_object* v___x_1102_; lean_object* v___y_1103_; uint8_t v___y_1104_; 
v___x_1102_ = l_List_reverse___redArg(v___y_1100_);
lean_inc(v___x_1102_);
{
struct lean_results_1 _res = l_List_forM___at___00Lean_Elab_Tactic_finishElabRewrite_spec__3(v___x_1102_, v_a_1088_, v_a_1089_, v_a_1090_, v_a_1091_);
v___y_1103_ = _res.v0;
v___y_1104_ = _res.v1;
}
if (v___y_1104_ == 0)
{
lean_object* v___x_1106_; 
lean_dec(v___y_1103_);
if (v_isShared_1098_ == 0)
{
lean_ctor_set(v___x_1097_, 2, v___x_1102_);
v___x_1106_ = v___x_1097_;
goto v_reusejp_1105_;
}
else
{
lean_object* v_reuseFailAlloc_1108_; 
v_reuseFailAlloc_1108_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1108_, 0, v_eNew_1093_);
lean_ctor_set(v_reuseFailAlloc_1108_, 1, v_eqProof_1094_);
lean_ctor_set(v_reuseFailAlloc_1108_, 2, v___x_1102_);
v___x_1106_ = v_reuseFailAlloc_1108_;
goto v_reusejp_1105_;
}
v_reusejp_1105_:
{
uint8_t v_tag_1107_; 
v_tag_1107_ = 0;
struct lean_results_1 _res = {v___x_1106_, v_tag_1107_};
return _res;
}
}
else
{
uint8_t v_tag_1109_; 
lean_dec(v___x_1102_);
lean_del_object(v___x_1097_);
lean_dec_ref(v_eqProof_1094_);
lean_dec_ref(v_eNew_1093_);
v_tag_1109_ = 1;
struct lean_results_1 _res = {v___y_1103_, v_tag_1109_};
return _res;
}
}
else
{
uint8_t v_tag_1110_; 
lean_del_object(v___x_1097_);
lean_dec_ref(v_eqProof_1094_);
lean_dec_ref(v_eNew_1093_);
v_tag_1110_ = 1;
struct lean_results_1 _res = {v___y_1100_, v_tag_1110_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_finishElabRewrite___boxed(lean_object* v_r_1112_, lean_object* v_a_1113_, lean_object* v_a_1114_, lean_object* v_a_1115_, lean_object* v_a_1116_, lean_object* v_a_1117_){
_start:
{
lean_object* v_res_1118_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_finishElabRewrite(v_r_1112_, v_a_1113_, v_a_1114_, v_a_1115_, v_a_1116_);
v_res_1118_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1118_, 0, _res.v0);
}
lean_dec(v_a_1116_);
lean_dec_ref(v_a_1115_);
lean_dec(v_a_1114_);
lean_dec_ref(v_a_1113_);
return v_res_1118_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0(lean_object* v_mvarId_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_){
_start:
{
return l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0___redArg(v_mvarId_1119_, v___y_1121_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0___boxed(lean_object* v_mvarId_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_){
_start:
{
lean_object* v_res_1133_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0(v_mvarId_1127_, v___y_1128_, v___y_1129_, v___y_1130_, v___y_1131_);
v_res_1133_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1133_, 0, _res.v0);
}
lean_dec(v___y_1131_);
lean_dec_ref(v___y_1130_);
lean_dec(v___y_1129_);
lean_dec_ref(v___y_1128_);
lean_dec(v_mvarId_1127_);
return v_res_1133_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0(lean_object* v_00_u03b2_1134_, lean_object* v_x_1135_, lean_object* v_x_1136_){
_start:
{
uint8_t v___x_1137_; 
v___x_1137_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0___redArg(v_x_1135_, v_x_1136_);
return v___x_1137_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1138_, lean_object* v_x_1139_, lean_object* v_x_1140_){
_start:
{
uint8_t v_res_1141_; lean_object* v_r_1142_; 
v_res_1141_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0(v_00_u03b2_1138_, v_x_1139_, v_x_1140_);
lean_dec(v_x_1140_);
lean_dec_ref(v_x_1139_);
v_r_1142_ = lean_box(v_res_1141_);
return v_r_1142_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1143_, lean_object* v_x_1144_, size_t v_x_1145_, lean_object* v_x_1146_){
_start:
{
uint8_t v___x_1147_; 
v___x_1147_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0_spec__2___redArg(v_x_1144_, v_x_1145_, v_x_1146_);
return v___x_1147_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1148_, lean_object* v_x_1149_, lean_object* v_x_1150_, lean_object* v_x_1151_){
_start:
{
size_t v_x_1728__boxed_1152_; uint8_t v_res_1153_; lean_object* v_r_1154_; 
v_x_1728__boxed_1152_ = lean_unbox_usize(v_x_1150_);
lean_dec(v_x_1150_);
v_res_1153_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0_spec__2(v_00_u03b2_1148_, v_x_1149_, v_x_1728__boxed_1152_, v_x_1151_);
lean_dec(v_x_1151_);
lean_dec_ref(v_x_1149_);
v_r_1154_ = lean_box(v_res_1153_);
return v_r_1154_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0_spec__2_spec__5(lean_object* v_00_u03b2_1155_, lean_object* v_keys_1156_, lean_object* v_vals_1157_, lean_object* v_heq_1158_, lean_object* v_k_1159_, uint8_t v_miss_1160_, size_t v_i_1161_){
_start:
{
uint8_t v___x_1162_; 
v___x_1162_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0_spec__2_spec__5___redArg(v_keys_1156_, v_k_1159_, v_miss_1160_, v_i_1161_);
return v___x_1162_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0_spec__2_spec__5___boxed(lean_object* v_00_u03b2_1163_, lean_object* v_keys_1164_, lean_object* v_vals_1165_, lean_object* v_heq_1166_, lean_object* v_k_1167_, lean_object* v_miss_1168_, lean_object* v_i_1169_){
_start:
{
uint8_t v_miss_boxed_1170_; size_t v_i_boxed_1171_; uint8_t v_res_1172_; lean_object* v_r_1173_; 
v_miss_boxed_1170_ = lean_unbox(v_miss_1168_);
v_i_boxed_1171_ = lean_unbox_usize(v_i_1169_);
lean_dec(v_i_1169_);
v_res_1172_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_finishElabRewrite_spec__0_spec__0_spec__2_spec__5(v_00_u03b2_1163_, v_keys_1164_, v_vals_1165_, v_heq_1166_, v_k_1167_, v_miss_boxed_1170_, v_i_boxed_1171_);
lean_dec(v_k_1167_);
lean_dec_ref(v_vals_1165_);
lean_dec_ref(v_keys_1164_);
v_r_1173_ = lean_box(v_res_1172_);
return v_r_1173_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_rewriteTarget___lam__0(lean_object* v_stx_1174_, uint8_t v_symm_1175_, lean_object* v_config_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_){
_start:
{
lean_object* v___y_1186_; uint8_t v___y_1187_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_1178_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_);
v___y_1186_ = _res.v0;
v___y_1187_ = _res.v1;
}
if (v___y_1187_ == 0)
{
lean_object* v___y_1188_; uint8_t v___y_1189_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainTarget(v___y_1177_, v___y_1178_, v___y_1179_, v___y_1180_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_);
v___y_1188_ = _res.v0;
v___y_1189_ = _res.v1;
}
if (v___y_1189_ == 0)
{
return l_Lean_Elab_Tactic_elabRewrite(v___y_1186_, v___y_1188_, v_stx_1174_, v_symm_1175_, v_config_1176_, v___y_1177_, v___y_1178_, v___y_1179_, v___y_1180_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_);
}
else
{
uint8_t v_tag_1192_; 
lean_dec(v___y_1186_);
lean_dec_ref(v_config_1176_);
lean_dec(v_stx_1174_);
v_tag_1192_ = 1;
struct lean_results_1 _res = {v___y_1188_, v_tag_1192_};
return _res;
}
}
else
{
uint8_t v_tag_1193_; 
lean_dec_ref(v_config_1176_);
lean_dec(v_stx_1174_);
v_tag_1193_ = 1;
struct lean_results_1 _res = {v___y_1186_, v_tag_1193_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_rewriteTarget___lam__0___boxed(lean_object* v_stx_1194_, lean_object* v_symm_1195_, lean_object* v_config_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_){
_start:
{
uint8_t v_symm_boxed_1206_; lean_object* v_res_1207_; 
v_symm_boxed_1206_ = lean_unbox(v_symm_1195_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_rewriteTarget___lam__0(v_stx_1194_, v_symm_boxed_1206_, v_config_1196_, v___y_1197_, v___y_1198_, v___y_1199_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_);
v_res_1207_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1207_, 0, _res.v0);
}
lean_dec(v___y_1204_);
lean_dec_ref(v___y_1203_);
lean_dec(v___y_1202_);
lean_dec_ref(v___y_1201_);
lean_dec(v___y_1200_);
lean_dec_ref(v___y_1199_);
lean_dec(v___y_1198_);
lean_dec_ref(v___y_1197_);
return v_res_1207_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_rewriteTarget(lean_object* v_stx_1208_, uint8_t v_symm_1209_, lean_object* v_config_1210_, lean_object* v_a_1211_, lean_object* v_a_1212_, lean_object* v_a_1213_, lean_object* v_a_1214_, lean_object* v_a_1215_, lean_object* v_a_1216_, lean_object* v_a_1217_, lean_object* v_a_1218_){
_start:
{
lean_object* v___x_1220_; lean_object* v___f_1221_; uint8_t v___x_1222_; lean_object* v___x_1223_; lean_object* v___y_1224_; uint8_t v___y_1225_; 
v___x_1220_ = lean_box(v_symm_1209_);
v___f_1221_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_rewriteTarget___lam__0___boxed), 12, 3);
lean_closure_set(v___f_1221_, 0, v_stx_1208_);
lean_closure_set(v___f_1221_, 1, v___x_1220_);
lean_closure_set(v___f_1221_, 2, v_config_1210_);
v___x_1222_ = 1;
lean_inc(v_a_1212_);
lean_inc_ref(v_a_1211_);
v___x_1223_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_withMainContext___boxed), 11, 4);
lean_closure_set(v___x_1223_, 0, lean_box(0));
lean_closure_set(v___x_1223_, 1, v___f_1221_);
lean_closure_set(v___x_1223_, 2, v_a_1211_);
lean_closure_set(v___x_1223_, 3, v_a_1212_);
{
struct lean_results_1 _res = l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_box(0), v___x_1223_, v___x_1222_, v_a_1213_, v_a_1214_, v_a_1215_, v_a_1216_, v_a_1217_, v_a_1218_);
v___y_1224_ = _res.v0;
v___y_1225_ = _res.v1;
}
if (v___y_1225_ == 0)
{
lean_object* v___y_1226_; uint8_t v___y_1227_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_finishElabRewrite(v___y_1224_, v_a_1215_, v_a_1216_, v_a_1217_, v_a_1218_);
v___y_1226_ = _res.v0;
v___y_1227_ = _res.v1;
}
if (v___y_1227_ == 0)
{
lean_object* v___y_1228_; uint8_t v___y_1229_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v_a_1212_, v_a_1215_, v_a_1216_, v_a_1217_, v_a_1218_);
v___y_1228_ = _res.v0;
v___y_1229_ = _res.v1;
}
if (v___y_1229_ == 0)
{
lean_object* v_eNew_1230_; lean_object* v_eqProof_1231_; lean_object* v_mvarIds_1232_; lean_object* v___y_1233_; uint8_t v___y_1234_; 
v_eNew_1230_ = lean_ctor_get(v___y_1226_, 0);
lean_inc_ref(v_eNew_1230_);
v_eqProof_1231_ = lean_ctor_get(v___y_1226_, 1);
lean_inc_ref(v_eqProof_1231_);
v_mvarIds_1232_ = lean_ctor_get(v___y_1226_, 2);
lean_inc(v_mvarIds_1232_);
lean_dec(v___y_1226_);
{
struct lean_results_1 _res = l_Lean_MVarId_replaceTargetEq(v___y_1228_, v_eNew_1230_, v_eqProof_1231_, v_a_1215_, v_a_1216_, v_a_1217_, v_a_1218_);
v___y_1233_ = _res.v0;
v___y_1234_ = _res.v1;
}
if (v___y_1234_ == 0)
{
lean_object* v___x_1235_; 
v___x_1235_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1235_, 0, v___y_1233_);
lean_ctor_set(v___x_1235_, 1, v_mvarIds_1232_);
return l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_1235_, v_a_1212_, v_a_1215_, v_a_1216_, v_a_1217_, v_a_1218_);
}
else
{
uint8_t v_tag_1238_; 
lean_dec(v_mvarIds_1232_);
v_tag_1238_ = 1;
struct lean_results_1 _res = {v___y_1233_, v_tag_1238_};
return _res;
}
}
else
{
uint8_t v_tag_1239_; 
lean_dec(v___y_1226_);
v_tag_1239_ = 1;
struct lean_results_1 _res = {v___y_1228_, v_tag_1239_};
return _res;
}
}
else
{
uint8_t v_tag_1240_; 
v_tag_1240_ = 1;
struct lean_results_1 _res = {v___y_1226_, v_tag_1240_};
return _res;
}
}
else
{
uint8_t v_tag_1241_; 
v_tag_1241_ = 1;
struct lean_results_1 _res = {v___y_1224_, v_tag_1241_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_rewriteTarget___boxed(lean_object* v_stx_1242_, lean_object* v_symm_1243_, lean_object* v_config_1244_, lean_object* v_a_1245_, lean_object* v_a_1246_, lean_object* v_a_1247_, lean_object* v_a_1248_, lean_object* v_a_1249_, lean_object* v_a_1250_, lean_object* v_a_1251_, lean_object* v_a_1252_, lean_object* v_a_1253_){
_start:
{
uint8_t v_symm_boxed_1254_; lean_object* v_res_1255_; 
v_symm_boxed_1254_ = lean_unbox(v_symm_1243_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_rewriteTarget(v_stx_1242_, v_symm_boxed_1254_, v_config_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_, v_a_1250_, v_a_1251_, v_a_1252_);
v_res_1255_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1255_, 0, _res.v0);
}
lean_dec(v_a_1252_);
lean_dec_ref(v_a_1251_);
lean_dec(v_a_1250_);
lean_dec_ref(v_a_1249_);
lean_dec(v_a_1248_);
lean_dec_ref(v_a_1247_);
lean_dec(v_a_1246_);
lean_dec_ref(v_a_1245_);
return v_res_1255_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_rewriteLocalDeclCore___lam__0(lean_object* v_fvarId_1256_, lean_object* v_stx_1257_, uint8_t v_symm_1258_, lean_object* v_config_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_){
_start:
{
lean_object* v___y_1269_; uint8_t v___y_1270_; 
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_fvarId_1256_, v___y_1264_, v___y_1266_, v___y_1267_);
v___y_1269_ = _res.v0;
v___y_1270_ = _res.v1;
}
if (v___y_1270_ == 0)
{
lean_object* v___y_1271_; uint8_t v___y_1272_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_1261_, v___y_1264_, v___y_1265_, v___y_1266_, v___y_1267_);
v___y_1271_ = _res.v0;
v___y_1272_ = _res.v1;
}
if (v___y_1272_ == 0)
{
lean_object* v___x_1273_; 
v___x_1273_ = l_Lean_LocalDecl_type(v___y_1269_);
lean_dec(v___y_1269_);
return l_Lean_Elab_Tactic_elabRewrite(v___y_1271_, v___x_1273_, v_stx_1257_, v_symm_1258_, v_config_1259_, v___y_1260_, v___y_1261_, v___y_1262_, v___y_1263_, v___y_1264_, v___y_1265_, v___y_1266_, v___y_1267_);
}
else
{
uint8_t v_tag_1276_; 
lean_dec(v___y_1269_);
lean_dec_ref(v_config_1259_);
lean_dec(v_stx_1257_);
v_tag_1276_ = 1;
struct lean_results_1 _res = {v___y_1271_, v_tag_1276_};
return _res;
}
}
else
{
uint8_t v_tag_1277_; 
lean_dec_ref(v_config_1259_);
lean_dec(v_stx_1257_);
v_tag_1277_ = 1;
struct lean_results_1 _res = {v___y_1269_, v_tag_1277_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_rewriteLocalDeclCore___lam__0___boxed(lean_object* v_fvarId_1278_, lean_object* v_stx_1279_, lean_object* v_symm_1280_, lean_object* v_config_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_, lean_object* v___y_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_){
_start:
{
uint8_t v_symm_boxed_1291_; lean_object* v_res_1292_; 
v_symm_boxed_1291_ = lean_unbox(v_symm_1280_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_rewriteLocalDeclCore___lam__0(v_fvarId_1278_, v_stx_1279_, v_symm_boxed_1291_, v_config_1281_, v___y_1282_, v___y_1283_, v___y_1284_, v___y_1285_, v___y_1286_, v___y_1287_, v___y_1288_, v___y_1289_);
v_res_1292_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1292_, 0, _res.v0);
}
lean_dec(v___y_1289_);
lean_dec_ref(v___y_1288_);
lean_dec(v___y_1287_);
lean_dec_ref(v___y_1286_);
lean_dec(v___y_1285_);
lean_dec_ref(v___y_1284_);
lean_dec(v___y_1283_);
lean_dec_ref(v___y_1282_);
return v_res_1292_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_rewriteLocalDeclCore___lam__1(lean_object* v_eqProof_1293_, lean_object* v___x_1294_, lean_object* v_eNew_1295_, lean_object* v_a_1296_, lean_object* v_fvarId_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_){
_start:
{
lean_object* v___y_1303_; uint8_t v___y_1304_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqMP(v_eqProof_1293_, v___x_1294_, v___y_1298_, v___y_1299_, v___y_1300_, v___y_1301_);
v___y_1303_ = _res.v0;
v___y_1304_ = _res.v1;
}
if (v___y_1304_ == 0)
{
lean_object* v___x_1305_; lean_object* v___x_1306_; 
v___x_1305_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1305_, 0, v_eNew_1295_);
v___x_1306_ = lean_box(0);
return l_Lean_MVarId_replace(v_a_1296_, v_fvarId_1297_, v___y_1303_, v___x_1305_, v___x_1306_, v___y_1298_, v___y_1299_, v___y_1300_, v___y_1301_);
}
else
{
uint8_t v_tag_1309_; 
lean_dec(v_fvarId_1297_);
lean_dec(v_a_1296_);
lean_dec_ref(v_eNew_1295_);
v_tag_1309_ = 1;
struct lean_results_1 _res = {v___y_1303_, v_tag_1309_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_rewriteLocalDeclCore___lam__1___boxed(lean_object* v_eqProof_1310_, lean_object* v___x_1311_, lean_object* v_eNew_1312_, lean_object* v_a_1313_, lean_object* v_fvarId_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_){
_start:
{
lean_object* v_res_1320_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_rewriteLocalDeclCore___lam__1(v_eqProof_1310_, v___x_1311_, v_eNew_1312_, v_a_1313_, v_fvarId_1314_, v___y_1315_, v___y_1316_, v___y_1317_, v___y_1318_);
v_res_1320_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1320_, 0, _res.v0);
}
lean_dec(v___y_1318_);
lean_dec_ref(v___y_1317_);
lean_dec(v___y_1316_);
lean_dec_ref(v___y_1315_);
return v_res_1320_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_rewriteLocalDeclCore___lam__2(lean_object* v___f_1321_, uint8_t v___x_1322_, lean_object* v_fvarId_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_){
_start:
{
lean_object* v___x_1333_; lean_object* v___y_1334_; uint8_t v___y_1335_; 
lean_inc(v___y_1325_);
v___x_1333_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_withMainContext___boxed), 11, 4);
lean_closure_set(v___x_1333_, 0, lean_box(0));
lean_closure_set(v___x_1333_, 1, v___f_1321_);
lean_closure_set(v___x_1333_, 2, v___y_1324_);
lean_closure_set(v___x_1333_, 3, v___y_1325_);
{
struct lean_results_1 _res = l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_box(0), v___x_1333_, v___x_1322_, v___y_1326_, v___y_1327_, v___y_1328_, v___y_1329_, v___y_1330_, v___y_1331_);
v___y_1334_ = _res.v0;
v___y_1335_ = _res.v1;
}
if (v___y_1335_ == 0)
{
lean_object* v___y_1336_; uint8_t v___y_1337_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_finishElabRewrite(v___y_1334_, v___y_1328_, v___y_1329_, v___y_1330_, v___y_1331_);
v___y_1336_ = _res.v0;
v___y_1337_ = _res.v1;
}
if (v___y_1337_ == 0)
{
lean_object* v___y_1338_; uint8_t v___y_1339_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_1325_, v___y_1328_, v___y_1329_, v___y_1330_, v___y_1331_);
v___y_1338_ = _res.v0;
v___y_1339_ = _res.v1;
}
if (v___y_1339_ == 0)
{
lean_object* v_eNew_1340_; lean_object* v_eqProof_1341_; lean_object* v_mvarIds_1342_; lean_object* v___x_1343_; lean_object* v___f_1344_; lean_object* v___y_1345_; uint8_t v___y_1346_; 
v_eNew_1340_ = lean_ctor_get(v___y_1336_, 0);
lean_inc_ref(v_eNew_1340_);
v_eqProof_1341_ = lean_ctor_get(v___y_1336_, 1);
lean_inc_ref(v_eqProof_1341_);
v_mvarIds_1342_ = lean_ctor_get(v___y_1336_, 2);
lean_inc(v_mvarIds_1342_);
lean_dec(v___y_1336_);
lean_inc(v_fvarId_1323_);
v___x_1343_ = l_Lean_mkFVar(v_fvarId_1323_);
lean_inc(v___y_1338_);
v___f_1344_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_rewriteLocalDeclCore___lam__1___boxed), 10, 5);
lean_closure_set(v___f_1344_, 0, v_eqProof_1341_);
lean_closure_set(v___f_1344_, 1, v___x_1343_);
lean_closure_set(v___f_1344_, 2, v_eNew_1340_);
lean_closure_set(v___f_1344_, 3, v___y_1338_);
lean_closure_set(v___f_1344_, 4, v_fvarId_1323_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_finishElabRewrite_spec__1___redArg(v___y_1338_, v___f_1344_, v___y_1328_, v___y_1329_, v___y_1330_, v___y_1331_);
v___y_1345_ = _res.v0;
v___y_1346_ = _res.v1;
}
if (v___y_1346_ == 0)
{
lean_object* v_fvarId_1347_; lean_object* v_mvarId_1348_; lean_object* v___x_1349_; lean_object* v___y_1350_; uint8_t v___y_1351_; 
v_fvarId_1347_ = lean_ctor_get(v___y_1345_, 0);
lean_inc(v_fvarId_1347_);
v_mvarId_1348_ = lean_ctor_get(v___y_1345_, 1);
lean_inc(v_mvarId_1348_);
lean_dec(v___y_1345_);
v___x_1349_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1349_, 0, v_mvarId_1348_);
lean_ctor_set(v___x_1349_, 1, v_mvarIds_1342_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_1349_, v___y_1325_, v___y_1328_, v___y_1329_, v___y_1330_, v___y_1331_);
v___y_1350_ = _res.v0;
v___y_1351_ = _res.v1;
}
lean_dec(v___y_1325_);
if (v___y_1351_ == 0)
{
uint8_t v_tag_1352_; 
lean_dec(v___y_1350_);
v_tag_1352_ = 0;
struct lean_results_1 _res = {v_fvarId_1347_, v_tag_1352_};
return _res;
}
else
{
uint8_t v_tag_1353_; 
lean_dec(v_fvarId_1347_);
v_tag_1353_ = 1;
struct lean_results_1 _res = {v___y_1350_, v_tag_1353_};
return _res;
}
}
else
{
uint8_t v_tag_1354_; 
lean_dec(v_mvarIds_1342_);
lean_dec(v___y_1325_);
v_tag_1354_ = 1;
struct lean_results_1 _res = {v___y_1345_, v_tag_1354_};
return _res;
}
}
else
{
uint8_t v_tag_1355_; 
lean_dec(v___y_1336_);
lean_dec(v___y_1325_);
lean_dec(v_fvarId_1323_);
v_tag_1355_ = 1;
struct lean_results_1 _res = {v___y_1338_, v_tag_1355_};
return _res;
}
}
else
{
uint8_t v_tag_1356_; 
lean_dec(v___y_1325_);
lean_dec(v_fvarId_1323_);
v_tag_1356_ = 1;
struct lean_results_1 _res = {v___y_1336_, v_tag_1356_};
return _res;
}
}
else
{
uint8_t v_tag_1357_; 
lean_dec(v___y_1325_);
lean_dec(v_fvarId_1323_);
v_tag_1357_ = 1;
struct lean_results_1 _res = {v___y_1334_, v_tag_1357_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_rewriteLocalDeclCore___lam__2___boxed(lean_object* v___f_1358_, lean_object* v___x_1359_, lean_object* v_fvarId_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_){
_start:
{
uint8_t v___x_1513__boxed_1370_; lean_object* v_res_1371_; 
v___x_1513__boxed_1370_ = lean_unbox(v___x_1359_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_rewriteLocalDeclCore___lam__2(v___f_1358_, v___x_1513__boxed_1370_, v_fvarId_1360_, v___y_1361_, v___y_1362_, v___y_1363_, v___y_1364_, v___y_1365_, v___y_1366_, v___y_1367_, v___y_1368_);
v_res_1371_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1371_, 0, _res.v0);
}
lean_dec(v___y_1368_);
lean_dec_ref(v___y_1367_);
lean_dec(v___y_1366_);
lean_dec_ref(v___y_1365_);
lean_dec(v___y_1364_);
lean_dec_ref(v___y_1363_);
return v_res_1371_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_rewriteLocalDeclCore(lean_object* v_stx_1372_, uint8_t v_symm_1373_, lean_object* v_fvarId_1374_, lean_object* v_config_1375_, lean_object* v_a_1376_, lean_object* v_a_1377_, lean_object* v_a_1378_, lean_object* v_a_1379_, lean_object* v_a_1380_, lean_object* v_a_1381_, lean_object* v_a_1382_, lean_object* v_a_1383_){
_start:
{
lean_object* v___x_1385_; lean_object* v___f_1386_; uint8_t v___x_1387_; lean_object* v___x_1388_; lean_object* v___f_1389_; 
v___x_1385_ = lean_box(v_symm_1373_);
lean_inc(v_fvarId_1374_);
v___f_1386_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_rewriteLocalDeclCore___lam__0___boxed), 13, 4);
lean_closure_set(v___f_1386_, 0, v_fvarId_1374_);
lean_closure_set(v___f_1386_, 1, v_stx_1372_);
lean_closure_set(v___f_1386_, 2, v___x_1385_);
lean_closure_set(v___f_1386_, 3, v_config_1375_);
v___x_1387_ = 1;
v___x_1388_ = lean_box(v___x_1387_);
v___f_1389_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_rewriteLocalDeclCore___lam__2___boxed), 12, 3);
lean_closure_set(v___f_1389_, 0, v___f_1386_);
lean_closure_set(v___f_1389_, 1, v___x_1388_);
lean_closure_set(v___f_1389_, 2, v_fvarId_1374_);
return l_Lean_Elab_Tactic_withMainContext___redArg(v___f_1389_, v_a_1376_, v_a_1377_, v_a_1378_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_, v_a_1383_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_rewriteLocalDeclCore___boxed(lean_object* v_stx_1392_, lean_object* v_symm_1393_, lean_object* v_fvarId_1394_, lean_object* v_config_1395_, lean_object* v_a_1396_, lean_object* v_a_1397_, lean_object* v_a_1398_, lean_object* v_a_1399_, lean_object* v_a_1400_, lean_object* v_a_1401_, lean_object* v_a_1402_, lean_object* v_a_1403_, lean_object* v_a_1404_){
_start:
{
uint8_t v_symm_boxed_1405_; lean_object* v_res_1406_; 
v_symm_boxed_1405_ = lean_unbox(v_symm_1393_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_rewriteLocalDeclCore(v_stx_1392_, v_symm_boxed_1405_, v_fvarId_1394_, v_config_1395_, v_a_1396_, v_a_1397_, v_a_1398_, v_a_1399_, v_a_1400_, v_a_1401_, v_a_1402_, v_a_1403_);
v_res_1406_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1406_, 0, _res.v0);
}
lean_dec(v_a_1403_);
lean_dec_ref(v_a_1402_);
lean_dec(v_a_1401_);
lean_dec_ref(v_a_1400_);
lean_dec(v_a_1399_);
lean_dec_ref(v_a_1398_);
lean_dec(v_a_1397_);
lean_dec_ref(v_a_1396_);
return v_res_1406_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_rewriteLocalDecl(lean_object* v_stx_1407_, uint8_t v_symm_1408_, lean_object* v_fvarId_1409_, lean_object* v_config_1410_, lean_object* v_a_1411_, lean_object* v_a_1412_, lean_object* v_a_1413_, lean_object* v_a_1414_, lean_object* v_a_1415_, lean_object* v_a_1416_, lean_object* v_a_1417_, lean_object* v_a_1418_){
_start:
{
lean_object* v___x_1420_; lean_object* v___y_1421_; uint8_t v___y_1422_; 
v___x_1420_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_rewriteLocalDeclCore(v_stx_1407_, v_symm_1408_, v_fvarId_1409_, v_config_1410_, v_a_1411_, v_a_1412_, v_a_1413_, v_a_1414_, v_a_1415_, v_a_1416_, v_a_1417_, v_a_1418_);
v___y_1421_ = _res.v0;
v___y_1422_ = _res.v1;
}
if (v___y_1422_ == 0)
{
uint8_t v_tag_1423_; 
lean_dec(v___y_1421_);
v_tag_1423_ = 0;
struct lean_results_1 _res = {v___x_1420_, v_tag_1423_};
return _res;
}
else
{
uint8_t v_tag_1424_; 
v_tag_1424_ = 1;
struct lean_results_1 _res = {v___y_1421_, v_tag_1424_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_rewriteLocalDecl___boxed(lean_object* v_stx_1425_, lean_object* v_symm_1426_, lean_object* v_fvarId_1427_, lean_object* v_config_1428_, lean_object* v_a_1429_, lean_object* v_a_1430_, lean_object* v_a_1431_, lean_object* v_a_1432_, lean_object* v_a_1433_, lean_object* v_a_1434_, lean_object* v_a_1435_, lean_object* v_a_1436_, lean_object* v_a_1437_){
_start:
{
uint8_t v_symm_boxed_1438_; lean_object* v_res_1439_; 
v_symm_boxed_1438_ = lean_unbox(v_symm_1426_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_rewriteLocalDecl(v_stx_1425_, v_symm_boxed_1438_, v_fvarId_1427_, v_config_1428_, v_a_1429_, v_a_1430_, v_a_1431_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_, v_a_1436_);
v_res_1439_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1439_, 0, _res.v0);
}
lean_dec(v_a_1436_);
lean_dec_ref(v_a_1435_);
lean_dec(v_a_1434_);
lean_dec_ref(v_a_1433_);
lean_dec(v_a_1432_);
lean_dec_ref(v_a_1431_);
lean_dec(v_a_1430_);
lean_dec_ref(v_a_1429_);
return v_res_1439_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__1(void){
_start:
{
lean_object* v___x_1441_; lean_object* v___x_1442_; 
v___x_1441_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__0));
v___x_1442_ = l_Lean_stringToMessageData(v___x_1441_);
return v___x_1442_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__3(void){
_start:
{
lean_object* v___x_1444_; lean_object* v___x_1445_; 
v___x_1444_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__2));
v___x_1445_ = l_Lean_stringToMessageData(v___x_1444_);
return v___x_1445_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg(lean_object* v_x_1446_, lean_object* v_acc_1447_, uint8_t v_symm_1448_, lean_object* v_id_1449_, lean_object* v_declName_1450_, lean_object* v_hint_1451_, lean_object* v_a_1452_, lean_object* v_a_1453_, lean_object* v_a_1454_, lean_object* v_a_1455_, lean_object* v_a_1456_, lean_object* v_a_1457_, lean_object* v_a_1458_, lean_object* v_a_1459_, lean_object* v_a_1460_){
_start:
{
if (!lean_is_scalar(v_a_1452_))
{
lean_object* v_head_1471_; lean_object* v_tail_1472_; uint8_t v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___y_1477_; uint8_t v___y_1478_; 
v_head_1471_ = lean_ctor_get(v_a_1452_, 0);
lean_inc(v_head_1471_);
v_tail_1472_ = lean_ctor_get(v_a_1452_, 1);
lean_inc(v_tail_1472_);
lean_dec_ref_known(v_a_1452_, 2);
v___x_1473_ = 0;
v___x_1474_ = l_Lean_mkCIdentFrom(v_id_1449_, v_head_1471_, v___x_1473_);
v___x_1475_ = lean_box(v_symm_1448_);
lean_inc_ref(v_x_1446_);
lean_inc(v_acc_1447_);
v___x_1476_ = lean_apply_3(v_x_1446_, v_acc_1447_, v___x_1475_, v___x_1474_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_saveState___redArg(v_a_1454_, v_a_1456_, v_a_1458_, v_a_1460_);
v___y_1477_ = _res.v0;
v___y_1478_ = _res.v1;
}
if (v___y_1478_ == 0)
{
lean_object* v___y_1479_; uint8_t v___y_1480_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_withoutRecover___redArg(v___x_1476_, v_a_1453_, v_a_1454_, v_a_1455_, v_a_1456_, v_a_1457_, v_a_1458_, v_a_1459_, v_a_1460_);
v___y_1479_ = _res.v0;
v___y_1480_ = _res.v1;
}
if (v___y_1480_ == 0)
{
lean_dec(v___y_1477_);
lean_dec(v_tail_1472_);
lean_dec_ref(v_hint_1451_);
lean_dec(v_declName_1450_);
lean_dec(v_acc_1447_);
lean_dec_ref(v_x_1446_);
struct lean_results_1 _res = {v___y_1479_, v___y_1480_};
return _res;
}
else
{
uint8_t v___x_1481_; 
v___x_1481_ = l_Lean_Exception_isInterrupt(v___y_1479_);
if (v___x_1481_ == 0)
{
uint8_t v___x_1482_; 
lean_inc(v___y_1479_);
v___x_1482_ = l_Lean_Exception_isRuntime(v___y_1479_);
if (v___x_1482_ == 0)
{
lean_object* v___y_1483_; uint8_t v___y_1484_; 
lean_dec(v___y_1479_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_SavedState_restore___redArg(v___y_1477_, v___x_1482_, v_a_1454_, v_a_1455_, v_a_1456_, v_a_1457_, v_a_1458_, v_a_1459_, v_a_1460_);
v___y_1483_ = _res.v0;
v___y_1484_ = _res.v1;
}
if (v___y_1484_ == 0)
{
lean_dec(v___y_1483_);
v_a_1452_ = v_tail_1472_;
goto _start;
}
else
{
uint8_t v_tag_1487_; 
lean_dec(v_tail_1472_);
lean_dec_ref(v_hint_1451_);
lean_dec(v_declName_1450_);
lean_dec(v_acc_1447_);
lean_dec_ref(v_x_1446_);
v_tag_1487_ = 1;
struct lean_results_1 _res = {v___y_1483_, v_tag_1487_};
return _res;
}
}
else
{
lean_dec(v___y_1477_);
lean_dec(v_tail_1472_);
lean_dec_ref(v_hint_1451_);
lean_dec(v_declName_1450_);
lean_dec(v_acc_1447_);
lean_dec_ref(v_x_1446_);
struct lean_results_1 _res = {v___y_1479_, v___y_1480_};
return _res;
}
}
else
{
lean_dec(v___y_1477_);
lean_dec(v_tail_1472_);
lean_dec_ref(v_hint_1451_);
lean_dec(v_declName_1450_);
lean_dec(v_acc_1447_);
lean_dec_ref(v_x_1446_);
struct lean_results_1 _res = {v___y_1479_, v___y_1480_};
return _res;
}
}
}
else
{
uint8_t v_tag_1488_; 
lean_dec_ref(v___x_1476_);
lean_dec(v_tail_1472_);
lean_dec_ref(v_hint_1451_);
lean_dec(v_declName_1450_);
lean_dec(v_acc_1447_);
lean_dec_ref(v_x_1446_);
v_tag_1488_ = 1;
struct lean_results_1 _res = {v___y_1477_, v_tag_1488_};
return _res;
}
}
else
{
lean_object* v___x_1462_; uint8_t v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; 
lean_dec(v_acc_1447_);
lean_dec_ref(v_x_1446_);
v___x_1462_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__1, &l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__1_once, _init_l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__1);
v___x_1463_ = 0;
v___x_1464_ = l_Lean_MessageData_ofConstName(v_declName_1450_, v___x_1463_);
v___x_1465_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1465_, 0, v___x_1462_);
lean_ctor_set(v___x_1465_, 1, v___x_1464_);
v___x_1466_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__3, &l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__3_once, _init_l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__3);
v___x_1467_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1467_, 0, v___x_1465_);
lean_ctor_set(v___x_1467_, 1, v___x_1466_);
v___x_1468_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1468_, 0, v___x_1467_);
lean_ctor_set(v___x_1468_, 1, v_hint_1451_);
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3_spec__4___redArg(v___x_1468_, v_a_1457_, v_a_1458_, v_a_1459_, v_a_1460_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___boxed(lean_object* v_x_1489_, lean_object* v_acc_1490_, lean_object* v_symm_1491_, lean_object* v_id_1492_, lean_object* v_declName_1493_, lean_object* v_hint_1494_, lean_object* v_a_1495_, lean_object* v_a_1496_, lean_object* v_a_1497_, lean_object* v_a_1498_, lean_object* v_a_1499_, lean_object* v_a_1500_, lean_object* v_a_1501_, lean_object* v_a_1502_, lean_object* v_a_1503_, lean_object* v_a_1504_){
_start:
{
uint8_t v_symm_boxed_1505_; lean_object* v_res_1506_; 
v_symm_boxed_1505_ = lean_unbox(v_symm_1491_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg(v_x_1489_, v_acc_1490_, v_symm_boxed_1505_, v_id_1492_, v_declName_1493_, v_hint_1494_, v_a_1495_, v_a_1496_, v_a_1497_, v_a_1498_, v_a_1499_, v_a_1500_, v_a_1501_, v_a_1502_, v_a_1503_);
v_res_1506_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1506_, 0, _res.v0);
}
lean_dec(v_a_1503_);
lean_dec_ref(v_a_1502_);
lean_dec(v_a_1501_);
lean_dec_ref(v_a_1500_);
lean_dec(v_a_1499_);
lean_dec_ref(v_a_1498_);
lean_dec(v_a_1497_);
lean_dec_ref(v_a_1496_);
lean_dec(v_id_1492_);
return v_res_1506_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go(lean_object* v_00_u03b1_1507_, lean_object* v_x_1508_, lean_object* v_acc_1509_, uint8_t v_symm_1510_, lean_object* v_id_1511_, lean_object* v_declName_1512_, lean_object* v_hint_1513_, lean_object* v_a_1514_, lean_object* v_a_1515_, lean_object* v_a_1516_, lean_object* v_a_1517_, lean_object* v_a_1518_, lean_object* v_a_1519_, lean_object* v_a_1520_, lean_object* v_a_1521_, lean_object* v_a_1522_){
_start:
{
return l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg(v_x_1508_, v_acc_1509_, v_symm_1510_, v_id_1511_, v_declName_1512_, v_hint_1513_, v_a_1514_, v_a_1515_, v_a_1516_, v_a_1517_, v_a_1518_, v_a_1519_, v_a_1520_, v_a_1521_, v_a_1522_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___boxed(lean_object** _args){
lean_object* v_00_u03b1_1526_ = _args[0];
lean_object* v_x_1527_ = _args[1];
lean_object* v_acc_1528_ = _args[2];
lean_object* v_symm_1529_ = _args[3];
lean_object* v_id_1530_ = _args[4];
lean_object* v_declName_1531_ = _args[5];
lean_object* v_hint_1532_ = _args[6];
lean_object* v_a_1533_ = _args[7];
lean_object* v_a_1534_ = _args[8];
lean_object* v_a_1535_ = _args[9];
lean_object* v_a_1536_ = _args[10];
lean_object* v_a_1537_ = _args[11];
lean_object* v_a_1538_ = _args[12];
lean_object* v_a_1539_ = _args[13];
lean_object* v_a_1540_ = _args[14];
lean_object* v_a_1541_ = _args[15];
lean_object* v_a_1542_ = _args[16];
_start:
{
uint8_t v_symm_boxed_1543_; lean_object* v_res_1544_; 
v_symm_boxed_1543_ = lean_unbox(v_symm_1529_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go(v_00_u03b1_1526_, v_x_1527_, v_acc_1528_, v_symm_boxed_1543_, v_id_1530_, v_declName_1531_, v_hint_1532_, v_a_1533_, v_a_1534_, v_a_1535_, v_a_1536_, v_a_1537_, v_a_1538_, v_a_1539_, v_a_1540_, v_a_1541_);
v_res_1544_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1544_, 0, _res.v0);
}
lean_dec(v_a_1541_);
lean_dec_ref(v_a_1540_);
lean_dec(v_a_1539_);
lean_dec_ref(v_a_1538_);
lean_dec(v_a_1537_);
lean_dec_ref(v_a_1536_);
lean_dec(v_a_1535_);
lean_dec_ref(v_a_1534_);
lean_dec(v_id_1530_);
return v_res_1544_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_foldRWRulesSeq___redArg___lam__0(lean_object* v___x_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_){
_start:
{
uint8_t v_tag_1555_; 
v_tag_1555_ = 0;
struct lean_results_1 _res = {v___x_1545_, v_tag_1555_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_foldRWRulesSeq___redArg___lam__0___boxed(lean_object* v___x_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_){
_start:
{
lean_object* v_res_1566_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_foldRWRulesSeq___redArg___lam__0(v___x_1556_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_);
v_res_1566_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1566_, 0, _res.v0);
}
lean_dec(v___y_1564_);
lean_dec_ref(v___y_1563_);
lean_dec(v___y_1562_);
lean_dec_ref(v___y_1561_);
lean_dec(v___y_1560_);
lean_dec_ref(v___y_1559_);
lean_dec(v___y_1558_);
lean_dec_ref(v___y_1557_);
return v_res_1566_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_foldRWRulesSeq___redArg___lam__1(lean_object* v_a_1567_, lean_object* v_trees_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_, lean_object* v___y_1571_, lean_object* v___y_1572_, lean_object* v___y_1573_, lean_object* v___y_1574_, lean_object* v___y_1575_, lean_object* v___y_1576_){
_start:
{
lean_object* v___x_1578_; 
lean_inc(v___y_1576_);
lean_inc_ref(v___y_1575_);
lean_inc(v___y_1574_);
lean_inc_ref(v___y_1573_);
lean_inc(v___y_1572_);
lean_inc_ref(v___y_1571_);
lean_inc(v___y_1570_);
lean_inc_ref(v___y_1569_);
v___x_1578_ = lean_apply_9(v_a_1567_, v___y_1569_, v___y_1570_, v___y_1571_, v___y_1572_, v___y_1573_, v___y_1574_, v___y_1575_, v___y_1576_, lean_box(0));
if (lean_ptr_tag(v___x_1578_) == 0)
{
lean_object* v_a_1579_; lean_object* v___x_1580_; uint8_t v_tag_1581_; 
v_a_1579_ = lean_ctor_get(v___x_1578_, 0);
lean_inc(v_a_1579_);
lean_dec_ref_known(v___x_1578_, 1);
v___x_1580_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1580_, 0, v_a_1579_);
lean_ctor_set(v___x_1580_, 1, v_trees_1568_);
v_tag_1581_ = 0;
struct lean_results_1 _res = {v___x_1580_, v_tag_1581_};
return _res;
}
else
{
lean_object* v_a_1582_; uint8_t v_tag_1583_; 
lean_dec_ref(v_trees_1568_);
v_a_1582_ = lean_ctor_get(v___x_1578_, 0);
lean_inc(v_a_1582_);
lean_dec_ref_known(v___x_1578_, 1);
v_tag_1583_ = 1;
struct lean_results_1 _res = {v_a_1582_, v_tag_1583_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_foldRWRulesSeq___redArg___lam__1___boxed(lean_object* v_a_1584_, lean_object* v_trees_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_){
_start:
{
lean_object* v_res_1595_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_foldRWRulesSeq___redArg___lam__1(v_a_1584_, v_trees_1585_, v___y_1586_, v___y_1587_, v___y_1588_, v___y_1589_, v___y_1590_, v___y_1591_, v___y_1592_, v___y_1593_);
v_res_1595_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1595_, 0, _res.v0);
}
lean_dec(v___y_1593_);
lean_dec_ref(v___y_1592_);
lean_dec(v___y_1591_);
lean_dec_ref(v___y_1590_);
lean_dec(v___y_1589_);
lean_dec_ref(v___y_1588_);
lean_dec(v___y_1587_);
lean_dec_ref(v___y_1586_);
return v_res_1595_;
}
}
static lean_object* _init_l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; 
v___x_1596_ = lean_unsigned_to_nat(32u);
v___x_1597_ = lean_mk_empty_array_with_capacity(v___x_1596_);
v___x_1598_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1598_, 0, v___x_1597_);
return v___x_1598_;
}
}
static lean_object* _init_l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0_spec__0___redArg___closed__1(void){
_start:
{
size_t v___x_1599_; lean_object* v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; lean_object* v___x_1604_; 
v___x_1599_ = ((size_t)5ULL);
v___x_1600_ = lean_unsigned_to_nat(0u);
v___x_1601_ = lean_unsigned_to_nat(32u);
v___x_1602_ = lean_mk_empty_array_with_capacity(v___x_1601_);
v___x_1603_ = lean_obj_once(&l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0_spec__0___redArg___closed__0, &l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0_spec__0___redArg___closed__0);
v___x_1604_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1604_, 0, v___x_1603_);
lean_ctor_set(v___x_1604_, 1, v___x_1602_);
lean_ctor_set(v___x_1604_, 2, v___x_1600_);
lean_ctor_set(v___x_1604_, 3, v___x_1600_);
lean_ctor_set_usize(v___x_1604_, 4, v___x_1599_);
return v___x_1604_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0_spec__0___redArg(lean_object* v___y_1605_){
_start:
{
lean_object* v___x_1607_; lean_object* v_infoState_1608_; lean_object* v_trees_1609_; lean_object* v___x_1610_; lean_object* v_infoState_1611_; lean_object* v_env_1612_; lean_object* v_nextMacroScope_1613_; lean_object* v_ngen_1614_; lean_object* v_auxDeclNGen_1615_; lean_object* v_traceState_1616_; lean_object* v_cache_1617_; lean_object* v_recordedDeps_1618_; lean_object* v_messages_1619_; lean_object* v_snapshotTasks_1620_; lean_object* v___x_1622_; uint8_t v_isShared_1623_; uint8_t v_isSharedCheck_1641_; 
v___x_1607_ = lean_st_ref_get(v___y_1605_);
v_infoState_1608_ = lean_ctor_get(v___x_1607_, 8);
lean_inc_ref(v_infoState_1608_);
lean_dec(v___x_1607_);
v_trees_1609_ = lean_ctor_get(v_infoState_1608_, 2);
lean_inc_ref(v_trees_1609_);
lean_dec_ref(v_infoState_1608_);
v___x_1610_ = lean_st_ref_take(v___y_1605_);
v_infoState_1611_ = lean_ctor_get(v___x_1610_, 8);
v_env_1612_ = lean_ctor_get(v___x_1610_, 0);
v_nextMacroScope_1613_ = lean_ctor_get(v___x_1610_, 1);
v_ngen_1614_ = lean_ctor_get(v___x_1610_, 2);
v_auxDeclNGen_1615_ = lean_ctor_get(v___x_1610_, 3);
v_traceState_1616_ = lean_ctor_get(v___x_1610_, 4);
v_cache_1617_ = lean_ctor_get(v___x_1610_, 5);
v_recordedDeps_1618_ = lean_ctor_get(v___x_1610_, 6);
v_messages_1619_ = lean_ctor_get(v___x_1610_, 7);
v_snapshotTasks_1620_ = lean_ctor_get(v___x_1610_, 9);
v_isSharedCheck_1641_ = !lean_is_exclusive(v___x_1610_);
if (v_isSharedCheck_1641_ == 0)
{
v___x_1622_ = v___x_1610_;
v_isShared_1623_ = v_isSharedCheck_1641_;
goto v_resetjp_1621_;
}
else
{
lean_inc(v_snapshotTasks_1620_);
lean_inc(v_infoState_1611_);
lean_inc(v_messages_1619_);
lean_inc(v_recordedDeps_1618_);
lean_inc(v_cache_1617_);
lean_inc(v_traceState_1616_);
lean_inc(v_auxDeclNGen_1615_);
lean_inc(v_ngen_1614_);
lean_inc(v_nextMacroScope_1613_);
lean_inc(v_env_1612_);
lean_dec(v___x_1610_);
v___x_1622_ = lean_box(0);
v_isShared_1623_ = v_isSharedCheck_1641_;
goto v_resetjp_1621_;
}
v_resetjp_1621_:
{
uint8_t v_enabled_1624_; lean_object* v_assignment_1625_; lean_object* v_lazyAssignment_1626_; lean_object* v___x_1628_; uint8_t v_isShared_1629_; uint8_t v_isSharedCheck_1639_; 
v_enabled_1624_ = lean_ctor_get_uint8(v_infoState_1611_, sizeof(void*)*3);
v_assignment_1625_ = lean_ctor_get(v_infoState_1611_, 0);
v_lazyAssignment_1626_ = lean_ctor_get(v_infoState_1611_, 1);
v_isSharedCheck_1639_ = !lean_is_exclusive(v_infoState_1611_);
if (v_isSharedCheck_1639_ == 0)
{
lean_object* v_unused_1640_; 
v_unused_1640_ = lean_ctor_get(v_infoState_1611_, 2);
lean_dec(v_unused_1640_);
v___x_1628_ = v_infoState_1611_;
v_isShared_1629_ = v_isSharedCheck_1639_;
goto v_resetjp_1627_;
}
else
{
lean_inc(v_lazyAssignment_1626_);
lean_inc(v_assignment_1625_);
lean_dec(v_infoState_1611_);
v___x_1628_ = lean_box(0);
v_isShared_1629_ = v_isSharedCheck_1639_;
goto v_resetjp_1627_;
}
v_resetjp_1627_:
{
lean_object* v___x_1630_; lean_object* v___x_1632_; 
v___x_1630_ = lean_obj_once(&l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0_spec__0___redArg___closed__1, &l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0_spec__0___redArg___closed__1_once, _init_l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0_spec__0___redArg___closed__1);
if (v_isShared_1629_ == 0)
{
lean_ctor_set(v___x_1628_, 2, v___x_1630_);
v___x_1632_ = v___x_1628_;
goto v_reusejp_1631_;
}
else
{
lean_object* v_reuseFailAlloc_1638_; 
v_reuseFailAlloc_1638_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1638_, 0, v_assignment_1625_);
lean_ctor_set(v_reuseFailAlloc_1638_, 1, v_lazyAssignment_1626_);
lean_ctor_set(v_reuseFailAlloc_1638_, 2, v___x_1630_);
lean_ctor_set_uint8(v_reuseFailAlloc_1638_, sizeof(void*)*3, v_enabled_1624_);
v___x_1632_ = v_reuseFailAlloc_1638_;
goto v_reusejp_1631_;
}
v_reusejp_1631_:
{
lean_object* v___x_1634_; 
if (v_isShared_1623_ == 0)
{
lean_ctor_set(v___x_1622_, 8, v___x_1632_);
v___x_1634_ = v___x_1622_;
goto v_reusejp_1633_;
}
else
{
lean_object* v_reuseFailAlloc_1637_; 
v_reuseFailAlloc_1637_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1637_, 0, v_env_1612_);
lean_ctor_set(v_reuseFailAlloc_1637_, 1, v_nextMacroScope_1613_);
lean_ctor_set(v_reuseFailAlloc_1637_, 2, v_ngen_1614_);
lean_ctor_set(v_reuseFailAlloc_1637_, 3, v_auxDeclNGen_1615_);
lean_ctor_set(v_reuseFailAlloc_1637_, 4, v_traceState_1616_);
lean_ctor_set(v_reuseFailAlloc_1637_, 5, v_cache_1617_);
lean_ctor_set(v_reuseFailAlloc_1637_, 6, v_recordedDeps_1618_);
lean_ctor_set(v_reuseFailAlloc_1637_, 7, v_messages_1619_);
lean_ctor_set(v_reuseFailAlloc_1637_, 8, v___x_1632_);
lean_ctor_set(v_reuseFailAlloc_1637_, 9, v_snapshotTasks_1620_);
v___x_1634_ = v_reuseFailAlloc_1637_;
goto v_reusejp_1633_;
}
v_reusejp_1633_:
{
lean_object* v___x_1635_; uint8_t v_tag_1636_; 
v___x_1635_ = lean_st_ref_put(v___y_1605_, v___x_1634_);
v_tag_1636_ = 0;
struct lean_results_1 _res = {v_trees_1609_, v_tag_1636_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0_spec__0___redArg___boxed(lean_object* v___y_1642_, lean_object* v___y_1643_){
_start:
{
lean_object* v_res_1644_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0_spec__0___redArg(v___y_1642_);
v_res_1644_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1644_, 0, _res.v0);
}
lean_dec(v___y_1642_);
return v_res_1644_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0___redArg___lam__0(lean_object* v___y_1645_, lean_object* v_mkInfoTree_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_, lean_object* v___y_1652_, lean_object* v___y_1653_, lean_object* v_a_1654_, lean_object* v_a_x3f_1655_){
_start:
{
lean_object* v___x_1657_; lean_object* v_infoState_1658_; lean_object* v_trees_1659_; lean_object* v___x_1660_; 
v___x_1657_ = lean_st_ref_get(v___y_1645_);
v_infoState_1658_ = lean_ctor_get(v___x_1657_, 8);
lean_inc_ref(v_infoState_1658_);
lean_dec(v___x_1657_);
v_trees_1659_ = lean_ctor_get(v_infoState_1658_, 2);
lean_inc_ref(v_trees_1659_);
lean_dec_ref(v_infoState_1658_);
lean_inc(v___y_1645_);
lean_inc_ref(v___y_1653_);
lean_inc(v___y_1652_);
lean_inc_ref(v___y_1651_);
lean_inc(v___y_1650_);
lean_inc_ref(v___y_1649_);
lean_inc(v___y_1648_);
lean_inc_ref(v___y_1647_);
v___x_1660_ = lean_apply_10(v_mkInfoTree_1646_, v_trees_1659_, v___y_1647_, v___y_1648_, v___y_1649_, v___y_1650_, v___y_1651_, v___y_1652_, v___y_1653_, v___y_1645_, lean_box(0));
if (lean_ptr_tag(v___x_1660_) == 0)
{
lean_object* v_a_1661_; lean_object* v___x_1662_; lean_object* v_infoState_1663_; lean_object* v_env_1664_; lean_object* v_nextMacroScope_1665_; lean_object* v_ngen_1666_; lean_object* v_auxDeclNGen_1667_; lean_object* v_traceState_1668_; lean_object* v_cache_1669_; lean_object* v_recordedDeps_1670_; lean_object* v_messages_1671_; lean_object* v_snapshotTasks_1672_; lean_object* v___x_1674_; uint8_t v_isShared_1675_; uint8_t v_isSharedCheck_1694_; 
v_a_1661_ = lean_ctor_get(v___x_1660_, 0);
lean_inc(v_a_1661_);
lean_dec_ref_known(v___x_1660_, 1);
v___x_1662_ = lean_st_ref_take(v___y_1645_);
v_infoState_1663_ = lean_ctor_get(v___x_1662_, 8);
v_env_1664_ = lean_ctor_get(v___x_1662_, 0);
v_nextMacroScope_1665_ = lean_ctor_get(v___x_1662_, 1);
v_ngen_1666_ = lean_ctor_get(v___x_1662_, 2);
v_auxDeclNGen_1667_ = lean_ctor_get(v___x_1662_, 3);
v_traceState_1668_ = lean_ctor_get(v___x_1662_, 4);
v_cache_1669_ = lean_ctor_get(v___x_1662_, 5);
v_recordedDeps_1670_ = lean_ctor_get(v___x_1662_, 6);
v_messages_1671_ = lean_ctor_get(v___x_1662_, 7);
v_snapshotTasks_1672_ = lean_ctor_get(v___x_1662_, 9);
v_isSharedCheck_1694_ = !lean_is_exclusive(v___x_1662_);
if (v_isSharedCheck_1694_ == 0)
{
v___x_1674_ = v___x_1662_;
v_isShared_1675_ = v_isSharedCheck_1694_;
goto v_resetjp_1673_;
}
else
{
lean_inc(v_snapshotTasks_1672_);
lean_inc(v_infoState_1663_);
lean_inc(v_messages_1671_);
lean_inc(v_recordedDeps_1670_);
lean_inc(v_cache_1669_);
lean_inc(v_traceState_1668_);
lean_inc(v_auxDeclNGen_1667_);
lean_inc(v_ngen_1666_);
lean_inc(v_nextMacroScope_1665_);
lean_inc(v_env_1664_);
lean_dec(v___x_1662_);
v___x_1674_ = lean_box(0);
v_isShared_1675_ = v_isSharedCheck_1694_;
goto v_resetjp_1673_;
}
v_resetjp_1673_:
{
uint8_t v_enabled_1676_; lean_object* v_assignment_1677_; lean_object* v_lazyAssignment_1678_; lean_object* v___x_1680_; uint8_t v_isShared_1681_; uint8_t v_isSharedCheck_1692_; 
v_enabled_1676_ = lean_ctor_get_uint8(v_infoState_1663_, sizeof(void*)*3);
v_assignment_1677_ = lean_ctor_get(v_infoState_1663_, 0);
v_lazyAssignment_1678_ = lean_ctor_get(v_infoState_1663_, 1);
v_isSharedCheck_1692_ = !lean_is_exclusive(v_infoState_1663_);
if (v_isSharedCheck_1692_ == 0)
{
lean_object* v_unused_1693_; 
v_unused_1693_ = lean_ctor_get(v_infoState_1663_, 2);
lean_dec(v_unused_1693_);
v___x_1680_ = v_infoState_1663_;
v_isShared_1681_ = v_isSharedCheck_1692_;
goto v_resetjp_1679_;
}
else
{
lean_inc(v_lazyAssignment_1678_);
lean_inc(v_assignment_1677_);
lean_dec(v_infoState_1663_);
v___x_1680_ = lean_box(0);
v_isShared_1681_ = v_isSharedCheck_1692_;
goto v_resetjp_1679_;
}
v_resetjp_1679_:
{
lean_object* v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1685_; 
v___x_1682_ = lean_box(0);
v___x_1683_ = l_Lean_PersistentArray_push___redArg(v_a_1654_, v_a_1661_);
if (v_isShared_1681_ == 0)
{
lean_ctor_set(v___x_1680_, 2, v___x_1683_);
v___x_1685_ = v___x_1680_;
goto v_reusejp_1684_;
}
else
{
lean_object* v_reuseFailAlloc_1691_; 
v_reuseFailAlloc_1691_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1691_, 0, v_assignment_1677_);
lean_ctor_set(v_reuseFailAlloc_1691_, 1, v_lazyAssignment_1678_);
lean_ctor_set(v_reuseFailAlloc_1691_, 2, v___x_1683_);
lean_ctor_set_uint8(v_reuseFailAlloc_1691_, sizeof(void*)*3, v_enabled_1676_);
v___x_1685_ = v_reuseFailAlloc_1691_;
goto v_reusejp_1684_;
}
v_reusejp_1684_:
{
lean_object* v___x_1687_; 
if (v_isShared_1675_ == 0)
{
lean_ctor_set(v___x_1674_, 8, v___x_1685_);
v___x_1687_ = v___x_1674_;
goto v_reusejp_1686_;
}
else
{
lean_object* v_reuseFailAlloc_1690_; 
v_reuseFailAlloc_1690_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1690_, 0, v_env_1664_);
lean_ctor_set(v_reuseFailAlloc_1690_, 1, v_nextMacroScope_1665_);
lean_ctor_set(v_reuseFailAlloc_1690_, 2, v_ngen_1666_);
lean_ctor_set(v_reuseFailAlloc_1690_, 3, v_auxDeclNGen_1667_);
lean_ctor_set(v_reuseFailAlloc_1690_, 4, v_traceState_1668_);
lean_ctor_set(v_reuseFailAlloc_1690_, 5, v_cache_1669_);
lean_ctor_set(v_reuseFailAlloc_1690_, 6, v_recordedDeps_1670_);
lean_ctor_set(v_reuseFailAlloc_1690_, 7, v_messages_1671_);
lean_ctor_set(v_reuseFailAlloc_1690_, 8, v___x_1685_);
lean_ctor_set(v_reuseFailAlloc_1690_, 9, v_snapshotTasks_1672_);
v___x_1687_ = v_reuseFailAlloc_1690_;
goto v_reusejp_1686_;
}
v_reusejp_1686_:
{
lean_object* v___x_1688_; uint8_t v_tag_1689_; 
v___x_1688_ = lean_st_ref_put(v___y_1645_, v___x_1687_);
v_tag_1689_ = 0;
struct lean_results_1 _res = {v___x_1682_, v_tag_1689_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_1695_; uint8_t v_tag_1696_; 
lean_dec_ref(v_a_1654_);
v_a_1695_ = lean_ctor_get(v___x_1660_, 0);
lean_inc(v_a_1695_);
lean_dec_ref_known(v___x_1660_, 1);
v_tag_1696_ = 1;
struct lean_results_1 _res = {v_a_1695_, v_tag_1696_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0___redArg___lam__0___boxed(lean_object* v___y_1697_, lean_object* v_mkInfoTree_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_, lean_object* v_a_1706_, lean_object* v_a_x3f_1707_, lean_object* v___y_1708_){
_start:
{
lean_object* v_res_1709_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0___redArg___lam__0(v___y_1697_, v_mkInfoTree_1698_, v___y_1699_, v___y_1700_, v___y_1701_, v___y_1702_, v___y_1703_, v___y_1704_, v___y_1705_, v_a_1706_, v_a_x3f_1707_);
v_res_1709_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1709_, 0, _res.v0);
}
lean_dec(v_a_x3f_1707_);
lean_dec_ref(v___y_1705_);
lean_dec(v___y_1704_);
lean_dec_ref(v___y_1703_);
lean_dec(v___y_1702_);
lean_dec_ref(v___y_1701_);
lean_dec(v___y_1700_);
lean_dec_ref(v___y_1699_);
lean_dec(v___y_1697_);
return v_res_1709_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0___redArg(lean_object* v_x_1710_, lean_object* v_mkInfoTree_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_, lean_object* v___y_1719_){
_start:
{
lean_object* v___x_1721_; lean_object* v_infoState_1722_; uint8_t v_enabled_1723_; 
v___x_1721_ = lean_st_ref_get(v___y_1719_);
v_infoState_1722_ = lean_ctor_get(v___x_1721_, 8);
lean_inc_ref(v_infoState_1722_);
lean_dec(v___x_1721_);
v_enabled_1723_ = lean_ctor_get_uint8(v_infoState_1722_, sizeof(void*)*3);
lean_dec_ref(v_infoState_1722_);
if (v_enabled_1723_ == 0)
{
lean_object* v___x_1724_; 
lean_dec_ref(v_mkInfoTree_1711_);
lean_inc(v___y_1719_);
lean_inc_ref(v___y_1718_);
lean_inc(v___y_1717_);
lean_inc_ref(v___y_1716_);
lean_inc(v___y_1715_);
lean_inc_ref(v___y_1714_);
lean_inc(v___y_1713_);
lean_inc_ref(v___y_1712_);
v___x_1724_ = lean_apply_9(v_x_1710_, v___y_1712_, v___y_1713_, v___y_1714_, v___y_1715_, v___y_1716_, v___y_1717_, v___y_1718_, v___y_1719_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1724_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1724_);
lean_dec_ref(v___x_1724_);
return _res;
}
else
{
lean_object* v___y_1725_; uint8_t v___y_1726_; lean_object* v_r_1727_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0_spec__0___redArg(v___y_1719_);
v___y_1725_ = _res.v0;
v___y_1726_ = _res.v1;
}
lean_inc(v___y_1719_);
lean_inc_ref(v___y_1718_);
lean_inc(v___y_1717_);
lean_inc_ref(v___y_1716_);
lean_inc(v___y_1715_);
lean_inc_ref(v___y_1714_);
lean_inc(v___y_1713_);
lean_inc_ref(v___y_1712_);
v_r_1727_ = lean_apply_9(v_x_1710_, v___y_1712_, v___y_1713_, v___y_1714_, v___y_1715_, v___y_1716_, v___y_1717_, v___y_1718_, v___y_1719_, lean_box(0));
if (lean_ptr_tag(v_r_1727_) == 0)
{
lean_object* v_a_1728_; lean_object* v___x_1730_; uint8_t v_isShared_1731_; uint8_t v_isSharedCheck_1739_; 
v_a_1728_ = lean_ctor_get(v_r_1727_, 0);
v_isSharedCheck_1739_ = !lean_is_exclusive(v_r_1727_);
if (v_isSharedCheck_1739_ == 0)
{
v___x_1730_ = v_r_1727_;
v_isShared_1731_ = v_isSharedCheck_1739_;
goto v_resetjp_1729_;
}
else
{
lean_inc(v_a_1728_);
lean_dec(v_r_1727_);
v___x_1730_ = lean_box(0);
v_isShared_1731_ = v_isSharedCheck_1739_;
goto v_resetjp_1729_;
}
v_resetjp_1729_:
{
lean_object* v___x_1733_; 
lean_inc(v_a_1728_);
if (v_isShared_1731_ == 0)
{
lean_ctor_set_tag(v___x_1730_, 1);
v___x_1733_ = v___x_1730_;
goto v_reusejp_1732_;
}
else
{
lean_object* v_reuseFailAlloc_1738_; 
v_reuseFailAlloc_1738_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1738_, 0, v_a_1728_);
v___x_1733_ = v_reuseFailAlloc_1738_;
goto v_reusejp_1732_;
}
v_reusejp_1732_:
{
lean_object* v___y_1734_; uint8_t v___y_1735_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0___redArg___lam__0(v___y_1719_, v_mkInfoTree_1711_, v___y_1712_, v___y_1713_, v___y_1714_, v___y_1715_, v___y_1716_, v___y_1717_, v___y_1718_, v___y_1725_, v___x_1733_);
v___y_1734_ = _res.v0;
v___y_1735_ = _res.v1;
}
lean_dec_ref(v___x_1733_);
if (v___y_1735_ == 0)
{
uint8_t v_tag_1736_; 
lean_dec(v___y_1734_);
v_tag_1736_ = 0;
struct lean_results_1 _res = {v_a_1728_, v_tag_1736_};
return _res;
}
else
{
uint8_t v_tag_1737_; 
lean_dec(v_a_1728_);
v_tag_1737_ = 1;
struct lean_results_1 _res = {v___y_1734_, v_tag_1737_};
return _res;
}
}
}
}
else
{
lean_object* v_a_1740_; lean_object* v___x_1741_; lean_object* v___y_1742_; uint8_t v___y_1743_; 
v_a_1740_ = lean_ctor_get(v_r_1727_, 0);
lean_inc(v_a_1740_);
lean_dec_ref_known(v_r_1727_, 1);
v___x_1741_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0___redArg___lam__0(v___y_1719_, v_mkInfoTree_1711_, v___y_1712_, v___y_1713_, v___y_1714_, v___y_1715_, v___y_1716_, v___y_1717_, v___y_1718_, v___y_1725_, v___x_1741_);
v___y_1742_ = _res.v0;
v___y_1743_ = _res.v1;
}
if (v___y_1743_ == 0)
{
uint8_t v_tag_1744_; 
lean_dec(v___y_1742_);
v_tag_1744_ = 1;
struct lean_results_1 _res = {v_a_1740_, v_tag_1744_};
return _res;
}
else
{
uint8_t v_tag_1745_; 
lean_dec(v_a_1740_);
v_tag_1745_ = 1;
struct lean_results_1 _res = {v___y_1742_, v_tag_1745_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0___redArg___boxed(lean_object* v_x_1746_, lean_object* v_mkInfoTree_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_, lean_object* v___y_1751_, lean_object* v___y_1752_, lean_object* v___y_1753_, lean_object* v___y_1754_, lean_object* v___y_1755_, lean_object* v___y_1756_){
_start:
{
lean_object* v_res_1757_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0___redArg(v_x_1746_, v_mkInfoTree_1747_, v___y_1748_, v___y_1749_, v___y_1750_, v___y_1751_, v___y_1752_, v___y_1753_, v___y_1754_, v___y_1755_);
v_res_1757_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1757_, 0, _res.v0);
}
lean_dec(v___y_1755_);
lean_dec_ref(v___y_1754_);
lean_dec(v___y_1753_);
lean_dec_ref(v___y_1752_);
lean_dec(v___y_1751_);
lean_dec_ref(v___y_1750_);
lean_dec(v___y_1749_);
lean_dec_ref(v___y_1748_);
return v_res_1757_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__0(lean_object* v_id_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_, lean_object* v___y_1763_, lean_object* v___y_1764_, lean_object* v___y_1765_, lean_object* v___y_1766_){
_start:
{
return l_Lean_Elab_Term_isLocalIdent_x3f(v_id_1758_, v___y_1761_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_, v___y_1766_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__0___boxed(lean_object* v_id_1770_, lean_object* v___y_1771_, lean_object* v___y_1772_, lean_object* v___y_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_){
_start:
{
lean_object* v_res_1780_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__0(v_id_1770_, v___y_1771_, v___y_1772_, v___y_1773_, v___y_1774_, v___y_1775_, v___y_1776_, v___y_1777_, v___y_1778_);
v_res_1780_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1780_, 0, _res.v0);
}
lean_dec(v___y_1778_);
lean_dec_ref(v___y_1777_);
lean_dec(v___y_1776_);
lean_dec_ref(v___y_1775_);
lean_dec(v___y_1774_);
lean_dec_ref(v___y_1773_);
lean_dec(v___y_1772_);
lean_dec_ref(v___y_1771_);
return v_res_1780_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1782_; lean_object* v___x_1783_; 
v___x_1782_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__1___closed__0));
v___x_1783_ = l_Lean_stringToMessageData(v___x_1782_);
return v___x_1783_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__1___closed__3(void){
_start:
{
lean_object* v___x_1785_; lean_object* v___x_1786_; 
v___x_1785_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__1___closed__2));
v___x_1786_ = l_Lean_stringToMessageData(v___x_1785_);
return v___x_1786_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__1(lean_object* v_x_1787_, lean_object* v_b_1788_, uint8_t v___y_1789_, lean_object* v___x_1790_, lean_object* v___x_1791_, lean_object* v_id_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_, lean_object* v___y_1799_, lean_object* v___y_1800_){
_start:
{
lean_object* v___f_1802_; lean_object* v___y_1803_; uint8_t v___y_1804_; 
lean_inc(v_id_1792_);
v___f_1802_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__0___boxed), 10, 1);
lean_closure_set(v___f_1802_, 0, v_id_1792_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_withMainContext___redArg(v___f_1802_, v___y_1793_, v___y_1794_, v___y_1795_, v___y_1796_, v___y_1797_, v___y_1798_, v___y_1799_, v___y_1800_);
v___y_1803_ = _res.v0;
v___y_1804_ = _res.v1;
}
if (v___y_1804_ == 0)
{
if (!lean_is_scalar(v___y_1803_))
{
lean_object* v___x_1857_; lean_object* v___x_1858_; 
lean_dec_ref_known(v___y_1803_, 1);
lean_dec(v_id_1792_);
v___x_1857_ = lean_box(v___y_1789_);
lean_inc(v___y_1800_);
lean_inc_ref(v___y_1799_);
lean_inc(v___y_1798_);
lean_inc_ref(v___y_1797_);
lean_inc(v___y_1796_);
lean_inc_ref(v___y_1795_);
lean_inc(v___y_1794_);
lean_inc_ref(v___y_1793_);
v___x_1858_ = lean_apply_12(v_x_1787_, v_b_1788_, v___x_1857_, v___x_1791_, v___y_1793_, v___y_1794_, v___y_1795_, v___y_1796_, v___y_1797_, v___y_1798_, v___y_1799_, v___y_1800_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1858_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1858_);
lean_dec_ref(v___x_1858_);
return _res;
}
else
{
uint8_t v___x_1805_; lean_object* v___y_1806_; uint8_t v___y_1807_; 
v___x_1805_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_saveState___redArg(v___y_1794_, v___y_1796_, v___y_1798_, v___y_1800_);
v___y_1806_ = _res.v0;
v___y_1807_ = _res.v1;
}
if (v___y_1807_ == 0)
{
lean_object* v___y_1808_; uint8_t v___y_1809_; 
lean_inc(v_id_1792_);
{
struct lean_results_1 _res = l_Lean_realizeGlobalConstNoOverload(v_id_1792_, v___y_1799_, v___y_1800_);
v___y_1808_ = _res.v0;
v___y_1809_ = _res.v1;
}
if (v___y_1809_ == 0)
{
lean_object* v___y_1810_; uint8_t v___y_1811_; 
lean_dec(v___y_1806_);
lean_inc(v___y_1808_);
{
struct lean_results_1 _res = l_Lean_Meta_getEqnsFor_x3f(v___y_1808_, v___y_1797_, v___y_1798_, v___y_1799_, v___y_1800_);
v___y_1810_ = _res.v0;
v___y_1811_ = _res.v1;
}
if (v___y_1811_ == 0)
{
if (lean_obj_tag(v___y_1810_) == 1)
{
lean_object* v_val_1812_; lean_object* v___x_1814_; uint8_t v_isShared_1815_; uint8_t v_isSharedCheck_1843_; 
lean_dec(v___x_1791_);
v_val_1812_ = lean_ctor_get(v___y_1810_, 0);
v_isSharedCheck_1843_ = !lean_is_exclusive(v___y_1810_);
if (v_isSharedCheck_1843_ == 0)
{
v___x_1814_ = v___y_1810_;
v_isShared_1815_ = v_isSharedCheck_1843_;
goto v_resetjp_1813_;
}
else
{
lean_inc(v_val_1812_);
lean_dec(v___y_1810_);
v___x_1814_ = lean_box(0);
v_isShared_1815_ = v_isSharedCheck_1843_;
goto v_resetjp_1813_;
}
v_resetjp_1813_:
{
lean_object* v___y_1817_; lean_object* v___x_1832_; uint8_t v___x_1833_; 
v___x_1832_ = lean_array_get_size(v_val_1812_);
v___x_1833_ = lean_nat_dec_eq(v___x_1832_, v___x_1790_);
if (v___x_1833_ == 0)
{
lean_object* v___x_1834_; lean_object* v___x_1835_; lean_object* v___x_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; 
v___x_1834_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__1___closed__1, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__1___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__1___closed__1);
v___x_1835_ = l_Lean_Meta_unfoldThmSuffix;
lean_inc(v___y_1808_);
v___x_1836_ = l_Lean_Name_str___override(v___y_1808_, v___x_1835_);
v___x_1837_ = l_Lean_MessageData_ofName(v___x_1836_);
v___x_1838_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1838_, 0, v___x_1834_);
lean_ctor_set(v___x_1838_, 1, v___x_1837_);
v___x_1839_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__3, &l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__3_once, _init_l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__3);
v___x_1840_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1840_, 0, v___x_1838_);
lean_ctor_set(v___x_1840_, 1, v___x_1839_);
v___x_1841_ = l_Lean_MessageData_hint_x27(v___x_1840_);
v___y_1817_ = v___x_1841_;
goto v___jp_1816_;
}
else
{
lean_object* v___x_1842_; 
v___x_1842_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__1___closed__3, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__1___closed__3_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__1___closed__3);
v___y_1817_ = v___x_1842_;
goto v___jp_1816_;
}
v___jp_1816_:
{
lean_object* v___y_1818_; uint8_t v___y_1819_; 
lean_inc(v___y_1808_);
{
struct lean_results_1 _res = l_Lean_Meta_mkConstWithFreshMVarLevels(v___y_1808_, v___y_1797_, v___y_1798_, v___y_1799_, v___y_1800_);
v___y_1818_ = _res.v0;
v___y_1819_ = _res.v1;
}
if (v___y_1819_ == 0)
{
lean_object* v_lctx_1820_; lean_object* v___x_1822_; 
v_lctx_1820_ = lean_ctor_get(v___y_1797_, 2);
lean_inc_ref(v_lctx_1820_);
if (v_isShared_1815_ == 0)
{
lean_ctor_set(v___x_1814_, 0, v_lctx_1820_);
v___x_1822_ = v___x_1814_;
goto v_reusejp_1821_;
}
else
{
lean_object* v_reuseFailAlloc_1830_; 
v_reuseFailAlloc_1830_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1830_, 0, v_lctx_1820_);
v___x_1822_ = v_reuseFailAlloc_1830_;
goto v_reusejp_1821_;
}
v_reusejp_1821_:
{
lean_object* v___x_1823_; lean_object* v___y_1824_; uint8_t v___y_1825_; 
v___x_1823_ = lean_box(0);
lean_inc(v_id_1792_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_addTermInfo(v_id_1792_, v___y_1818_, v___y_1803_, v___x_1822_, v___x_1823_, v___x_1805_, v___x_1805_, v___x_1805_, v___y_1795_, v___y_1796_, v___y_1797_, v___y_1798_, v___y_1799_, v___y_1800_);
v___y_1824_ = _res.v0;
v___y_1825_ = _res.v1;
}
if (v___y_1825_ == 0)
{
lean_object* v___x_1826_; lean_object* v___y_1827_; uint8_t v___y_1828_; 
lean_dec(v___y_1824_);
v___x_1826_ = lean_array_to_list(v_val_1812_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg(v_x_1787_, v_b_1788_, v___y_1789_, v_id_1792_, v___y_1808_, v___y_1817_, v___x_1826_, v___y_1793_, v___y_1794_, v___y_1795_, v___y_1796_, v___y_1797_, v___y_1798_, v___y_1799_, v___y_1800_);
v___y_1827_ = _res.v0;
v___y_1828_ = _res.v1;
}
lean_dec(v_id_1792_);
struct lean_results_1 _res = {v___y_1827_, v___y_1828_};
return _res;
}
else
{
uint8_t v_tag_1829_; 
lean_dec_ref(v___y_1817_);
lean_dec(v_val_1812_);
lean_dec(v___y_1808_);
lean_dec(v_id_1792_);
lean_dec(v_b_1788_);
lean_dec_ref(v_x_1787_);
v_tag_1829_ = 1;
struct lean_results_1 _res = {v___y_1824_, v_tag_1829_};
return _res;
}
}
}
else
{
uint8_t v_tag_1831_; 
lean_dec_ref(v___y_1817_);
lean_del_object(v___x_1814_);
lean_dec(v_val_1812_);
lean_dec(v___y_1808_);
lean_dec(v_id_1792_);
lean_dec(v_b_1788_);
lean_dec_ref(v_x_1787_);
v_tag_1831_ = 1;
struct lean_results_1 _res = {v___y_1818_, v_tag_1831_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1844_; lean_object* v___x_1845_; 
lean_dec(v___y_1810_);
lean_dec(v___y_1808_);
lean_dec(v_id_1792_);
v___x_1844_ = lean_box(v___y_1789_);
lean_inc(v___y_1800_);
lean_inc_ref(v___y_1799_);
lean_inc(v___y_1798_);
lean_inc_ref(v___y_1797_);
lean_inc(v___y_1796_);
lean_inc_ref(v___y_1795_);
lean_inc(v___y_1794_);
lean_inc_ref(v___y_1793_);
v___x_1845_ = lean_apply_12(v_x_1787_, v_b_1788_, v___x_1844_, v___x_1791_, v___y_1793_, v___y_1794_, v___y_1795_, v___y_1796_, v___y_1797_, v___y_1798_, v___y_1799_, v___y_1800_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1845_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1845_);
lean_dec_ref(v___x_1845_);
return _res;
}
}
else
{
uint8_t v_tag_1846_; 
lean_dec(v___y_1808_);
lean_dec(v_id_1792_);
lean_dec(v___x_1791_);
lean_dec(v_b_1788_);
lean_dec_ref(v_x_1787_);
v_tag_1846_ = 1;
struct lean_results_1 _res = {v___y_1810_, v_tag_1846_};
return _res;
}
}
else
{
uint8_t v___x_1847_; 
lean_dec(v_id_1792_);
v___x_1847_ = l_Lean_Exception_isInterrupt(v___y_1808_);
if (v___x_1847_ == 0)
{
uint8_t v___x_1848_; 
lean_inc(v___y_1808_);
v___x_1848_ = l_Lean_Exception_isRuntime(v___y_1808_);
if (v___x_1848_ == 0)
{
lean_object* v___y_1849_; uint8_t v___y_1850_; 
lean_dec(v___y_1808_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_SavedState_restore___redArg(v___y_1806_, v___x_1848_, v___y_1794_, v___y_1795_, v___y_1796_, v___y_1797_, v___y_1798_, v___y_1799_, v___y_1800_);
v___y_1849_ = _res.v0;
v___y_1850_ = _res.v1;
}
if (v___y_1850_ == 0)
{
lean_object* v___x_1851_; lean_object* v___x_1852_; 
lean_dec(v___y_1849_);
v___x_1851_ = lean_box(v___y_1789_);
lean_inc(v___y_1800_);
lean_inc_ref(v___y_1799_);
lean_inc(v___y_1798_);
lean_inc_ref(v___y_1797_);
lean_inc(v___y_1796_);
lean_inc_ref(v___y_1795_);
lean_inc(v___y_1794_);
lean_inc_ref(v___y_1793_);
v___x_1852_ = lean_apply_12(v_x_1787_, v_b_1788_, v___x_1851_, v___x_1791_, v___y_1793_, v___y_1794_, v___y_1795_, v___y_1796_, v___y_1797_, v___y_1798_, v___y_1799_, v___y_1800_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1852_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1852_);
lean_dec_ref(v___x_1852_);
return _res;
}
else
{
uint8_t v_tag_1853_; 
lean_dec(v___x_1791_);
lean_dec(v_b_1788_);
lean_dec_ref(v_x_1787_);
v_tag_1853_ = 1;
struct lean_results_1 _res = {v___y_1849_, v_tag_1853_};
return _res;
}
}
else
{
uint8_t v_tag_1854_; 
lean_dec(v___y_1806_);
lean_dec(v___x_1791_);
lean_dec(v_b_1788_);
lean_dec_ref(v_x_1787_);
v_tag_1854_ = 1;
struct lean_results_1 _res = {v___y_1808_, v_tag_1854_};
return _res;
}
}
else
{
uint8_t v_tag_1855_; 
lean_dec(v___y_1806_);
lean_dec(v___x_1791_);
lean_dec(v_b_1788_);
lean_dec_ref(v_x_1787_);
v_tag_1855_ = 1;
struct lean_results_1 _res = {v___y_1808_, v_tag_1855_};
return _res;
}
}
}
else
{
uint8_t v_tag_1856_; 
lean_dec(v_id_1792_);
lean_dec(v___x_1791_);
lean_dec(v_b_1788_);
lean_dec_ref(v_x_1787_);
v_tag_1856_ = 1;
struct lean_results_1 _res = {v___y_1806_, v_tag_1856_};
return _res;
}
}
}
else
{
uint8_t v_tag_1859_; 
lean_dec(v_id_1792_);
lean_dec(v___x_1791_);
lean_dec(v_b_1788_);
lean_dec_ref(v_x_1787_);
v_tag_1859_ = 1;
struct lean_results_1 _res = {v___y_1803_, v_tag_1859_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__1___boxed(lean_object* v_x_1860_, lean_object* v_b_1861_, lean_object* v___y_1862_, lean_object* v___x_1863_, lean_object* v___x_1864_, lean_object* v_id_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_, lean_object* v___y_1874_){
_start:
{
uint8_t v___y_14389__boxed_1875_; lean_object* v_res_1876_; 
v___y_14389__boxed_1875_ = lean_unbox(v___y_1862_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__1(v_x_1860_, v_b_1861_, v___y_14389__boxed_1875_, v___x_1863_, v___x_1864_, v_id_1865_, v___y_1866_, v___y_1867_, v___y_1868_, v___y_1869_, v___y_1870_, v___y_1871_, v___y_1872_, v___y_1873_);
v_res_1876_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1876_, 0, _res.v0);
}
lean_dec(v___y_1873_);
lean_dec_ref(v___y_1872_);
lean_dec(v___y_1871_);
lean_dec_ref(v___y_1870_);
lean_dec(v___y_1869_);
lean_dec_ref(v___y_1868_);
lean_dec(v___y_1867_);
lean_dec_ref(v___y_1866_);
lean_dec(v___x_1863_);
return v_res_1876_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__3(lean_object* v_a_1877_, lean_object* v_trees_1878_, lean_object* v___y_1879_, lean_object* v___y_1880_, lean_object* v___y_1881_, lean_object* v___y_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_){
_start:
{
lean_object* v___x_1888_; 
lean_inc(v___y_1886_);
lean_inc_ref(v___y_1885_);
lean_inc(v___y_1884_);
lean_inc_ref(v___y_1883_);
lean_inc(v___y_1882_);
lean_inc_ref(v___y_1881_);
lean_inc(v___y_1880_);
lean_inc_ref(v___y_1879_);
v___x_1888_ = lean_apply_9(v_a_1877_, v___y_1879_, v___y_1880_, v___y_1881_, v___y_1882_, v___y_1883_, v___y_1884_, v___y_1885_, v___y_1886_, lean_box(0));
if (lean_ptr_tag(v___x_1888_) == 0)
{
lean_object* v_a_1889_; lean_object* v___x_1890_; uint8_t v_tag_1891_; 
v_a_1889_ = lean_ctor_get(v___x_1888_, 0);
lean_inc(v_a_1889_);
lean_dec_ref_known(v___x_1888_, 1);
v___x_1890_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1890_, 0, v_a_1889_);
lean_ctor_set(v___x_1890_, 1, v_trees_1878_);
v_tag_1891_ = 0;
struct lean_results_1 _res = {v___x_1890_, v_tag_1891_};
return _res;
}
else
{
lean_object* v_a_1892_; uint8_t v_tag_1893_; 
lean_dec_ref(v_trees_1878_);
v_a_1892_ = lean_ctor_get(v___x_1888_, 0);
lean_inc(v_a_1892_);
lean_dec_ref_known(v___x_1888_, 1);
v_tag_1893_ = 1;
struct lean_results_1 _res = {v_a_1892_, v_tag_1893_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__3___boxed(lean_object* v_a_1894_, lean_object* v_trees_1895_, lean_object* v___y_1896_, lean_object* v___y_1897_, lean_object* v___y_1898_, lean_object* v___y_1899_, lean_object* v___y_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_, lean_object* v___y_1904_){
_start:
{
lean_object* v_res_1905_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__3(v_a_1894_, v_trees_1895_, v___y_1896_, v___y_1897_, v___y_1898_, v___y_1899_, v___y_1900_, v___y_1901_, v___y_1902_, v___y_1903_);
v_res_1905_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1905_, 0, _res.v0);
}
lean_dec(v___y_1903_);
lean_dec_ref(v___y_1902_);
lean_dec(v___y_1901_);
lean_dec_ref(v___y_1900_);
lean_dec(v___y_1899_);
lean_dec_ref(v___y_1898_);
lean_dec(v___y_1897_);
lean_dec_ref(v___y_1896_);
return v_res_1905_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2(lean_object* v___x_1915_, uint8_t v___x_1916_, lean_object* v___x_1917_, lean_object* v_x_1918_, lean_object* v_b_1919_, uint8_t v___y_1920_, lean_object* v___x_1921_, lean_object* v___x_1922_, lean_object* v___f_1923_, lean_object* v___y_1924_, lean_object* v___y_1925_, lean_object* v___y_1926_, lean_object* v___y_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_){
_start:
{
lean_object* v_toCold_1933_; lean_object* v_currRecDepth_1934_; lean_object* v_ref_1935_; uint16_t v_optionFlags_1936_; uint8_t v_suppressElabErrors_1937_; uint8_t v_checkDeprecated_1938_; uint8_t v_isRecordingDeps_1939_; lean_object* v___x_1941_; uint8_t v_isShared_1942_; uint8_t v_isSharedCheck_1957_; 
v_toCold_1933_ = lean_ctor_get(v___y_1930_, 0);
v_currRecDepth_1934_ = lean_ctor_get(v___y_1930_, 1);
v_ref_1935_ = lean_ctor_get(v___y_1930_, 2);
v_optionFlags_1936_ = lean_ctor_get_uint16(v___y_1930_, sizeof(void*)*3);
v_suppressElabErrors_1937_ = lean_ctor_get_uint8(v___y_1930_, sizeof(void*)*3 + 2);
v_checkDeprecated_1938_ = lean_ctor_get_uint8(v___y_1930_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1939_ = lean_ctor_get_uint8(v___y_1930_, sizeof(void*)*3 + 4);
v_isSharedCheck_1957_ = !lean_is_exclusive(v___y_1930_);
if (v_isSharedCheck_1957_ == 0)
{
v___x_1941_ = v___y_1930_;
v_isShared_1942_ = v_isSharedCheck_1957_;
goto v_resetjp_1940_;
}
else
{
lean_inc(v_ref_1935_);
lean_inc(v_currRecDepth_1934_);
lean_inc(v_toCold_1933_);
lean_dec(v___y_1930_);
v___x_1941_ = lean_box(0);
v_isShared_1942_ = v_isSharedCheck_1957_;
goto v_resetjp_1940_;
}
v_resetjp_1940_:
{
lean_object* v_ref_1943_; lean_object* v___x_1945_; 
v_ref_1943_ = l_Lean_replaceRef(v___x_1915_, v_ref_1935_);
lean_dec(v_ref_1935_);
if (v_isShared_1942_ == 0)
{
lean_ctor_set(v___x_1941_, 2, v_ref_1943_);
v___x_1945_ = v___x_1941_;
goto v_reusejp_1944_;
}
else
{
lean_object* v_reuseFailAlloc_1956_; 
v_reuseFailAlloc_1956_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_1956_, 0, v_toCold_1933_);
lean_ctor_set(v_reuseFailAlloc_1956_, 1, v_currRecDepth_1934_);
lean_ctor_set(v_reuseFailAlloc_1956_, 2, v_ref_1943_);
lean_ctor_set_uint16(v_reuseFailAlloc_1956_, sizeof(void*)*3, v_optionFlags_1936_);
lean_ctor_set_uint8(v_reuseFailAlloc_1956_, sizeof(void*)*3 + 2, v_suppressElabErrors_1937_);
lean_ctor_set_uint8(v_reuseFailAlloc_1956_, sizeof(void*)*3 + 3, v_checkDeprecated_1938_);
lean_ctor_set_uint8(v_reuseFailAlloc_1956_, sizeof(void*)*3 + 4, v_isRecordingDeps_1939_);
v___x_1945_ = v_reuseFailAlloc_1956_;
goto v_reusejp_1944_;
}
v_reusejp_1944_:
{
if (v___x_1916_ == 0)
{
lean_object* v___x_1946_; uint8_t v___x_1947_; 
v___x_1946_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___closed__4));
lean_inc(v___x_1917_);
v___x_1947_ = l_Lean_Syntax_isOfKind(v___x_1917_, v___x_1946_);
if (v___x_1947_ == 0)
{
lean_object* v___x_1948_; lean_object* v___x_1949_; 
lean_dec_ref(v___f_1923_);
v___x_1948_ = lean_box(v___y_1920_);
v___x_1949_ = lean_apply_12(v_x_1918_, v_b_1919_, v___x_1948_, v___x_1917_, v___y_1924_, v___y_1925_, v___y_1926_, v___y_1927_, v___y_1928_, v___y_1929_, v___x_1945_, v___y_1931_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1949_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1949_);
lean_dec_ref(v___x_1949_);
return _res;
}
else
{
lean_object* v___x_1950_; uint8_t v___x_1951_; 
v___x_1950_ = l_Lean_Syntax_getArg(v___x_1917_, v___x_1921_);
lean_inc(v___x_1950_);
v___x_1951_ = l_Lean_Syntax_isOfKind(v___x_1950_, v___x_1922_);
if (v___x_1951_ == 0)
{
lean_object* v___x_1952_; lean_object* v___x_1953_; 
lean_dec(v___x_1950_);
lean_dec_ref(v___f_1923_);
v___x_1952_ = lean_box(v___y_1920_);
v___x_1953_ = lean_apply_12(v_x_1918_, v_b_1919_, v___x_1952_, v___x_1917_, v___y_1924_, v___y_1925_, v___y_1926_, v___y_1927_, v___y_1928_, v___y_1929_, v___x_1945_, v___y_1931_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1953_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1953_);
lean_dec_ref(v___x_1953_);
return _res;
}
else
{
lean_object* v___x_1954_; 
lean_dec(v_b_1919_);
lean_dec_ref(v_x_1918_);
lean_dec(v___x_1917_);
v___x_1954_ = lean_apply_10(v___f_1923_, v___x_1950_, v___y_1924_, v___y_1925_, v___y_1926_, v___y_1927_, v___y_1928_, v___y_1929_, v___x_1945_, v___y_1931_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1954_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1954_);
lean_dec_ref(v___x_1954_);
return _res;
}
}
}
else
{
lean_object* v___x_1955_; 
lean_dec(v_b_1919_);
lean_dec_ref(v_x_1918_);
v___x_1955_ = lean_apply_10(v___f_1923_, v___x_1917_, v___y_1924_, v___y_1925_, v___y_1926_, v___y_1927_, v___y_1928_, v___y_1929_, v___x_1945_, v___y_1931_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1955_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1955_);
lean_dec_ref(v___x_1955_);
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___boxed(lean_object** _args){
lean_object* v___x_1958_ = _args[0];
lean_object* v___x_1959_ = _args[1];
lean_object* v___x_1960_ = _args[2];
lean_object* v_x_1961_ = _args[3];
lean_object* v_b_1962_ = _args[4];
lean_object* v___y_1963_ = _args[5];
lean_object* v___x_1964_ = _args[6];
lean_object* v___x_1965_ = _args[7];
lean_object* v___f_1966_ = _args[8];
lean_object* v___y_1967_ = _args[9];
lean_object* v___y_1968_ = _args[10];
lean_object* v___y_1969_ = _args[11];
lean_object* v___y_1970_ = _args[12];
lean_object* v___y_1971_ = _args[13];
lean_object* v___y_1972_ = _args[14];
lean_object* v___y_1973_ = _args[15];
lean_object* v___y_1974_ = _args[16];
lean_object* v___y_1975_ = _args[17];
_start:
{
uint8_t v___x_14609__boxed_1976_; uint8_t v___y_14611__boxed_1977_; lean_object* v_res_1978_; 
v___x_14609__boxed_1976_ = lean_unbox(v___x_1959_);
v___y_14611__boxed_1977_ = lean_unbox(v___y_1963_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2(v___x_1958_, v___x_14609__boxed_1976_, v___x_1960_, v_x_1961_, v_b_1962_, v___y_14611__boxed_1977_, v___x_1964_, v___x_1965_, v___f_1966_, v___y_1967_, v___y_1968_, v___y_1969_, v___y_1970_, v___y_1971_, v___y_1972_, v___y_1973_, v___y_1974_);
v_res_1978_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1978_, 0, _res.v0);
}
lean_dec(v___x_1965_);
lean_dec(v___x_1964_);
lean_dec(v___x_1958_);
return v_res_1978_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg(lean_object* v_upperBound_1985_, lean_object* v_rules_1986_, lean_object* v_x_1987_, lean_object* v_a_1988_, lean_object* v_b_1989_, lean_object* v___y_1990_, lean_object* v___y_1991_, lean_object* v___y_1992_, lean_object* v___y_1993_, lean_object* v___y_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_){
_start:
{
uint8_t v___x_1999_; 
v___x_1999_ = lean_nat_dec_lt(v_a_1988_, v_upperBound_1985_);
if (v___x_1999_ == 0)
{
uint8_t v_tag_2000_; 
lean_dec(v_a_1988_);
lean_dec_ref(v_x_1987_);
v_tag_2000_ = 0;
struct lean_results_1 _res = {v_b_1989_, v_tag_2000_};
return _res;
}
else
{
lean_object* v___x_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; lean_object* v___x_2006_; lean_object* v___y_2008_; uint8_t v___y_2009_; lean_object* v___y_2028_; lean_object* v___x_2038_; lean_object* v___x_2039_; uint8_t v___x_2040_; 
v___x_2001_ = lean_unsigned_to_nat(2u);
v___x_2002_ = lean_box(0);
v___x_2003_ = lean_unsigned_to_nat(1u);
v___x_2004_ = lean_unsigned_to_nat(0u);
v___x_2005_ = lean_nat_mul(v_a_1988_, v___x_2001_);
v___x_2006_ = lean_array_get_borrowed(v___x_2002_, v_rules_1986_, v___x_2005_);
v___x_2038_ = lean_nat_add(v___x_2005_, v___x_2003_);
lean_dec(v___x_2005_);
v___x_2039_ = lean_array_get_size(v_rules_1986_);
v___x_2040_ = lean_nat_dec_lt(v___x_2038_, v___x_2039_);
if (v___x_2040_ == 0)
{
lean_dec(v___x_2038_);
v___y_2028_ = v___x_2002_;
goto v___jp_2027_;
}
else
{
lean_object* v___x_2041_; 
v___x_2041_ = lean_array_fget_borrowed(v_rules_1986_, v___x_2038_);
lean_dec(v___x_2038_);
lean_inc(v___x_2041_);
v___y_2028_ = v___x_2041_;
goto v___jp_2027_;
}
v___jp_2007_:
{
lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___f_2012_; lean_object* v___x_2013_; uint8_t v___x_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v___f_2017_; lean_object* v___y_2018_; uint8_t v___y_2019_; 
v___x_2010_ = l_Lean_Syntax_getArg(v___x_2006_, v___x_2003_);
v___x_2011_ = lean_box(v___y_2009_);
lean_inc_n(v___x_2010_, 2);
lean_inc(v_b_1989_);
lean_inc_ref_n(v_x_1987_, 2);
v___f_2012_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__1___boxed), 15, 5);
lean_closure_set(v___f_2012_, 0, v_x_1987_);
lean_closure_set(v___f_2012_, 1, v_b_1989_);
lean_closure_set(v___f_2012_, 2, v___x_2011_);
lean_closure_set(v___f_2012_, 3, v___x_2003_);
lean_closure_set(v___f_2012_, 4, v___x_2010_);
v___x_2013_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___closed__1));
v___x_2014_ = l_Lean_Syntax_isOfKind(v___x_2010_, v___x_2013_);
v___x_2015_ = lean_box(v___x_2014_);
v___x_2016_ = lean_box(v___y_2009_);
lean_inc(v___x_2006_);
v___f_2017_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__2___boxed), 18, 9);
lean_closure_set(v___f_2017_, 0, v___x_2006_);
lean_closure_set(v___f_2017_, 1, v___x_2015_);
lean_closure_set(v___f_2017_, 2, v___x_2010_);
lean_closure_set(v___f_2017_, 3, v_x_1987_);
lean_closure_set(v___f_2017_, 4, v_b_1989_);
lean_closure_set(v___f_2017_, 5, v___x_2016_);
lean_closure_set(v___f_2017_, 6, v___x_2003_);
lean_closure_set(v___f_2017_, 7, v___x_2013_);
lean_closure_set(v___f_2017_, 8, v___f_2012_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_mkInitialTacticInfo(v___y_2008_, v___y_1990_, v___y_1991_, v___y_1992_, v___y_1993_, v___y_1994_, v___y_1995_, v___y_1996_, v___y_1997_);
v___y_2018_ = _res.v0;
v___y_2019_ = _res.v1;
}
if (v___y_2019_ == 0)
{
lean_object* v___f_2020_; lean_object* v___y_2021_; uint8_t v___y_2022_; 
v___f_2020_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___lam__3___boxed), 11, 1);
lean_closure_set(v___f_2020_, 0, v___y_2018_);
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0___redArg(v___f_2017_, v___f_2020_, v___y_1990_, v___y_1991_, v___y_1992_, v___y_1993_, v___y_1994_, v___y_1995_, v___y_1996_, v___y_1997_);
v___y_2021_ = _res.v0;
v___y_2022_ = _res.v1;
}
if (v___y_2022_ == 0)
{
lean_object* v___x_2023_; 
v___x_2023_ = lean_nat_add(v_a_1988_, v___x_2003_);
lean_dec(v_a_1988_);
v_a_1988_ = v___x_2023_;
v_b_1989_ = v___y_2021_;
goto _start;
}
else
{
lean_dec(v_a_1988_);
lean_dec_ref(v_x_1987_);
struct lean_results_1 _res = {v___y_2021_, v___y_2022_};
return _res;
}
}
else
{
uint8_t v_tag_2026_; 
lean_dec_ref(v___f_2017_);
lean_dec(v_a_1988_);
lean_dec_ref(v_x_1987_);
v_tag_2026_ = 1;
struct lean_results_1 _res = {v___y_2018_, v_tag_2026_};
return _res;
}
}
v___jp_2027_:
{
lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; uint8_t v___x_2036_; 
v___x_2029_ = lean_mk_empty_array_with_capacity(v___x_2001_);
lean_inc(v___x_2006_);
v___x_2030_ = lean_array_push(v___x_2029_, v___x_2006_);
v___x_2031_ = lean_array_push(v___x_2030_, v___y_2028_);
v___x_2032_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___closed__3));
v___x_2033_ = lean_box(2);
v___x_2034_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2034_, 0, v___x_2033_);
lean_ctor_set(v___x_2034_, 1, v___x_2032_);
lean_ctor_set(v___x_2034_, 2, v___x_2031_);
v___x_2035_ = l_Lean_Syntax_getArg(v___x_2006_, v___x_2004_);
v___x_2036_ = l_Lean_Syntax_isNone(v___x_2035_);
lean_dec(v___x_2035_);
if (v___x_2036_ == 0)
{
v___y_2008_ = v___x_2034_;
v___y_2009_ = v___x_1999_;
goto v___jp_2007_;
}
else
{
uint8_t v___x_2037_; 
v___x_2037_ = 0;
v___y_2008_ = v___x_2034_;
v___y_2009_ = v___x_2037_;
goto v___jp_2007_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___boxed(lean_object* v_upperBound_2042_, lean_object* v_rules_2043_, lean_object* v_x_2044_, lean_object* v_a_2045_, lean_object* v_b_2046_, lean_object* v___y_2047_, lean_object* v___y_2048_, lean_object* v___y_2049_, lean_object* v___y_2050_, lean_object* v___y_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_){
_start:
{
lean_object* v_res_2056_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg(v_upperBound_2042_, v_rules_2043_, v_x_2044_, v_a_2045_, v_b_2046_, v___y_2047_, v___y_2048_, v___y_2049_, v___y_2050_, v___y_2051_, v___y_2052_, v___y_2053_, v___y_2054_);
v_res_2056_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2056_, 0, _res.v0);
}
lean_dec(v___y_2054_);
lean_dec_ref(v___y_2053_);
lean_dec(v___y_2052_);
lean_dec_ref(v___y_2051_);
lean_dec(v___y_2050_);
lean_dec_ref(v___y_2049_);
lean_dec(v___y_2048_);
lean_dec_ref(v___y_2047_);
lean_dec_ref(v_rules_2043_);
lean_dec(v_upperBound_2042_);
return v_res_2056_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_foldRWRulesSeq___redArg(lean_object* v_token_2059_, lean_object* v_rwRulesSeqStx_2060_, lean_object* v_init_2061_, lean_object* v_x_2062_, lean_object* v_a_2063_, lean_object* v_a_2064_, lean_object* v_a_2065_, lean_object* v_a_2066_, lean_object* v_a_2067_, lean_object* v_a_2068_, lean_object* v_a_2069_, lean_object* v_a_2070_){
_start:
{
lean_object* v___x_2072_; lean_object* v_lbrak_2073_; lean_object* v___x_2074_; lean_object* v___x_2075_; lean_object* v_rules_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; lean_object* v___x_2083_; lean_object* v___f_2084_; lean_object* v___y_2085_; uint8_t v___y_2086_; 
v___x_2072_ = lean_unsigned_to_nat(0u);
v_lbrak_2073_ = l_Lean_Syntax_getArg(v_rwRulesSeqStx_2060_, v___x_2072_);
v___x_2074_ = lean_unsigned_to_nat(1u);
v___x_2075_ = l_Lean_Syntax_getArg(v_rwRulesSeqStx_2060_, v___x_2074_);
v_rules_2076_ = l_Lean_Syntax_getArgs(v___x_2075_);
lean_dec(v___x_2075_);
v___x_2077_ = lean_unsigned_to_nat(2u);
v___x_2078_ = lean_mk_empty_array_with_capacity(v___x_2077_);
v___x_2079_ = lean_array_push(v___x_2078_, v_token_2059_);
v___x_2080_ = lean_array_push(v___x_2079_, v_lbrak_2073_);
v___x_2081_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg___closed__3));
v___x_2082_ = lean_box(2);
v___x_2083_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2083_, 0, v___x_2082_);
lean_ctor_set(v___x_2083_, 1, v___x_2081_);
lean_ctor_set(v___x_2083_, 2, v___x_2080_);
v___f_2084_ = ((lean_object*)(l_Lean_Elab_Tactic_foldRWRulesSeq___redArg___closed__0));
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_mkInitialTacticInfo(v___x_2083_, v_a_2063_, v_a_2064_, v_a_2065_, v_a_2066_, v_a_2067_, v_a_2068_, v_a_2069_, v_a_2070_);
v___y_2085_ = _res.v0;
v___y_2086_ = _res.v1;
}
if (v___y_2086_ == 0)
{
lean_object* v___f_2087_; lean_object* v___y_2088_; uint8_t v___y_2089_; 
v___f_2087_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_foldRWRulesSeq___redArg___lam__1___boxed), 11, 1);
lean_closure_set(v___f_2087_, 0, v___y_2085_);
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0___redArg(v___f_2084_, v___f_2087_, v_a_2063_, v_a_2064_, v_a_2065_, v_a_2066_, v_a_2067_, v_a_2068_, v_a_2069_, v_a_2070_);
v___y_2088_ = _res.v0;
v___y_2089_ = _res.v1;
}
if (v___y_2089_ == 0)
{
lean_object* v___x_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v___y_2093_; uint8_t v___y_2094_; 
lean_dec(v___y_2088_);
v___x_2090_ = lean_array_get_size(v_rules_2076_);
v___x_2091_ = lean_nat_add(v___x_2090_, v___x_2074_);
v___x_2092_ = lean_nat_shiftr(v___x_2091_, v___x_2074_);
lean_dec(v___x_2091_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg(v___x_2092_, v_rules_2076_, v_x_2062_, v___x_2072_, v_init_2061_, v_a_2063_, v_a_2064_, v_a_2065_, v_a_2066_, v_a_2067_, v_a_2068_, v_a_2069_, v_a_2070_);
v___y_2093_ = _res.v0;
v___y_2094_ = _res.v1;
}
lean_dec_ref(v_rules_2076_);
lean_dec(v___x_2092_);
struct lean_results_1 _res = {v___y_2093_, v___y_2094_};
return _res;
}
else
{
uint8_t v_tag_2095_; 
lean_dec_ref(v_rules_2076_);
lean_dec_ref(v_x_2062_);
lean_dec(v_init_2061_);
v_tag_2095_ = 1;
struct lean_results_1 _res = {v___y_2088_, v_tag_2095_};
return _res;
}
}
else
{
uint8_t v_tag_2096_; 
lean_dec_ref(v_rules_2076_);
lean_dec_ref(v_x_2062_);
lean_dec(v_init_2061_);
v_tag_2096_ = 1;
struct lean_results_1 _res = {v___y_2085_, v_tag_2096_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_foldRWRulesSeq___redArg___boxed(lean_object* v_token_2097_, lean_object* v_rwRulesSeqStx_2098_, lean_object* v_init_2099_, lean_object* v_x_2100_, lean_object* v_a_2101_, lean_object* v_a_2102_, lean_object* v_a_2103_, lean_object* v_a_2104_, lean_object* v_a_2105_, lean_object* v_a_2106_, lean_object* v_a_2107_, lean_object* v_a_2108_, lean_object* v_a_2109_){
_start:
{
lean_object* v_res_2110_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_foldRWRulesSeq___redArg(v_token_2097_, v_rwRulesSeqStx_2098_, v_init_2099_, v_x_2100_, v_a_2101_, v_a_2102_, v_a_2103_, v_a_2104_, v_a_2105_, v_a_2106_, v_a_2107_, v_a_2108_);
v_res_2110_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2110_, 0, _res.v0);
}
lean_dec(v_a_2108_);
lean_dec_ref(v_a_2107_);
lean_dec(v_a_2106_);
lean_dec_ref(v_a_2105_);
lean_dec(v_a_2104_);
lean_dec_ref(v_a_2103_);
lean_dec(v_a_2102_);
lean_dec_ref(v_a_2101_);
lean_dec(v_rwRulesSeqStx_2098_);
return v_res_2110_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_foldRWRulesSeq(lean_object* v_00_u03b1_2111_, lean_object* v_token_2112_, lean_object* v_rwRulesSeqStx_2113_, lean_object* v_init_2114_, lean_object* v_x_2115_, lean_object* v_a_2116_, lean_object* v_a_2117_, lean_object* v_a_2118_, lean_object* v_a_2119_, lean_object* v_a_2120_, lean_object* v_a_2121_, lean_object* v_a_2122_, lean_object* v_a_2123_){
_start:
{
return l_Lean_Elab_Tactic_foldRWRulesSeq___redArg(v_token_2112_, v_rwRulesSeqStx_2113_, v_init_2114_, v_x_2115_, v_a_2116_, v_a_2117_, v_a_2118_, v_a_2119_, v_a_2120_, v_a_2121_, v_a_2122_, v_a_2123_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_foldRWRulesSeq___boxed(lean_object* v_00_u03b1_2127_, lean_object* v_token_2128_, lean_object* v_rwRulesSeqStx_2129_, lean_object* v_init_2130_, lean_object* v_x_2131_, lean_object* v_a_2132_, lean_object* v_a_2133_, lean_object* v_a_2134_, lean_object* v_a_2135_, lean_object* v_a_2136_, lean_object* v_a_2137_, lean_object* v_a_2138_, lean_object* v_a_2139_, lean_object* v_a_2140_){
_start:
{
lean_object* v_res_2141_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_foldRWRulesSeq(v_00_u03b1_2127_, v_token_2128_, v_rwRulesSeqStx_2129_, v_init_2130_, v_x_2131_, v_a_2132_, v_a_2133_, v_a_2134_, v_a_2135_, v_a_2136_, v_a_2137_, v_a_2138_, v_a_2139_);
v_res_2141_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2141_, 0, _res.v0);
}
lean_dec(v_a_2139_);
lean_dec_ref(v_a_2138_);
lean_dec(v_a_2137_);
lean_dec_ref(v_a_2136_);
lean_dec(v_a_2135_);
lean_dec_ref(v_a_2134_);
lean_dec(v_a_2133_);
lean_dec_ref(v_a_2132_);
lean_dec(v_rwRulesSeqStx_2129_);
return v_res_2141_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0_spec__0(lean_object* v___y_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_, lean_object* v___y_2148_, lean_object* v___y_2149_){
_start:
{
return l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0_spec__0___redArg(v___y_2149_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0_spec__0___boxed(lean_object* v___y_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_, lean_object* v___y_2157_, lean_object* v___y_2158_, lean_object* v___y_2159_, lean_object* v___y_2160_, lean_object* v___y_2161_){
_start:
{
lean_object* v_res_2162_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0_spec__0(v___y_2153_, v___y_2154_, v___y_2155_, v___y_2156_, v___y_2157_, v___y_2158_, v___y_2159_, v___y_2160_);
v_res_2162_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2162_, 0, _res.v0);
}
lean_dec(v___y_2160_);
lean_dec_ref(v___y_2159_);
lean_dec(v___y_2158_);
lean_dec_ref(v___y_2157_);
lean_dec(v___y_2156_);
lean_dec_ref(v___y_2155_);
lean_dec(v___y_2154_);
lean_dec_ref(v___y_2153_);
return v_res_2162_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0(lean_object* v_00_u03b1_2163_, lean_object* v_x_2164_, lean_object* v_mkInfoTree_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_, lean_object* v___y_2169_, lean_object* v___y_2170_, lean_object* v___y_2171_, lean_object* v___y_2172_, lean_object* v___y_2173_){
_start:
{
return l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0___redArg(v_x_2164_, v_mkInfoTree_2165_, v___y_2166_, v___y_2167_, v___y_2168_, v___y_2169_, v___y_2170_, v___y_2171_, v___y_2172_, v___y_2173_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0___boxed(lean_object* v_00_u03b1_2177_, lean_object* v_x_2178_, lean_object* v_mkInfoTree_2179_, lean_object* v___y_2180_, lean_object* v___y_2181_, lean_object* v___y_2182_, lean_object* v___y_2183_, lean_object* v___y_2184_, lean_object* v___y_2185_, lean_object* v___y_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_){
_start:
{
lean_object* v_res_2189_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__0(v_00_u03b1_2177_, v_x_2178_, v_mkInfoTree_2179_, v___y_2180_, v___y_2181_, v___y_2182_, v___y_2183_, v___y_2184_, v___y_2185_, v___y_2186_, v___y_2187_);
v_res_2189_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2189_, 0, _res.v0);
}
lean_dec(v___y_2187_);
lean_dec_ref(v___y_2186_);
lean_dec(v___y_2185_);
lean_dec_ref(v___y_2184_);
lean_dec(v___y_2183_);
lean_dec_ref(v___y_2182_);
lean_dec(v___y_2181_);
lean_dec_ref(v___y_2180_);
return v_res_2189_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1(lean_object* v_00_u03b1_2190_, lean_object* v_upperBound_2191_, lean_object* v_rules_2192_, lean_object* v_x_2193_, lean_object* v_inst_2194_, lean_object* v_R_2195_, lean_object* v_a_2196_, lean_object* v_b_2197_, lean_object* v_c_2198_, lean_object* v___y_2199_, lean_object* v___y_2200_, lean_object* v___y_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_, lean_object* v___y_2204_, lean_object* v___y_2205_, lean_object* v___y_2206_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___redArg(v_upperBound_2191_, v_rules_2192_, v_x_2193_, v_a_2196_, v_b_2197_, v___y_2199_, v___y_2200_, v___y_2201_, v___y_2202_, v___y_2203_, v___y_2204_, v___y_2205_, v___y_2206_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1___boxed(lean_object** _args){
lean_object* v_00_u03b1_2210_ = _args[0];
lean_object* v_upperBound_2211_ = _args[1];
lean_object* v_rules_2212_ = _args[2];
lean_object* v_x_2213_ = _args[3];
lean_object* v_inst_2214_ = _args[4];
lean_object* v_R_2215_ = _args[5];
lean_object* v_a_2216_ = _args[6];
lean_object* v_b_2217_ = _args[7];
lean_object* v_c_2218_ = _args[8];
lean_object* v___y_2219_ = _args[9];
lean_object* v___y_2220_ = _args[10];
lean_object* v___y_2221_ = _args[11];
lean_object* v___y_2222_ = _args[12];
lean_object* v___y_2223_ = _args[13];
lean_object* v___y_2224_ = _args[14];
lean_object* v___y_2225_ = _args[15];
lean_object* v___y_2226_ = _args[16];
lean_object* v___y_2227_ = _args[17];
_start:
{
lean_object* v_res_2228_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_foldRWRulesSeq_spec__1(v_00_u03b1_2210_, v_upperBound_2211_, v_rules_2212_, v_x_2213_, v_inst_2214_, v_R_2215_, v_a_2216_, v_b_2217_, v_c_2218_, v___y_2219_, v___y_2220_, v___y_2221_, v___y_2222_, v___y_2223_, v___y_2224_, v___y_2225_, v___y_2226_);
v_res_2228_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2228_, 0, _res.v0);
}
lean_dec(v___y_2226_);
lean_dec_ref(v___y_2225_);
lean_dec(v___y_2224_);
lean_dec_ref(v___y_2223_);
lean_dec(v___y_2222_);
lean_dec_ref(v___y_2221_);
lean_dec(v___y_2220_);
lean_dec_ref(v___y_2219_);
lean_dec_ref(v_rules_2212_);
lean_dec(v_upperBound_2211_);
return v_res_2228_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_withRWRulesSeq___lam__0(lean_object* v_x_2229_, lean_object* v_x_2230_, uint8_t v_symm_2231_, lean_object* v_term_2232_, lean_object* v___y_2233_, lean_object* v___y_2234_, lean_object* v___y_2235_, lean_object* v___y_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_){
_start:
{
lean_object* v___x_2242_; lean_object* v___x_2243_; 
v___x_2242_ = lean_box(v_symm_2231_);
lean_inc(v___y_2240_);
lean_inc_ref(v___y_2239_);
lean_inc(v___y_2238_);
lean_inc_ref(v___y_2237_);
lean_inc(v___y_2236_);
lean_inc_ref(v___y_2235_);
lean_inc(v___y_2234_);
lean_inc_ref(v___y_2233_);
v___x_2243_ = lean_apply_11(v_x_2229_, v___x_2242_, v_term_2232_, v___y_2233_, v___y_2234_, v___y_2235_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2243_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2243_);
lean_dec_ref(v___x_2243_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_withRWRulesSeq___lam__0___boxed(lean_object* v_x_2244_, lean_object* v_x_2245_, lean_object* v_symm_2246_, lean_object* v_term_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_, lean_object* v___y_2254_, lean_object* v___y_2255_, lean_object* v___y_2256_){
_start:
{
uint8_t v_symm_boxed_2257_; lean_object* v_res_2258_; 
v_symm_boxed_2257_ = lean_unbox(v_symm_2246_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_withRWRulesSeq___lam__0(v_x_2244_, v_x_2245_, v_symm_boxed_2257_, v_term_2247_, v___y_2248_, v___y_2249_, v___y_2250_, v___y_2251_, v___y_2252_, v___y_2253_, v___y_2254_, v___y_2255_);
v_res_2258_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2258_, 0, _res.v0);
}
lean_dec(v___y_2255_);
lean_dec_ref(v___y_2254_);
lean_dec(v___y_2253_);
lean_dec_ref(v___y_2252_);
lean_dec(v___y_2251_);
lean_dec_ref(v___y_2250_);
lean_dec(v___y_2249_);
lean_dec_ref(v___y_2248_);
return v_res_2258_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_withRWRulesSeq(lean_object* v_token_2259_, lean_object* v_rwRulesSeqStx_2260_, lean_object* v_x_2261_, lean_object* v_a_2262_, lean_object* v_a_2263_, lean_object* v_a_2264_, lean_object* v_a_2265_, lean_object* v_a_2266_, lean_object* v_a_2267_, lean_object* v_a_2268_, lean_object* v_a_2269_){
_start:
{
lean_object* v___f_2271_; lean_object* v___x_2272_; lean_object* v___y_2273_; uint8_t v___y_2274_; 
v___f_2271_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_withRWRulesSeq___lam__0___boxed), 13, 1);
lean_closure_set(v___f_2271_, 0, v_x_2261_);
v___x_2272_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_foldRWRulesSeq___redArg(v_token_2259_, v_rwRulesSeqStx_2260_, v___x_2272_, v___f_2271_, v_a_2262_, v_a_2263_, v_a_2264_, v_a_2265_, v_a_2266_, v_a_2267_, v_a_2268_, v_a_2269_);
v___y_2273_ = _res.v0;
v___y_2274_ = _res.v1;
}
if (v___y_2274_ == 0)
{
uint8_t v_tag_2275_; 
lean_dec(v___y_2273_);
v_tag_2275_ = 0;
struct lean_results_1 _res = {v___x_2272_, v_tag_2275_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2273_, v___y_2274_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_withRWRulesSeq___boxed(lean_object* v_token_2276_, lean_object* v_rwRulesSeqStx_2277_, lean_object* v_x_2278_, lean_object* v_a_2279_, lean_object* v_a_2280_, lean_object* v_a_2281_, lean_object* v_a_2282_, lean_object* v_a_2283_, lean_object* v_a_2284_, lean_object* v_a_2285_, lean_object* v_a_2286_, lean_object* v_a_2287_){
_start:
{
lean_object* v_res_2288_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_withRWRulesSeq(v_token_2276_, v_rwRulesSeqStx_2277_, v_x_2278_, v_a_2279_, v_a_2280_, v_a_2281_, v_a_2282_, v_a_2283_, v_a_2284_, v_a_2285_, v_a_2286_);
v_res_2288_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2288_, 0, _res.v0);
}
lean_dec(v_a_2286_);
lean_dec_ref(v_a_2285_);
lean_dec(v_a_2284_);
lean_dec_ref(v_a_2283_);
lean_dec(v_a_2282_);
lean_dec_ref(v_a_2281_);
lean_dec(v_a_2280_);
lean_dec_ref(v_a_2279_);
lean_dec(v_rwRulesSeqStx_2277_);
return v_res_2288_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_2289_; lean_object* v___x_2290_; lean_object* v___x_2291_; 
v___x_2289_ = lean_box(0);
v___x_2290_ = l_Lean_Elab_ConfigEval_unsupportedExprExceptionId;
v___x_2291_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2291_, 0, v___x_2290_);
lean_ctor_set(v___x_2291_, 1, v___x_2289_);
return v___x_2291_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr_spec__0___redArg(){
_start:
{
lean_object* v___x_2293_; uint8_t v_tag_2294_; 
v___x_2293_ = lean_obj_once(&l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr_spec__0___redArg___closed__0, &l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr_spec__0___redArg___closed__0);
v_tag_2294_ = 1;
struct lean_results_1 _res = {v___x_2293_, v_tag_2294_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr_spec__0___redArg___boxed(lean_object* v___y_2295_){
_start:
{
lean_object* v_res_2296_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr_spec__0___redArg();
v_res_2296_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2296_, 0, _res.v0);
}
return v_res_2296_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr_spec__0(lean_object* v_00_u03b1_2297_, lean_object* v___y_2298_, lean_object* v___y_2299_, lean_object* v___y_2300_, lean_object* v___y_2301_){
_start:
{
return l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr_spec__0___boxed(lean_object* v_00_u03b1_2305_, lean_object* v___y_2306_, lean_object* v___y_2307_, lean_object* v___y_2308_, lean_object* v___y_2309_, lean_object* v___y_2310_){
_start:
{
lean_object* v_res_2311_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr_spec__0(v_00_u03b1_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_);
v_res_2311_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2311_, 0, _res.v0);
}
lean_dec(v___y_2309_);
lean_dec_ref(v___y_2308_);
lean_dec(v___y_2307_);
lean_dec_ref(v___y_2306_);
return v_res_2311_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr_spec__1___redArg(lean_object* v_msg_2312_, lean_object* v___y_2313_, lean_object* v___y_2314_, lean_object* v___y_2315_, lean_object* v___y_2316_){
_start:
{
lean_object* v_ref_2318_; lean_object* v___y_2319_; uint8_t v___y_2320_; lean_object* v___x_2321_; uint8_t v_tag_2322_; 
v_ref_2318_ = lean_ctor_get(v___y_2315_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3_spec__4_spec__9(v_msg_2312_, v___y_2313_, v___y_2314_, v___y_2315_, v___y_2316_);
v___y_2319_ = _res.v0;
v___y_2320_ = _res.v1;
}
lean_inc(v_ref_2318_);
v___x_2321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2321_, 0, v_ref_2318_);
lean_ctor_set(v___x_2321_, 1, v___y_2319_);
v_tag_2322_ = 1;
struct lean_results_1 _res = {v___x_2321_, v_tag_2322_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr_spec__1___redArg___boxed(lean_object* v_msg_2323_, lean_object* v___y_2324_, lean_object* v___y_2325_, lean_object* v___y_2326_, lean_object* v___y_2327_, lean_object* v___y_2328_){
_start:
{
lean_object* v_res_2329_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr_spec__1___redArg(v_msg_2323_, v___y_2324_, v___y_2325_, v___y_2326_, v___y_2327_);
v_res_2329_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2329_, 0, _res.v0);
}
lean_dec(v___y_2327_);
lean_dec_ref(v___y_2326_);
lean_dec(v___y_2325_);
lean_dec_ref(v___y_2324_);
return v_res_2329_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___lam__0___closed__2(void){
_start:
{
lean_object* v___x_2332_; lean_object* v___x_2333_; 
v___x_2332_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___lam__0___closed__1));
v___x_2333_ = l_Lean_stringToMessageData(v___x_2332_);
return v___x_2333_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___lam__0(lean_object* v___x_2334_, lean_object* v_ctor_2335_, lean_object* v_args_2336_, lean_object* v___y_2337_, lean_object* v___y_2338_, lean_object* v___y_2339_, lean_object* v___y_2340_){
_start:
{
lean_object* v___x_2368_; uint8_t v___x_2369_; 
v___x_2368_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___lam__0___closed__0));
v___x_2369_ = lean_string_dec_eq(v_ctor_2335_, v___x_2368_);
if (v___x_2369_ == 0)
{
return l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr_spec__0___redArg();
}
else
{
lean_object* v___x_2372_; lean_object* v___x_2373_; uint8_t v___x_2374_; 
v___x_2372_ = lean_array_get_size(v_args_2336_);
v___x_2373_ = lean_unsigned_to_nat(4u);
v___x_2374_ = lean_nat_dec_eq(v___x_2372_, v___x_2373_);
if (v___x_2374_ == 0)
{
lean_object* v___x_2375_; lean_object* v___y_2376_; uint8_t v___y_2377_; uint8_t v_tag_2378_; 
v___x_2375_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___lam__0___closed__2, &l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___lam__0___closed__2_once, _init_l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___lam__0___closed__2);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr_spec__1___redArg(v___x_2375_, v___y_2337_, v___y_2338_, v___y_2339_, v___y_2340_);
v___y_2376_ = _res.v0;
v___y_2377_ = _res.v1;
}
v_tag_2378_ = 1;
struct lean_results_1 _res = {v___y_2376_, v_tag_2378_};
return _res;
}
else
{
goto v___jp_2342_;
}
}
v___jp_2342_:
{
lean_object* v___x_2343_; lean_object* v___x_2344_; lean_object* v___y_2345_; uint8_t v___y_2346_; 
v___x_2343_ = lean_unsigned_to_nat(0u);
v___x_2344_ = lean_array_get_borrowed(v___x_2334_, v_args_2336_, v___x_2343_);
lean_inc(v___x_2344_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_instEvalExprTransparencyMode_evalExpr(v___x_2344_, v___y_2337_, v___y_2338_, v___y_2339_, v___y_2340_);
v___y_2345_ = _res.v0;
v___y_2346_ = _res.v1;
}
if (v___y_2346_ == 0)
{
lean_object* v___x_2347_; lean_object* v___x_2348_; lean_object* v___y_2349_; uint8_t v___y_2350_; 
v___x_2347_ = lean_unsigned_to_nat(1u);
v___x_2348_ = lean_array_get_borrowed(v___x_2334_, v_args_2336_, v___x_2347_);
lean_inc(v___x_2348_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(v___x_2348_, v___y_2337_, v___y_2338_, v___y_2339_, v___y_2340_);
v___y_2349_ = _res.v0;
v___y_2350_ = _res.v1;
}
if (v___y_2350_ == 0)
{
lean_object* v___x_2351_; lean_object* v___x_2352_; lean_object* v___y_2353_; uint8_t v___y_2354_; 
v___x_2351_ = lean_unsigned_to_nat(2u);
v___x_2352_ = lean_array_get_borrowed(v___x_2334_, v_args_2336_, v___x_2351_);
lean_inc(v___x_2352_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_instEvalExprOccurrences_evalExpr(v___x_2352_, v___y_2337_, v___y_2338_, v___y_2339_, v___y_2340_);
v___y_2353_ = _res.v0;
v___y_2354_ = _res.v1;
}
if (v___y_2354_ == 0)
{
lean_object* v___x_2355_; lean_object* v___x_2356_; lean_object* v___y_2357_; uint8_t v___y_2358_; 
v___x_2355_ = lean_unsigned_to_nat(3u);
v___x_2356_ = lean_array_get_borrowed(v___x_2334_, v_args_2336_, v___x_2355_);
lean_inc(v___x_2356_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_instEvalExprApplyNewGoals_evalExpr(v___x_2356_, v___y_2337_, v___y_2338_, v___y_2339_, v___y_2340_);
v___y_2357_ = _res.v0;
v___y_2358_ = _res.v1;
}
if (v___y_2358_ == 0)
{
lean_object* v___x_2359_; uint8_t v___x_2360_; uint8_t v___x_2361_; uint8_t v___x_2362_; uint8_t v_tag_2363_; 
v___x_2359_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_2359_, 0, v___y_2353_);
v___x_2360_ = lean_unbox(v___y_2345_);
lean_dec(v___y_2345_);
lean_ctor_set_uint8(v___x_2359_, sizeof(void*)*1, v___x_2360_);
v___x_2361_ = lean_unbox(v___y_2349_);
lean_dec(v___y_2349_);
lean_ctor_set_uint8(v___x_2359_, sizeof(void*)*1 + 1, v___x_2361_);
v___x_2362_ = lean_unbox(v___y_2357_);
lean_dec(v___y_2357_);
lean_ctor_set_uint8(v___x_2359_, sizeof(void*)*1 + 2, v___x_2362_);
v_tag_2363_ = 0;
struct lean_results_1 _res = {v___x_2359_, v_tag_2363_};
return _res;
}
else
{
uint8_t v_tag_2364_; 
lean_dec(v___y_2353_);
lean_dec(v___y_2349_);
lean_dec(v___y_2345_);
v_tag_2364_ = 1;
struct lean_results_1 _res = {v___y_2357_, v_tag_2364_};
return _res;
}
}
else
{
uint8_t v_tag_2365_; 
lean_dec(v___y_2349_);
lean_dec(v___y_2345_);
v_tag_2365_ = 1;
struct lean_results_1 _res = {v___y_2353_, v_tag_2365_};
return _res;
}
}
else
{
uint8_t v_tag_2366_; 
lean_dec(v___y_2345_);
v_tag_2366_ = 1;
struct lean_results_1 _res = {v___y_2349_, v_tag_2366_};
return _res;
}
}
else
{
uint8_t v_tag_2367_; 
v_tag_2367_ = 1;
struct lean_results_1 _res = {v___y_2345_, v_tag_2367_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___lam__0___boxed(lean_object* v___x_2379_, lean_object* v_ctor_2380_, lean_object* v_args_2381_, lean_object* v___y_2382_, lean_object* v___y_2383_, lean_object* v___y_2384_, lean_object* v___y_2385_, lean_object* v___y_2386_){
_start:
{
lean_object* v_res_2387_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___lam__0(v___x_2379_, v_ctor_2380_, v_args_2381_, v___y_2382_, v___y_2383_, v___y_2384_, v___y_2385_);
v_res_2387_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2387_, 0, _res.v0);
}
lean_dec(v___y_2385_);
lean_dec_ref(v___y_2384_);
lean_dec(v___y_2383_);
lean_dec_ref(v___y_2382_);
lean_dec_ref(v_args_2381_);
lean_dec_ref(v_ctor_2380_);
lean_dec_ref(v___x_2379_);
return v_res_2387_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__0(void){
_start:
{
lean_object* v___x_2388_; lean_object* v___f_2389_; 
v___x_2388_ = l_Lean_instInhabitedExpr;
v___f_2389_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___lam__0___boxed), 8, 1);
lean_closure_set(v___f_2389_, 0, v___x_2388_);
return v___f_2389_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr(lean_object* v_a_2398_, lean_object* v_a_2399_, lean_object* v_a_2400_, lean_object* v_a_2401_, lean_object* v_a_2402_){
_start:
{
lean_object* v___f_2404_; lean_object* v___x_2405_; 
v___f_2404_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__0, &l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__0_once, _init_l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__0);
v___x_2405_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__4));
return l_Lean_Elab_ConfigEval_EvalExpr_withSimpleEvalExpr___redArg(v___x_2405_, v___f_2404_, v_a_2398_, v_a_2399_, v_a_2400_, v_a_2401_, v_a_2402_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___boxed(lean_object* v_a_2408_, lean_object* v_a_2409_, lean_object* v_a_2410_, lean_object* v_a_2411_, lean_object* v_a_2412_, lean_object* v_a_2413_){
_start:
{
lean_object* v_res_2414_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr(v_a_2408_, v_a_2409_, v_a_2410_, v_a_2411_, v_a_2412_);
v_res_2414_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2414_, 0, _res.v0);
}
lean_dec(v_a_2412_);
lean_dec_ref(v_a_2411_);
lean_dec(v_a_2410_);
lean_dec_ref(v_a_2409_);
return v_res_2414_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr_spec__1(lean_object* v_00_u03b1_2415_, lean_object* v_msg_2416_, lean_object* v___y_2417_, lean_object* v___y_2418_, lean_object* v___y_2419_, lean_object* v___y_2420_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr_spec__1___redArg(v_msg_2416_, v___y_2417_, v___y_2418_, v___y_2419_, v___y_2420_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr_spec__1___boxed(lean_object* v_00_u03b1_2424_, lean_object* v_msg_2425_, lean_object* v___y_2426_, lean_object* v___y_2427_, lean_object* v___y_2428_, lean_object* v___y_2429_, lean_object* v___y_2430_){
_start:
{
lean_object* v_res_2431_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr_spec__1(v_00_u03b1_2424_, v_msg_2425_, v___y_2426_, v___y_2427_, v___y_2428_, v___y_2429_);
v_res_2431_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2431_, 0, _res.v0);
}
lean_dec(v___y_2429_);
lean_dec_ref(v___y_2428_);
lean_dec(v___y_2427_);
lean_dec_ref(v___y_2426_);
return v_res_2431_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig___closed__1(void){
_start:
{
lean_object* v___x_2433_; lean_object* v___x_2434_; lean_object* v___x_2435_; 
v___x_2433_ = lean_box(0);
v___x_2434_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__4));
v___x_2435_ = l_Lean_Expr_const___override(v___x_2434_, v___x_2433_);
return v___x_2435_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig___closed__2(void){
_start:
{
lean_object* v___x_2436_; lean_object* v___x_2437_; 
v___x_2436_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig___closed__1, &l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig___closed__1_once, _init_l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig___closed__1);
v___x_2437_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2437_, 0, v___x_2436_);
return v___x_2437_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig___closed__3(void){
_start:
{
lean_object* v___x_2438_; lean_object* v___x_2439_; lean_object* v___x_2440_; 
v___x_2438_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig___closed__2, &l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig___closed__2_once, _init_l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig___closed__2);
v___x_2439_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig___closed__0));
v___x_2440_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2440_, 0, v___x_2439_);
lean_ctor_set(v___x_2440_, 1, v___x_2438_);
return v___x_2440_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig(void){
_start:
{
lean_object* v___x_2441_; 
v___x_2441_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig___closed__3, &l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig___closed__3_once, _init_l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig___closed__3);
return v___x_2441_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11(lean_object* v_x_2449_, lean_object* v_x_2450_){
_start:
{
if (!lean_is_scalar(v_x_2450_))
{
lean_object* v_head_2451_; lean_object* v_tail_2452_; lean_object* v___x_2454_; uint8_t v_isShared_2455_; uint8_t v_isSharedCheck_2474_; 
v_head_2451_ = lean_ctor_get(v_x_2450_, 0);
v_tail_2452_ = lean_ctor_get(v_x_2450_, 1);
v_isSharedCheck_2474_ = !lean_is_exclusive(v_x_2450_);
if (v_isSharedCheck_2474_ == 0)
{
v___x_2454_ = v_x_2450_;
v_isShared_2455_ = v_isSharedCheck_2474_;
goto v_resetjp_2453_;
}
else
{
lean_inc(v_tail_2452_);
lean_inc(v_head_2451_);
lean_dec(v_x_2450_);
v___x_2454_ = lean_box(0);
v_isShared_2455_ = v_isSharedCheck_2474_;
goto v_resetjp_2453_;
}
v_resetjp_2453_:
{
lean_object* v_before_2456_; lean_object* v___x_2458_; uint8_t v_isShared_2459_; uint8_t v_isSharedCheck_2472_; 
v_before_2456_ = lean_ctor_get(v_head_2451_, 0);
v_isSharedCheck_2472_ = !lean_is_exclusive(v_head_2451_);
if (v_isSharedCheck_2472_ == 0)
{
lean_object* v_unused_2473_; 
v_unused_2473_ = lean_ctor_get(v_head_2451_, 1);
lean_dec(v_unused_2473_);
v___x_2458_ = v_head_2451_;
v_isShared_2459_ = v_isSharedCheck_2472_;
goto v_resetjp_2457_;
}
else
{
lean_inc(v_before_2456_);
lean_dec(v_head_2451_);
v___x_2458_ = lean_box(0);
v_isShared_2459_ = v_isSharedCheck_2472_;
goto v_resetjp_2457_;
}
v_resetjp_2457_:
{
lean_object* v___x_2460_; lean_object* v___x_2462_; 
v___x_2460_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__0));
if (v_isShared_2459_ == 0)
{
lean_ctor_set_tag(v___x_2458_, 8);
lean_ctor_set(v___x_2458_, 1, v___x_2460_);
lean_ctor_set(v___x_2458_, 0, v_x_2449_);
v___x_2462_ = v___x_2458_;
goto v_reusejp_2461_;
}
else
{
lean_object* v_reuseFailAlloc_2471_; 
v_reuseFailAlloc_2471_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2471_, 0, v_x_2449_);
lean_ctor_set(v_reuseFailAlloc_2471_, 1, v___x_2460_);
v___x_2462_ = v_reuseFailAlloc_2471_;
goto v_reusejp_2461_;
}
v_reusejp_2461_:
{
lean_object* v___x_2463_; lean_object* v___x_2465_; 
v___x_2463_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__3));
if (v_isShared_2455_ == 0)
{
lean_ctor_set_tag(v___x_2454_, 8);
lean_ctor_set(v___x_2454_, 1, v___x_2463_);
lean_ctor_set(v___x_2454_, 0, v___x_2462_);
v___x_2465_ = v___x_2454_;
goto v_reusejp_2464_;
}
else
{
lean_object* v_reuseFailAlloc_2470_; 
v_reuseFailAlloc_2470_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2470_, 0, v___x_2462_);
lean_ctor_set(v_reuseFailAlloc_2470_, 1, v___x_2463_);
v___x_2465_ = v_reuseFailAlloc_2470_;
goto v_reusejp_2464_;
}
v_reusejp_2464_:
{
lean_object* v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; 
v___x_2466_ = l_Lean_MessageData_ofSyntax(v_before_2456_);
v___x_2467_ = l_Lean_indentD(v___x_2466_);
v___x_2468_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2468_, 0, v___x_2465_);
lean_ctor_set(v___x_2468_, 1, v___x_2467_);
v_x_2449_ = v___x_2468_;
v_x_2450_ = v_tail_2452_;
goto _start;
}
}
}
}
}
else
{
return v_x_2449_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__10(lean_object* v_opts_2475_, lean_object* v_opt_2476_){
_start:
{
lean_object* v_name_2477_; lean_object* v_defValue_2478_; lean_object* v_map_2479_; lean_object* v___x_2480_; 
v_name_2477_ = lean_ctor_get(v_opt_2476_, 0);
v_defValue_2478_ = lean_ctor_get(v_opt_2476_, 1);
v_map_2479_ = lean_ctor_get(v_opts_2475_, 0);
v___x_2480_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2479_, v_name_2477_);
if (!lean_is_scalar(v___x_2480_))
{
lean_object* v_val_2482_; 
v_val_2482_ = lean_ctor_get(v___x_2480_, 0);
lean_inc(v_val_2482_);
lean_dec_ref_known(v___x_2480_, 1);
if (lean_obj_tag(v_val_2482_) == 1)
{
uint8_t v_v_2483_; 
v_v_2483_ = lean_ctor_get_uint8(v_val_2482_, 0);
lean_dec_ref_known(v_val_2482_, 0);
return v_v_2483_;
}
else
{
uint8_t v___x_2484_; 
lean_dec(v_val_2482_);
v___x_2484_ = lean_unbox(v_defValue_2478_);
return v___x_2484_;
}
}
else
{
uint8_t v___x_2481_; 
v___x_2481_ = lean_unbox(v_defValue_2478_);
return v___x_2481_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__10___boxed(lean_object* v_opts_2485_, lean_object* v_opt_2486_){
_start:
{
uint8_t v_res_2487_; lean_object* v_r_2488_; 
v_res_2487_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__10(v_opts_2485_, v_opt_2486_);
lean_dec_ref(v_opt_2486_);
lean_dec_ref(v_opts_2485_);
v_r_2488_ = lean_box(v_res_2487_);
return v_r_2488_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg(lean_object* v_msgData_2494_, lean_object* v_macroStack_2495_, lean_object* v___y_2496_){
_start:
{
lean_object* v___x_2498_; lean_object* v___x_2499_; uint8_t v___x_2500_; 
v___x_2498_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2496_);
v___x_2499_ = l_Lean_Elab_pp_macroStack;
v___x_2500_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__10(v___x_2498_, v___x_2499_);
lean_dec_ref(v___x_2498_);
if (v___x_2500_ == 0)
{
uint8_t v_tag_2501_; 
lean_dec(v_macroStack_2495_);
v_tag_2501_ = 0;
struct lean_results_1 _res = {v_msgData_2494_, v_tag_2501_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_2495_))
{
lean_object* v_head_2503_; lean_object* v_after_2504_; lean_object* v___x_2506_; uint8_t v_isShared_2507_; uint8_t v_isSharedCheck_2519_; 
v_head_2503_ = lean_ctor_get(v_macroStack_2495_, 0);
lean_inc(v_head_2503_);
v_after_2504_ = lean_ctor_get(v_head_2503_, 1);
v_isSharedCheck_2519_ = !lean_is_exclusive(v_head_2503_);
if (v_isSharedCheck_2519_ == 0)
{
lean_object* v_unused_2520_; 
v_unused_2520_ = lean_ctor_get(v_head_2503_, 0);
lean_dec(v_unused_2520_);
v___x_2506_ = v_head_2503_;
v_isShared_2507_ = v_isSharedCheck_2519_;
goto v_resetjp_2505_;
}
else
{
lean_inc(v_after_2504_);
lean_dec(v_head_2503_);
v___x_2506_ = lean_box(0);
v_isShared_2507_ = v_isSharedCheck_2519_;
goto v_resetjp_2505_;
}
v_resetjp_2505_:
{
lean_object* v___x_2508_; lean_object* v___x_2510_; 
v___x_2508_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__0));
if (v_isShared_2507_ == 0)
{
lean_ctor_set_tag(v___x_2506_, 8);
lean_ctor_set(v___x_2506_, 1, v___x_2508_);
lean_ctor_set(v___x_2506_, 0, v_msgData_2494_);
v___x_2510_ = v___x_2506_;
goto v_reusejp_2509_;
}
else
{
lean_object* v_reuseFailAlloc_2518_; 
v_reuseFailAlloc_2518_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2518_, 0, v_msgData_2494_);
lean_ctor_set(v_reuseFailAlloc_2518_, 1, v___x_2508_);
v___x_2510_ = v_reuseFailAlloc_2518_;
goto v_reusejp_2509_;
}
v_reusejp_2509_:
{
lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; lean_object* v_msgData_2515_; lean_object* v___x_2516_; uint8_t v_tag_2517_; 
v___x_2511_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg___closed__2));
v___x_2512_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2512_, 0, v___x_2510_);
lean_ctor_set(v___x_2512_, 1, v___x_2511_);
v___x_2513_ = l_Lean_MessageData_ofSyntax(v_after_2504_);
v___x_2514_ = l_Lean_indentD(v___x_2513_);
v_msgData_2515_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_2515_, 0, v___x_2512_);
lean_ctor_set(v_msgData_2515_, 1, v___x_2514_);
v___x_2516_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11(v_msgData_2515_, v_macroStack_2495_);
v_tag_2517_ = 0;
struct lean_results_1 _res = {v___x_2516_, v_tag_2517_};
return _res;
}
}
}
else
{
uint8_t v_tag_2502_; 
v_tag_2502_ = 0;
struct lean_results_1 _res = {v_msgData_2494_, v_tag_2502_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg___boxed(lean_object* v_msgData_2521_, lean_object* v_macroStack_2522_, lean_object* v___y_2523_, lean_object* v___y_2524_){
_start:
{
lean_object* v_res_2525_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg(v_msgData_2521_, v_macroStack_2522_, v___y_2523_);
v_res_2525_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2525_, 0, _res.v0);
}
lean_dec_ref(v___y_2523_);
return v_res_2525_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7___redArg(lean_object* v_msg_2526_, lean_object* v___y_2527_, lean_object* v___y_2528_, lean_object* v___y_2529_, lean_object* v___y_2530_, lean_object* v___y_2531_, lean_object* v___y_2532_){
_start:
{
lean_object* v_ref_2534_; lean_object* v_macroStack_2535_; lean_object* v___x_2536_; lean_object* v___y_2537_; uint8_t v___y_2538_; lean_object* v___y_2539_; uint8_t v___y_2540_; lean_object* v___x_2541_; uint8_t v_tag_2542_; 
v_ref_2534_ = lean_ctor_get(v___y_2531_, 2);
v_macroStack_2535_ = lean_ctor_get(v___y_2527_, 1);
v___x_2536_ = l_Lean_Elab_getBetterRef(v_ref_2534_, v_macroStack_2535_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabRewrite_spec__3_spec__4_spec__9(v_msg_2526_, v___y_2529_, v___y_2530_, v___y_2531_, v___y_2532_);
v___y_2537_ = _res.v0;
v___y_2538_ = _res.v1;
}
lean_inc(v_macroStack_2535_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg(v___y_2537_, v_macroStack_2535_, v___y_2531_);
v___y_2539_ = _res.v0;
v___y_2540_ = _res.v1;
}
v___x_2541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2541_, 0, v___x_2536_);
lean_ctor_set(v___x_2541_, 1, v___y_2539_);
v_tag_2542_ = 1;
struct lean_results_1 _res = {v___x_2541_, v_tag_2542_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7___redArg___boxed(lean_object* v_msg_2543_, lean_object* v___y_2544_, lean_object* v___y_2545_, lean_object* v___y_2546_, lean_object* v___y_2547_, lean_object* v___y_2548_, lean_object* v___y_2549_, lean_object* v___y_2550_){
_start:
{
lean_object* v_res_2551_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7___redArg(v_msg_2543_, v___y_2544_, v___y_2545_, v___y_2546_, v___y_2547_, v___y_2548_, v___y_2549_);
v_res_2551_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2551_, 0, _res.v0);
}
lean_dec(v___y_2549_);
lean_dec_ref(v___y_2548_);
lean_dec(v___y_2547_);
lean_dec_ref(v___y_2546_);
lean_dec(v___y_2545_);
lean_dec_ref(v___y_2544_);
return v_res_2551_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__6___redArg(lean_object* v_e_2552_, lean_object* v___y_2553_){
_start:
{
uint8_t v___x_2555_; 
v___x_2555_ = l_Lean_Expr_hasMVar(v_e_2552_);
if (v___x_2555_ == 0)
{
uint8_t v_tag_2556_; 
v_tag_2556_ = 0;
struct lean_results_1 _res = {v_e_2552_, v_tag_2556_};
return _res;
}
else
{
lean_object* v___x_2557_; lean_object* v_mctx_2558_; lean_object* v___x_2559_; lean_object* v_fst_2560_; lean_object* v_snd_2561_; lean_object* v___x_2562_; lean_object* v_cache_2563_; lean_object* v_zetaDeltaFVarIds_2564_; lean_object* v_postponed_2565_; lean_object* v_diag_2566_; lean_object* v___x_2568_; uint8_t v_isShared_2569_; uint8_t v_isSharedCheck_2575_; 
v___x_2557_ = lean_st_ref_get(v___y_2553_);
v_mctx_2558_ = lean_ctor_get(v___x_2557_, 0);
lean_inc_ref(v_mctx_2558_);
lean_dec(v___x_2557_);
v___x_2559_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_2552_, v_mctx_2558_);
v_fst_2560_ = lean_ctor_get(v___x_2559_, 0);
lean_inc(v_fst_2560_);
v_snd_2561_ = lean_ctor_get(v___x_2559_, 1);
lean_inc(v_snd_2561_);
lean_dec_ref(v___x_2559_);
v___x_2562_ = lean_st_ref_take(v___y_2553_);
v_cache_2563_ = lean_ctor_get(v___x_2562_, 1);
v_zetaDeltaFVarIds_2564_ = lean_ctor_get(v___x_2562_, 2);
v_postponed_2565_ = lean_ctor_get(v___x_2562_, 3);
v_diag_2566_ = lean_ctor_get(v___x_2562_, 4);
v_isSharedCheck_2575_ = !lean_is_exclusive(v___x_2562_);
if (v_isSharedCheck_2575_ == 0)
{
lean_object* v_unused_2576_; 
v_unused_2576_ = lean_ctor_get(v___x_2562_, 0);
lean_dec(v_unused_2576_);
v___x_2568_ = v___x_2562_;
v_isShared_2569_ = v_isSharedCheck_2575_;
goto v_resetjp_2567_;
}
else
{
lean_inc(v_diag_2566_);
lean_inc(v_postponed_2565_);
lean_inc(v_zetaDeltaFVarIds_2564_);
lean_inc(v_cache_2563_);
lean_dec(v___x_2562_);
v___x_2568_ = lean_box(0);
v_isShared_2569_ = v_isSharedCheck_2575_;
goto v_resetjp_2567_;
}
v_resetjp_2567_:
{
lean_object* v___x_2571_; 
if (v_isShared_2569_ == 0)
{
lean_ctor_set(v___x_2568_, 0, v_snd_2561_);
v___x_2571_ = v___x_2568_;
goto v_reusejp_2570_;
}
else
{
lean_object* v_reuseFailAlloc_2574_; 
v_reuseFailAlloc_2574_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2574_, 0, v_snd_2561_);
lean_ctor_set(v_reuseFailAlloc_2574_, 1, v_cache_2563_);
lean_ctor_set(v_reuseFailAlloc_2574_, 2, v_zetaDeltaFVarIds_2564_);
lean_ctor_set(v_reuseFailAlloc_2574_, 3, v_postponed_2565_);
lean_ctor_set(v_reuseFailAlloc_2574_, 4, v_diag_2566_);
v___x_2571_ = v_reuseFailAlloc_2574_;
goto v_reusejp_2570_;
}
v_reusejp_2570_:
{
lean_object* v___x_2572_; uint8_t v_tag_2573_; 
v___x_2572_ = lean_st_ref_put(v___y_2553_, v___x_2571_);
v_tag_2573_ = 0;
struct lean_results_1 _res = {v_fst_2560_, v_tag_2573_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__6___redArg___boxed(lean_object* v_e_2577_, lean_object* v___y_2578_, lean_object* v___y_2579_){
_start:
{
lean_object* v_res_2580_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__6___redArg(v_e_2577_, v___y_2578_);
v_res_2580_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2580_, 0, _res.v0);
}
lean_dec(v___y_2578_);
return v_res_2580_;
}
}
static lean_object* _init_l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__8___redArg___closed__0(void){
_start:
{
lean_object* v___x_2581_; lean_object* v___x_2582_; lean_object* v___x_2583_; 
v___x_2581_ = lean_box(0);
v___x_2582_ = l_Lean_Elab_abortTermExceptionId;
v___x_2583_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2583_, 0, v___x_2582_);
lean_ctor_set(v___x_2583_, 1, v___x_2581_);
return v___x_2583_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__8___redArg(){
_start:
{
lean_object* v___x_2585_; uint8_t v_tag_2586_; 
v___x_2585_ = lean_obj_once(&l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__8___redArg___closed__0, &l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__8___redArg___closed__0_once, _init_l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__8___redArg___closed__0);
v_tag_2586_ = 1;
struct lean_results_1 _res = {v___x_2585_, v_tag_2586_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__8___redArg___boxed(lean_object* v___y_2587_){
_start:
{
lean_object* v_res_2588_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__8___redArg();
v_res_2588_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2588_, 0, _res.v0);
}
return v_res_2588_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__2(void){
_start:
{
lean_object* v___x_2594_; lean_object* v___x_2595_; lean_object* v___x_2596_; 
v___x_2594_ = lean_box(0);
v___x_2595_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__1));
v___x_2596_ = l_Lean_Expr_const___override(v___x_2595_, v___x_2594_);
return v___x_2596_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__3(void){
_start:
{
lean_object* v___x_2597_; lean_object* v_ty_x3f_2598_; 
v___x_2597_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__2, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__2_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__2);
v_ty_x3f_2598_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_ty_x3f_2598_, 0, v___x_2597_);
return v_ty_x3f_2598_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__5(void){
_start:
{
lean_object* v___x_2600_; lean_object* v___x_2601_; 
v___x_2600_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__4));
v___x_2601_ = l_Lean_stringToMessageData(v___x_2600_);
return v___x_2601_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__6(void){
_start:
{
lean_object* v___x_2602_; lean_object* v___x_2603_; 
v___x_2602_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__2, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__2_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__2);
v___x_2603_ = l_Lean_MessageData_ofExpr(v___x_2602_);
return v___x_2603_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__7(void){
_start:
{
lean_object* v___x_2604_; lean_object* v___x_2605_; lean_object* v___x_2606_; 
v___x_2604_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__6, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__6_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__6);
v___x_2605_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__5, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__5_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__5);
v___x_2606_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2606_, 0, v___x_2605_);
lean_ctor_set(v___x_2606_, 1, v___x_2604_);
return v___x_2606_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__8(void){
_start:
{
lean_object* v___x_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; 
v___x_2607_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__3, &l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__3_once, _init_l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__3);
v___x_2608_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__7, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__7_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__7);
v___x_2609_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2609_, 0, v___x_2608_);
lean_ctor_set(v___x_2609_, 1, v___x_2607_);
return v___x_2609_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__10(void){
_start:
{
lean_object* v___x_2611_; lean_object* v___x_2612_; 
v___x_2611_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__9));
v___x_2612_ = l_Lean_stringToMessageData(v___x_2611_);
return v___x_2612_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__12(void){
_start:
{
lean_object* v___x_2614_; lean_object* v___x_2615_; 
v___x_2614_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__11));
v___x_2615_ = l_Lean_stringToMessageData(v___x_2614_);
return v___x_2615_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4(lean_object* v_stx_2616_, lean_object* v_a_2617_, lean_object* v_a_2618_, lean_object* v_a_2619_, lean_object* v_a_2620_, lean_object* v_a_2621_, lean_object* v_a_2622_){
_start:
{
lean_object* v_ty_x3f_2624_; uint8_t v___x_2625_; lean_object* v___x_2626_; lean_object* v___x_2627_; lean_object* v___x_2628_; lean_object* v___x_2629_; lean_object* v_toCold_2630_; lean_object* v_currRecDepth_2631_; lean_object* v_ref_2632_; uint16_t v_optionFlags_2633_; uint8_t v_suppressElabErrors_2634_; uint8_t v_checkDeprecated_2635_; uint8_t v_isRecordingDeps_2636_; uint8_t v___x_2637_; lean_object* v_ref_2638_; lean_object* v___x_2639_; lean_object* v___y_2640_; uint8_t v___y_2641_; 
v_ty_x3f_2624_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__3, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__3_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__3);
v___x_2625_ = 1;
v___x_2626_ = lean_box(0);
v___x_2627_ = lean_box(v___x_2625_);
v___x_2628_ = lean_box(v___x_2625_);
lean_inc(v_stx_2616_);
v___x_2629_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_elabTermEnsuringType___boxed), 12, 5);
lean_closure_set(v___x_2629_, 0, v_stx_2616_);
lean_closure_set(v___x_2629_, 1, v_ty_x3f_2624_);
lean_closure_set(v___x_2629_, 2, v___x_2627_);
lean_closure_set(v___x_2629_, 3, v___x_2628_);
lean_closure_set(v___x_2629_, 4, v___x_2626_);
v_toCold_2630_ = lean_ctor_get(v_a_2621_, 0);
v_currRecDepth_2631_ = lean_ctor_get(v_a_2621_, 1);
v_ref_2632_ = lean_ctor_get(v_a_2621_, 2);
v_optionFlags_2633_ = lean_ctor_get_uint16(v_a_2621_, sizeof(void*)*3);
v_suppressElabErrors_2634_ = lean_ctor_get_uint8(v_a_2621_, sizeof(void*)*3 + 2);
v_checkDeprecated_2635_ = lean_ctor_get_uint8(v_a_2621_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2636_ = lean_ctor_get_uint8(v_a_2621_, sizeof(void*)*3 + 4);
v___x_2637_ = 1;
v_ref_2638_ = l_Lean_replaceRef(v_stx_2616_, v_ref_2632_);
lean_dec(v_stx_2616_);
lean_inc(v_currRecDepth_2631_);
lean_inc_ref(v_toCold_2630_);
v___x_2639_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2639_, 0, v_toCold_2630_);
lean_ctor_set(v___x_2639_, 1, v_currRecDepth_2631_);
lean_ctor_set(v___x_2639_, 2, v_ref_2638_);
lean_ctor_set_uint16(v___x_2639_, sizeof(void*)*3, v_optionFlags_2633_);
lean_ctor_set_uint8(v___x_2639_, sizeof(void*)*3 + 2, v_suppressElabErrors_2634_);
lean_ctor_set_uint8(v___x_2639_, sizeof(void*)*3 + 3, v_checkDeprecated_2635_);
lean_ctor_set_uint8(v___x_2639_, sizeof(void*)*3 + 4, v_isRecordingDeps_2636_);
{
struct lean_results_1 _res = l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_box(0), v___x_2629_, v___x_2637_, v_a_2617_, v_a_2618_, v_a_2619_, v_a_2620_, v___x_2639_, v_a_2622_);
v___y_2640_ = _res.v0;
v___y_2641_ = _res.v1;
}
if (v___y_2641_ == 0)
{
lean_object* v___y_2642_; uint8_t v___y_2643_; lean_object* v___y_2645_; lean_object* v___y_2646_; lean_object* v___y_2647_; lean_object* v___y_2648_; lean_object* v___y_2649_; lean_object* v___y_2650_; lean_object* v___y_2674_; lean_object* v___y_2675_; lean_object* v___y_2676_; lean_object* v___y_2677_; lean_object* v___y_2678_; lean_object* v___y_2679_; lean_object* v___y_2691_; lean_object* v___y_2692_; lean_object* v___y_2693_; lean_object* v___y_2694_; lean_object* v___y_2695_; lean_object* v___y_2696_; uint8_t v___x_2703_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__6___redArg(v___y_2640_, v_a_2620_);
v___y_2642_ = _res.v0;
v___y_2643_ = _res.v1;
}
v___x_2703_ = l_Lean_Expr_hasSorry(v___y_2642_);
if (v___x_2703_ == 0)
{
v___y_2674_ = v_a_2617_;
v___y_2675_ = v_a_2618_;
v___y_2676_ = v_a_2619_;
v___y_2677_ = v_a_2620_;
v___y_2678_ = v___x_2639_;
v___y_2679_ = v_a_2622_;
goto v___jp_2673_;
}
else
{
uint8_t v___x_2704_; 
v___x_2704_ = l_Lean_Expr_hasSyntheticSorry(v___y_2642_);
if (v___x_2704_ == 0)
{
v___y_2691_ = v_a_2617_;
v___y_2692_ = v_a_2618_;
v___y_2693_ = v_a_2619_;
v___y_2694_ = v_a_2620_;
v___y_2695_ = v___x_2639_;
v___y_2696_ = v_a_2622_;
goto v___jp_2690_;
}
else
{
lean_object* v___y_2705_; uint8_t v___y_2706_; uint8_t v_tag_2707_; 
lean_dec(v___y_2642_);
lean_dec_ref_known(v___x_2639_, 3);
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__8___redArg();
v___y_2705_ = _res.v0;
v___y_2706_ = _res.v1;
}
v_tag_2707_ = 1;
struct lean_results_1 _res = {v___y_2705_, v_tag_2707_};
return _res;
}
}
v___jp_2644_:
{
lean_object* v___x_2651_; lean_object* v___y_2652_; uint8_t v___y_2653_; 
v___x_2651_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_inc(v___y_2642_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_instEvalExprApplyNewGoals_evalExpr(v___y_2642_, v___y_2647_, v___y_2648_, v___y_2649_, v___y_2650_);
v___y_2652_ = _res.v0;
v___y_2653_ = _res.v1;
}
if (v___y_2653_ == 0)
{
lean_dec_ref(v___y_2649_);
lean_dec(v___y_2642_);
struct lean_results_1 _res = {v___y_2652_, v___y_2653_};
return _res;
}
else
{
uint8_t v___x_2654_; 
v___x_2654_ = l_Lean_Exception_isInterrupt(v___y_2652_);
if (v___x_2654_ == 0)
{
uint8_t v___x_2655_; 
lean_inc(v___y_2652_);
v___x_2655_ = l_Lean_Exception_isRuntime(v___y_2652_);
if (v___x_2655_ == 0)
{
if (lean_obj_tag(v___y_2652_) == 0)
{
lean_dec_ref(v___y_2649_);
lean_dec(v___y_2642_);
struct lean_results_1 _res = {v___y_2652_, v___y_2653_};
return _res;
}
else
{
lean_object* v_id_2656_; uint8_t v___x_2657_; 
v_id_2656_ = lean_ctor_get(v___y_2652_, 0);
v___x_2657_ = l_Lean_instBEqInternalExceptionId_beq(v___x_2651_, v_id_2656_);
if (v___x_2657_ == 0)
{
lean_dec_ref(v___y_2649_);
lean_dec(v___y_2642_);
struct lean_results_1 _res = {v___y_2652_, v___y_2653_};
return _res;
}
else
{
lean_object* v___x_2659_; uint8_t v_isShared_2660_; uint8_t v_isSharedCheck_2670_; 
v_isSharedCheck_2670_ = !lean_is_exclusive(v___y_2652_);
if (v_isSharedCheck_2670_ == 0)
{
lean_object* v_unused_2671_; lean_object* v_unused_2672_; 
v_unused_2671_ = lean_ctor_get(v___y_2652_, 1);
lean_dec(v_unused_2671_);
v_unused_2672_ = lean_ctor_get(v___y_2652_, 0);
lean_dec(v_unused_2672_);
v___x_2659_ = v___y_2652_;
v_isShared_2660_ = v_isSharedCheck_2670_;
goto v_resetjp_2658_;
}
else
{
lean_dec(v___y_2652_);
v___x_2659_ = lean_box(0);
v_isShared_2660_ = v_isSharedCheck_2670_;
goto v_resetjp_2658_;
}
v_resetjp_2658_:
{
lean_object* v___x_2661_; lean_object* v___x_2662_; lean_object* v___x_2663_; lean_object* v___x_2665_; 
v___x_2661_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__8, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__8_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__8);
v___x_2662_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__10, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__10_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__10);
v___x_2663_ = l_Lean_indentExpr(v___y_2642_);
if (v_isShared_2660_ == 0)
{
lean_ctor_set_tag(v___x_2659_, 8);
lean_ctor_set(v___x_2659_, 1, v___x_2663_);
lean_ctor_set(v___x_2659_, 0, v___x_2662_);
v___x_2665_ = v___x_2659_;
goto v_reusejp_2664_;
}
else
{
lean_object* v_reuseFailAlloc_2669_; 
v_reuseFailAlloc_2669_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2669_, 0, v___x_2662_);
lean_ctor_set(v_reuseFailAlloc_2669_, 1, v___x_2663_);
v___x_2665_ = v_reuseFailAlloc_2669_;
goto v_reusejp_2664_;
}
v_reusejp_2664_:
{
lean_object* v___x_2666_; lean_object* v___y_2667_; uint8_t v___y_2668_; 
v___x_2666_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2666_, 0, v___x_2665_);
lean_ctor_set(v___x_2666_, 1, v___x_2661_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7___redArg(v___x_2666_, v___y_2645_, v___y_2646_, v___y_2647_, v___y_2648_, v___y_2649_, v___y_2650_);
v___y_2667_ = _res.v0;
v___y_2668_ = _res.v1;
}
lean_dec_ref(v___y_2649_);
struct lean_results_1 _res = {v___y_2667_, v___y_2668_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v___y_2649_);
lean_dec(v___y_2642_);
struct lean_results_1 _res = {v___y_2652_, v___y_2653_};
return _res;
}
}
else
{
lean_dec_ref(v___y_2649_);
lean_dec(v___y_2642_);
struct lean_results_1 _res = {v___y_2652_, v___y_2653_};
return _res;
}
}
}
v___jp_2673_:
{
lean_object* v___y_2680_; uint8_t v___y_2681_; 
lean_inc(v___y_2642_);
{
struct lean_results_1 _res = l_Lean_Meta_getMVars(v___y_2642_, v___y_2676_, v___y_2677_, v___y_2678_, v___y_2679_);
v___y_2680_ = _res.v0;
v___y_2681_ = _res.v1;
}
if (v___y_2681_ == 0)
{
lean_object* v___y_2682_; uint8_t v___y_2683_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_logUnassignedUsingErrorInfos(v___y_2680_, v___x_2626_, v___y_2674_, v___y_2675_, v___y_2676_, v___y_2677_, v___y_2678_, v___y_2679_);
v___y_2682_ = _res.v0;
v___y_2683_ = _res.v1;
}
lean_dec(v___y_2680_);
if (v___y_2683_ == 0)
{
uint8_t v___x_2684_; 
v___x_2684_ = lean_unbox(v___y_2682_);
lean_dec(v___y_2682_);
if (v___x_2684_ == 0)
{
v___y_2645_ = v___y_2674_;
v___y_2646_ = v___y_2675_;
v___y_2647_ = v___y_2676_;
v___y_2648_ = v___y_2677_;
v___y_2649_ = v___y_2678_;
v___y_2650_ = v___y_2679_;
goto v___jp_2644_;
}
else
{
lean_object* v___y_2685_; uint8_t v___y_2686_; uint8_t v_tag_2687_; 
lean_dec_ref(v___y_2678_);
lean_dec(v___y_2642_);
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__8___redArg();
v___y_2685_ = _res.v0;
v___y_2686_ = _res.v1;
}
v_tag_2687_ = 1;
struct lean_results_1 _res = {v___y_2685_, v_tag_2687_};
return _res;
}
}
else
{
uint8_t v_tag_2688_; 
lean_dec_ref(v___y_2678_);
lean_dec(v___y_2642_);
v_tag_2688_ = 1;
struct lean_results_1 _res = {v___y_2682_, v_tag_2688_};
return _res;
}
}
else
{
uint8_t v_tag_2689_; 
lean_dec_ref(v___y_2678_);
lean_dec(v___y_2642_);
v_tag_2689_ = 1;
struct lean_results_1 _res = {v___y_2680_, v_tag_2689_};
return _res;
}
}
v___jp_2690_:
{
lean_object* v___x_2697_; lean_object* v___x_2698_; lean_object* v___x_2699_; lean_object* v___y_2700_; uint8_t v___y_2701_; uint8_t v_tag_2702_; 
v___x_2697_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__12, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__12_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__12);
v___x_2698_ = l_Lean_indentExpr(v___y_2642_);
v___x_2699_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2699_, 0, v___x_2697_);
lean_ctor_set(v___x_2699_, 1, v___x_2698_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7___redArg(v___x_2699_, v___y_2691_, v___y_2692_, v___y_2693_, v___y_2694_, v___y_2695_, v___y_2696_);
v___y_2700_ = _res.v0;
v___y_2701_ = _res.v1;
}
lean_dec_ref(v___y_2695_);
v_tag_2702_ = 1;
struct lean_results_1 _res = {v___y_2700_, v_tag_2702_};
return _res;
}
}
else
{
uint8_t v_tag_2708_; 
lean_dec_ref_known(v___x_2639_, 3);
v_tag_2708_ = 1;
struct lean_results_1 _res = {v___y_2640_, v_tag_2708_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___boxed(lean_object* v_stx_2709_, lean_object* v_a_2710_, lean_object* v_a_2711_, lean_object* v_a_2712_, lean_object* v_a_2713_, lean_object* v_a_2714_, lean_object* v_a_2715_, lean_object* v_a_2716_){
_start:
{
lean_object* v_res_2717_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4(v_stx_2709_, v_a_2710_, v_a_2711_, v_a_2712_, v_a_2713_, v_a_2714_, v_a_2715_);
v_res_2717_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2717_, 0, _res.v0);
}
lean_dec(v_a_2715_);
lean_dec_ref(v_a_2714_);
lean_dec(v_a_2713_);
lean_dec_ref(v_a_2712_);
lean_dec(v_a_2711_);
lean_dec_ref(v_a_2710_);
return v_res_2717_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2(lean_object* v_stx_2718_, lean_object* v_a_2719_, lean_object* v_a_2720_, lean_object* v_a_2721_, lean_object* v_a_2722_, lean_object* v_a_2723_, lean_object* v_a_2724_){
_start:
{
lean_object* v_toCold_2726_; lean_object* v_currRecDepth_2727_; lean_object* v_ref_2728_; uint16_t v_optionFlags_2729_; uint8_t v_suppressElabErrors_2730_; uint8_t v_checkDeprecated_2731_; uint8_t v_isRecordingDeps_2732_; lean_object* v___x_2733_; lean_object* v_ref_2734_; lean_object* v___x_2735_; lean_object* v___y_2736_; uint8_t v___y_2737_; 
v_toCold_2726_ = lean_ctor_get(v_a_2723_, 0);
v_currRecDepth_2727_ = lean_ctor_get(v_a_2723_, 1);
v_ref_2728_ = lean_ctor_get(v_a_2723_, 2);
v_optionFlags_2729_ = lean_ctor_get_uint16(v_a_2723_, sizeof(void*)*3);
v_suppressElabErrors_2730_ = lean_ctor_get_uint8(v_a_2723_, sizeof(void*)*3 + 2);
v_checkDeprecated_2731_ = lean_ctor_get_uint8(v_a_2723_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2732_ = lean_ctor_get_uint8(v_a_2723_, sizeof(void*)*3 + 4);
v___x_2733_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v_ref_2734_ = l_Lean_replaceRef(v_stx_2718_, v_ref_2728_);
lean_inc(v_currRecDepth_2727_);
lean_inc_ref(v_toCold_2726_);
v___x_2735_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2735_, 0, v_toCold_2726_);
lean_ctor_set(v___x_2735_, 1, v_currRecDepth_2727_);
lean_ctor_set(v___x_2735_, 2, v_ref_2734_);
lean_ctor_set_uint16(v___x_2735_, sizeof(void*)*3, v_optionFlags_2729_);
lean_ctor_set_uint8(v___x_2735_, sizeof(void*)*3 + 2, v_suppressElabErrors_2730_);
lean_ctor_set_uint8(v___x_2735_, sizeof(void*)*3 + 3, v_checkDeprecated_2731_);
lean_ctor_set_uint8(v___x_2735_, sizeof(void*)*3 + 4, v_isRecordingDeps_2732_);
lean_inc(v_stx_2718_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_instEvalTermApplyNewGoals_evalTerm(v_stx_2718_, v_a_2719_, v_a_2720_, v_a_2721_, v_a_2722_, v___x_2735_, v_a_2724_);
v___y_2736_ = _res.v0;
v___y_2737_ = _res.v1;
}
if (v___y_2737_ == 0)
{
lean_object* v_fst_2738_; uint8_t v_tag_2739_; 
lean_dec_ref_known(v___x_2735_, 3);
lean_dec(v_stx_2718_);
v_fst_2738_ = lean_ctor_get(v___y_2736_, 0);
lean_inc(v_fst_2738_);
lean_dec(v___y_2736_);
v_tag_2739_ = 0;
struct lean_results_1 _res = {v_fst_2738_, v_tag_2739_};
return _res;
}
else
{
lean_object* v___x_2740_; uint8_t v___x_2741_; 
lean_inc(v___y_2736_);
v___x_2740_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2740_, 0, v___y_2736_);
v___x_2741_ = l_Lean_Exception_isInterrupt(v___y_2736_);
if (v___x_2741_ == 0)
{
uint8_t v___x_2742_; 
lean_inc(v___y_2736_);
v___x_2742_ = l_Lean_Exception_isRuntime(v___y_2736_);
if (v___x_2742_ == 0)
{
if (lean_obj_tag(v___y_2736_) == 0)
{
lean_dec_ref_known(v___y_2736_, 2);
lean_dec_ref_known(v___x_2735_, 3);
lean_dec(v_stx_2718_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2740_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2740_);
lean_dec_ref(v___x_2740_);
return _res;
}
else
{
lean_object* v_id_2743_; uint8_t v___x_2744_; 
v_id_2743_ = lean_ctor_get(v___y_2736_, 0);
lean_inc(v_id_2743_);
lean_dec_ref_known(v___y_2736_, 2);
v___x_2744_ = l_Lean_instBEqInternalExceptionId_beq(v___x_2733_, v_id_2743_);
lean_dec(v_id_2743_);
if (v___x_2744_ == 0)
{
lean_dec_ref_known(v___x_2735_, 3);
lean_dec(v_stx_2718_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2740_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2740_);
lean_dec_ref(v___x_2740_);
return _res;
}
else
{
lean_object* v___y_2745_; uint8_t v___y_2746_; 
lean_dec_ref_known(v___x_2740_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4(v_stx_2718_, v_a_2719_, v_a_2720_, v_a_2721_, v_a_2722_, v___x_2735_, v_a_2724_);
v___y_2745_ = _res.v0;
v___y_2746_ = _res.v1;
}
lean_dec_ref_known(v___x_2735_, 3);
struct lean_results_1 _res = {v___y_2745_, v___y_2746_};
return _res;
}
}
}
else
{
lean_dec(v___y_2736_);
lean_dec_ref_known(v___x_2735_, 3);
lean_dec(v_stx_2718_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2740_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2740_);
lean_dec_ref(v___x_2740_);
return _res;
}
}
else
{
lean_dec(v___y_2736_);
lean_dec_ref_known(v___x_2735_, 3);
lean_dec(v_stx_2718_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2740_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2740_);
lean_dec_ref(v___x_2740_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2___boxed(lean_object* v_stx_2747_, lean_object* v_a_2748_, lean_object* v_a_2749_, lean_object* v_a_2750_, lean_object* v_a_2751_, lean_object* v_a_2752_, lean_object* v_a_2753_, lean_object* v_a_2754_){
_start:
{
lean_object* v_res_2755_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2(v_stx_2747_, v_a_2748_, v_a_2749_, v_a_2750_, v_a_2751_, v_a_2752_, v_a_2753_);
v_res_2755_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2755_, 0, _res.v0);
}
lean_dec(v_a_2753_);
lean_dec_ref(v_a_2752_);
lean_dec(v_a_2751_);
lean_dec_ref(v_a_2750_);
lean_dec(v_a_2749_);
lean_dec_ref(v_a_2748_);
return v_res_2755_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__2(void){
_start:
{
lean_object* v___x_2761_; lean_object* v___x_2762_; lean_object* v___x_2763_; 
v___x_2761_ = lean_box(0);
v___x_2762_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__1));
v___x_2763_ = l_Lean_Expr_const___override(v___x_2762_, v___x_2761_);
return v___x_2763_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__3(void){
_start:
{
lean_object* v___x_2764_; lean_object* v_ty_x3f_2765_; 
v___x_2764_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__2, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__2_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__2);
v_ty_x3f_2765_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_ty_x3f_2765_, 0, v___x_2764_);
return v_ty_x3f_2765_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__4(void){
_start:
{
lean_object* v___x_2766_; lean_object* v___x_2767_; 
v___x_2766_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__2, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__2_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__2);
v___x_2767_ = l_Lean_MessageData_ofExpr(v___x_2766_);
return v___x_2767_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__5(void){
_start:
{
lean_object* v___x_2768_; lean_object* v___x_2769_; lean_object* v___x_2770_; 
v___x_2768_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__4, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__4_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__4);
v___x_2769_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__5, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__5_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__5);
v___x_2770_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2770_, 0, v___x_2769_);
lean_ctor_set(v___x_2770_, 1, v___x_2768_);
return v___x_2770_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__6(void){
_start:
{
lean_object* v___x_2771_; lean_object* v___x_2772_; lean_object* v___x_2773_; 
v___x_2771_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__3, &l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__3_once, _init_l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__3);
v___x_2772_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__5, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__5_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__5);
v___x_2773_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2773_, 0, v___x_2772_);
lean_ctor_set(v___x_2773_, 1, v___x_2771_);
return v___x_2773_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2(lean_object* v_stx_2774_, lean_object* v_a_2775_, lean_object* v_a_2776_, lean_object* v_a_2777_, lean_object* v_a_2778_, lean_object* v_a_2779_, lean_object* v_a_2780_){
_start:
{
lean_object* v_ty_x3f_2782_; uint8_t v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; lean_object* v___x_2786_; lean_object* v___x_2787_; lean_object* v_toCold_2788_; lean_object* v_currRecDepth_2789_; lean_object* v_ref_2790_; uint16_t v_optionFlags_2791_; uint8_t v_suppressElabErrors_2792_; uint8_t v_checkDeprecated_2793_; uint8_t v_isRecordingDeps_2794_; uint8_t v___x_2795_; lean_object* v_ref_2796_; lean_object* v___x_2797_; lean_object* v___y_2798_; uint8_t v___y_2799_; 
v_ty_x3f_2782_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__3, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__3_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__3);
v___x_2783_ = 1;
v___x_2784_ = lean_box(0);
v___x_2785_ = lean_box(v___x_2783_);
v___x_2786_ = lean_box(v___x_2783_);
lean_inc(v_stx_2774_);
v___x_2787_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_elabTermEnsuringType___boxed), 12, 5);
lean_closure_set(v___x_2787_, 0, v_stx_2774_);
lean_closure_set(v___x_2787_, 1, v_ty_x3f_2782_);
lean_closure_set(v___x_2787_, 2, v___x_2785_);
lean_closure_set(v___x_2787_, 3, v___x_2786_);
lean_closure_set(v___x_2787_, 4, v___x_2784_);
v_toCold_2788_ = lean_ctor_get(v_a_2779_, 0);
v_currRecDepth_2789_ = lean_ctor_get(v_a_2779_, 1);
v_ref_2790_ = lean_ctor_get(v_a_2779_, 2);
v_optionFlags_2791_ = lean_ctor_get_uint16(v_a_2779_, sizeof(void*)*3);
v_suppressElabErrors_2792_ = lean_ctor_get_uint8(v_a_2779_, sizeof(void*)*3 + 2);
v_checkDeprecated_2793_ = lean_ctor_get_uint8(v_a_2779_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2794_ = lean_ctor_get_uint8(v_a_2779_, sizeof(void*)*3 + 4);
v___x_2795_ = 1;
v_ref_2796_ = l_Lean_replaceRef(v_stx_2774_, v_ref_2790_);
lean_dec(v_stx_2774_);
lean_inc(v_currRecDepth_2789_);
lean_inc_ref(v_toCold_2788_);
v___x_2797_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2797_, 0, v_toCold_2788_);
lean_ctor_set(v___x_2797_, 1, v_currRecDepth_2789_);
lean_ctor_set(v___x_2797_, 2, v_ref_2796_);
lean_ctor_set_uint16(v___x_2797_, sizeof(void*)*3, v_optionFlags_2791_);
lean_ctor_set_uint8(v___x_2797_, sizeof(void*)*3 + 2, v_suppressElabErrors_2792_);
lean_ctor_set_uint8(v___x_2797_, sizeof(void*)*3 + 3, v_checkDeprecated_2793_);
lean_ctor_set_uint8(v___x_2797_, sizeof(void*)*3 + 4, v_isRecordingDeps_2794_);
{
struct lean_results_1 _res = l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_box(0), v___x_2787_, v___x_2795_, v_a_2775_, v_a_2776_, v_a_2777_, v_a_2778_, v___x_2797_, v_a_2780_);
v___y_2798_ = _res.v0;
v___y_2799_ = _res.v1;
}
if (v___y_2799_ == 0)
{
lean_object* v___y_2800_; uint8_t v___y_2801_; lean_object* v___y_2803_; lean_object* v___y_2804_; lean_object* v___y_2805_; lean_object* v___y_2806_; lean_object* v___y_2807_; lean_object* v___y_2808_; lean_object* v___y_2832_; lean_object* v___y_2833_; lean_object* v___y_2834_; lean_object* v___y_2835_; lean_object* v___y_2836_; lean_object* v___y_2837_; lean_object* v___y_2849_; lean_object* v___y_2850_; lean_object* v___y_2851_; lean_object* v___y_2852_; lean_object* v___y_2853_; lean_object* v___y_2854_; uint8_t v___x_2861_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__6___redArg(v___y_2798_, v_a_2778_);
v___y_2800_ = _res.v0;
v___y_2801_ = _res.v1;
}
v___x_2861_ = l_Lean_Expr_hasSorry(v___y_2800_);
if (v___x_2861_ == 0)
{
v___y_2832_ = v_a_2775_;
v___y_2833_ = v_a_2776_;
v___y_2834_ = v_a_2777_;
v___y_2835_ = v_a_2778_;
v___y_2836_ = v___x_2797_;
v___y_2837_ = v_a_2780_;
goto v___jp_2831_;
}
else
{
uint8_t v___x_2862_; 
v___x_2862_ = l_Lean_Expr_hasSyntheticSorry(v___y_2800_);
if (v___x_2862_ == 0)
{
v___y_2849_ = v_a_2775_;
v___y_2850_ = v_a_2776_;
v___y_2851_ = v_a_2777_;
v___y_2852_ = v_a_2778_;
v___y_2853_ = v___x_2797_;
v___y_2854_ = v_a_2780_;
goto v___jp_2848_;
}
else
{
lean_object* v___y_2863_; uint8_t v___y_2864_; uint8_t v_tag_2865_; 
lean_dec(v___y_2800_);
lean_dec_ref_known(v___x_2797_, 3);
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__8___redArg();
v___y_2863_ = _res.v0;
v___y_2864_ = _res.v1;
}
v_tag_2865_ = 1;
struct lean_results_1 _res = {v___y_2863_, v_tag_2865_};
return _res;
}
}
v___jp_2802_:
{
lean_object* v___x_2809_; lean_object* v___y_2810_; uint8_t v___y_2811_; 
v___x_2809_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_inc(v___y_2800_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_instEvalExprOccurrences_evalExpr(v___y_2800_, v___y_2805_, v___y_2806_, v___y_2807_, v___y_2808_);
v___y_2810_ = _res.v0;
v___y_2811_ = _res.v1;
}
if (v___y_2811_ == 0)
{
lean_dec_ref(v___y_2807_);
lean_dec(v___y_2800_);
struct lean_results_1 _res = {v___y_2810_, v___y_2811_};
return _res;
}
else
{
uint8_t v___x_2812_; 
v___x_2812_ = l_Lean_Exception_isInterrupt(v___y_2810_);
if (v___x_2812_ == 0)
{
uint8_t v___x_2813_; 
lean_inc(v___y_2810_);
v___x_2813_ = l_Lean_Exception_isRuntime(v___y_2810_);
if (v___x_2813_ == 0)
{
if (lean_obj_tag(v___y_2810_) == 0)
{
lean_dec_ref(v___y_2807_);
lean_dec(v___y_2800_);
struct lean_results_1 _res = {v___y_2810_, v___y_2811_};
return _res;
}
else
{
lean_object* v_id_2814_; uint8_t v___x_2815_; 
v_id_2814_ = lean_ctor_get(v___y_2810_, 0);
v___x_2815_ = l_Lean_instBEqInternalExceptionId_beq(v___x_2809_, v_id_2814_);
if (v___x_2815_ == 0)
{
lean_dec_ref(v___y_2807_);
lean_dec(v___y_2800_);
struct lean_results_1 _res = {v___y_2810_, v___y_2811_};
return _res;
}
else
{
lean_object* v___x_2817_; uint8_t v_isShared_2818_; uint8_t v_isSharedCheck_2828_; 
v_isSharedCheck_2828_ = !lean_is_exclusive(v___y_2810_);
if (v_isSharedCheck_2828_ == 0)
{
lean_object* v_unused_2829_; lean_object* v_unused_2830_; 
v_unused_2829_ = lean_ctor_get(v___y_2810_, 1);
lean_dec(v_unused_2829_);
v_unused_2830_ = lean_ctor_get(v___y_2810_, 0);
lean_dec(v_unused_2830_);
v___x_2817_ = v___y_2810_;
v_isShared_2818_ = v_isSharedCheck_2828_;
goto v_resetjp_2816_;
}
else
{
lean_dec(v___y_2810_);
v___x_2817_ = lean_box(0);
v_isShared_2818_ = v_isSharedCheck_2828_;
goto v_resetjp_2816_;
}
v_resetjp_2816_:
{
lean_object* v___x_2819_; lean_object* v___x_2820_; lean_object* v___x_2821_; lean_object* v___x_2823_; 
v___x_2819_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__6, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__6_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___closed__6);
v___x_2820_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__10, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__10_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__10);
v___x_2821_ = l_Lean_indentExpr(v___y_2800_);
if (v_isShared_2818_ == 0)
{
lean_ctor_set_tag(v___x_2817_, 8);
lean_ctor_set(v___x_2817_, 1, v___x_2821_);
lean_ctor_set(v___x_2817_, 0, v___x_2820_);
v___x_2823_ = v___x_2817_;
goto v_reusejp_2822_;
}
else
{
lean_object* v_reuseFailAlloc_2827_; 
v_reuseFailAlloc_2827_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2827_, 0, v___x_2820_);
lean_ctor_set(v_reuseFailAlloc_2827_, 1, v___x_2821_);
v___x_2823_ = v_reuseFailAlloc_2827_;
goto v_reusejp_2822_;
}
v_reusejp_2822_:
{
lean_object* v___x_2824_; lean_object* v___y_2825_; uint8_t v___y_2826_; 
v___x_2824_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2824_, 0, v___x_2823_);
lean_ctor_set(v___x_2824_, 1, v___x_2819_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7___redArg(v___x_2824_, v___y_2803_, v___y_2804_, v___y_2805_, v___y_2806_, v___y_2807_, v___y_2808_);
v___y_2825_ = _res.v0;
v___y_2826_ = _res.v1;
}
lean_dec_ref(v___y_2807_);
struct lean_results_1 _res = {v___y_2825_, v___y_2826_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v___y_2807_);
lean_dec(v___y_2800_);
struct lean_results_1 _res = {v___y_2810_, v___y_2811_};
return _res;
}
}
else
{
lean_dec_ref(v___y_2807_);
lean_dec(v___y_2800_);
struct lean_results_1 _res = {v___y_2810_, v___y_2811_};
return _res;
}
}
}
v___jp_2831_:
{
lean_object* v___y_2838_; uint8_t v___y_2839_; 
lean_inc(v___y_2800_);
{
struct lean_results_1 _res = l_Lean_Meta_getMVars(v___y_2800_, v___y_2834_, v___y_2835_, v___y_2836_, v___y_2837_);
v___y_2838_ = _res.v0;
v___y_2839_ = _res.v1;
}
if (v___y_2839_ == 0)
{
lean_object* v___y_2840_; uint8_t v___y_2841_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_logUnassignedUsingErrorInfos(v___y_2838_, v___x_2784_, v___y_2832_, v___y_2833_, v___y_2834_, v___y_2835_, v___y_2836_, v___y_2837_);
v___y_2840_ = _res.v0;
v___y_2841_ = _res.v1;
}
lean_dec(v___y_2838_);
if (v___y_2841_ == 0)
{
uint8_t v___x_2842_; 
v___x_2842_ = lean_unbox(v___y_2840_);
lean_dec(v___y_2840_);
if (v___x_2842_ == 0)
{
v___y_2803_ = v___y_2832_;
v___y_2804_ = v___y_2833_;
v___y_2805_ = v___y_2834_;
v___y_2806_ = v___y_2835_;
v___y_2807_ = v___y_2836_;
v___y_2808_ = v___y_2837_;
goto v___jp_2802_;
}
else
{
lean_object* v___y_2843_; uint8_t v___y_2844_; uint8_t v_tag_2845_; 
lean_dec_ref(v___y_2836_);
lean_dec(v___y_2800_);
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__8___redArg();
v___y_2843_ = _res.v0;
v___y_2844_ = _res.v1;
}
v_tag_2845_ = 1;
struct lean_results_1 _res = {v___y_2843_, v_tag_2845_};
return _res;
}
}
else
{
uint8_t v_tag_2846_; 
lean_dec_ref(v___y_2836_);
lean_dec(v___y_2800_);
v_tag_2846_ = 1;
struct lean_results_1 _res = {v___y_2840_, v_tag_2846_};
return _res;
}
}
else
{
uint8_t v_tag_2847_; 
lean_dec_ref(v___y_2836_);
lean_dec(v___y_2800_);
v_tag_2847_ = 1;
struct lean_results_1 _res = {v___y_2838_, v_tag_2847_};
return _res;
}
}
v___jp_2848_:
{
lean_object* v___x_2855_; lean_object* v___x_2856_; lean_object* v___x_2857_; lean_object* v___y_2858_; uint8_t v___y_2859_; uint8_t v_tag_2860_; 
v___x_2855_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__12, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__12_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__12);
v___x_2856_ = l_Lean_indentExpr(v___y_2800_);
v___x_2857_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2857_, 0, v___x_2855_);
lean_ctor_set(v___x_2857_, 1, v___x_2856_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7___redArg(v___x_2857_, v___y_2849_, v___y_2850_, v___y_2851_, v___y_2852_, v___y_2853_, v___y_2854_);
v___y_2858_ = _res.v0;
v___y_2859_ = _res.v1;
}
lean_dec_ref(v___y_2853_);
v_tag_2860_ = 1;
struct lean_results_1 _res = {v___y_2858_, v_tag_2860_};
return _res;
}
}
else
{
uint8_t v_tag_2866_; 
lean_dec_ref_known(v___x_2797_, 3);
v_tag_2866_ = 1;
struct lean_results_1 _res = {v___y_2798_, v_tag_2866_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2___boxed(lean_object* v_stx_2867_, lean_object* v_a_2868_, lean_object* v_a_2869_, lean_object* v_a_2870_, lean_object* v_a_2871_, lean_object* v_a_2872_, lean_object* v_a_2873_, lean_object* v_a_2874_){
_start:
{
lean_object* v_res_2875_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2(v_stx_2867_, v_a_2868_, v_a_2869_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_);
v_res_2875_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2875_, 0, _res.v0);
}
lean_dec(v_a_2873_);
lean_dec_ref(v_a_2872_);
lean_dec(v_a_2871_);
lean_dec_ref(v_a_2870_);
lean_dec(v_a_2869_);
lean_dec_ref(v_a_2868_);
return v_res_2875_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1(lean_object* v_stx_2876_, lean_object* v_a_2877_, lean_object* v_a_2878_, lean_object* v_a_2879_, lean_object* v_a_2880_, lean_object* v_a_2881_, lean_object* v_a_2882_){
_start:
{
lean_object* v_toCold_2884_; lean_object* v_currRecDepth_2885_; lean_object* v_ref_2886_; uint16_t v_optionFlags_2887_; uint8_t v_suppressElabErrors_2888_; uint8_t v_checkDeprecated_2889_; uint8_t v_isRecordingDeps_2890_; lean_object* v___x_2891_; lean_object* v_ref_2892_; lean_object* v___x_2893_; lean_object* v___y_2894_; uint8_t v___y_2895_; 
v_toCold_2884_ = lean_ctor_get(v_a_2881_, 0);
v_currRecDepth_2885_ = lean_ctor_get(v_a_2881_, 1);
v_ref_2886_ = lean_ctor_get(v_a_2881_, 2);
v_optionFlags_2887_ = lean_ctor_get_uint16(v_a_2881_, sizeof(void*)*3);
v_suppressElabErrors_2888_ = lean_ctor_get_uint8(v_a_2881_, sizeof(void*)*3 + 2);
v_checkDeprecated_2889_ = lean_ctor_get_uint8(v_a_2881_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2890_ = lean_ctor_get_uint8(v_a_2881_, sizeof(void*)*3 + 4);
v___x_2891_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v_ref_2892_ = l_Lean_replaceRef(v_stx_2876_, v_ref_2886_);
lean_inc(v_currRecDepth_2885_);
lean_inc_ref(v_toCold_2884_);
v___x_2893_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2893_, 0, v_toCold_2884_);
lean_ctor_set(v___x_2893_, 1, v_currRecDepth_2885_);
lean_ctor_set(v___x_2893_, 2, v_ref_2892_);
lean_ctor_set_uint16(v___x_2893_, sizeof(void*)*3, v_optionFlags_2887_);
lean_ctor_set_uint8(v___x_2893_, sizeof(void*)*3 + 2, v_suppressElabErrors_2888_);
lean_ctor_set_uint8(v___x_2893_, sizeof(void*)*3 + 3, v_checkDeprecated_2889_);
lean_ctor_set_uint8(v___x_2893_, sizeof(void*)*3 + 4, v_isRecordingDeps_2890_);
lean_inc(v_stx_2876_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_instEvalTermOccurrences_evalTerm(v_stx_2876_, v_a_2877_, v_a_2878_, v_a_2879_, v_a_2880_, v___x_2893_, v_a_2882_);
v___y_2894_ = _res.v0;
v___y_2895_ = _res.v1;
}
if (v___y_2895_ == 0)
{
lean_object* v_fst_2896_; uint8_t v_tag_2897_; 
lean_dec_ref_known(v___x_2893_, 3);
lean_dec(v_stx_2876_);
v_fst_2896_ = lean_ctor_get(v___y_2894_, 0);
lean_inc(v_fst_2896_);
lean_dec(v___y_2894_);
v_tag_2897_ = 0;
struct lean_results_1 _res = {v_fst_2896_, v_tag_2897_};
return _res;
}
else
{
lean_object* v___x_2898_; uint8_t v___x_2899_; 
lean_inc(v___y_2894_);
v___x_2898_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2898_, 0, v___y_2894_);
v___x_2899_ = l_Lean_Exception_isInterrupt(v___y_2894_);
if (v___x_2899_ == 0)
{
uint8_t v___x_2900_; 
lean_inc(v___y_2894_);
v___x_2900_ = l_Lean_Exception_isRuntime(v___y_2894_);
if (v___x_2900_ == 0)
{
if (lean_obj_tag(v___y_2894_) == 0)
{
lean_dec_ref_known(v___y_2894_, 2);
lean_dec_ref_known(v___x_2893_, 3);
lean_dec(v_stx_2876_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2898_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2898_);
lean_dec_ref(v___x_2898_);
return _res;
}
else
{
lean_object* v_id_2901_; uint8_t v___x_2902_; 
v_id_2901_ = lean_ctor_get(v___y_2894_, 0);
lean_inc(v_id_2901_);
lean_dec_ref_known(v___y_2894_, 2);
v___x_2902_ = l_Lean_instBEqInternalExceptionId_beq(v___x_2891_, v_id_2901_);
lean_dec(v_id_2901_);
if (v___x_2902_ == 0)
{
lean_dec_ref_known(v___x_2893_, 3);
lean_dec(v_stx_2876_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2898_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2898_);
lean_dec_ref(v___x_2898_);
return _res;
}
else
{
lean_object* v___y_2903_; uint8_t v___y_2904_; 
lean_dec_ref_known(v___x_2898_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1_spec__2(v_stx_2876_, v_a_2877_, v_a_2878_, v_a_2879_, v_a_2880_, v___x_2893_, v_a_2882_);
v___y_2903_ = _res.v0;
v___y_2904_ = _res.v1;
}
lean_dec_ref_known(v___x_2893_, 3);
struct lean_results_1 _res = {v___y_2903_, v___y_2904_};
return _res;
}
}
}
else
{
lean_dec(v___y_2894_);
lean_dec_ref_known(v___x_2893_, 3);
lean_dec(v_stx_2876_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2898_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2898_);
lean_dec_ref(v___x_2898_);
return _res;
}
}
else
{
lean_dec(v___y_2894_);
lean_dec_ref_known(v___x_2893_, 3);
lean_dec(v_stx_2876_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2898_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2898_);
lean_dec_ref(v___x_2898_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1___boxed(lean_object* v_stx_2905_, lean_object* v_a_2906_, lean_object* v_a_2907_, lean_object* v_a_2908_, lean_object* v_a_2909_, lean_object* v_a_2910_, lean_object* v_a_2911_, lean_object* v_a_2912_){
_start:
{
lean_object* v_res_2913_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1(v_stx_2905_, v_a_2906_, v_a_2907_, v_a_2908_, v_a_2909_, v_a_2910_, v_a_2911_);
v_res_2913_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2913_, 0, _res.v0);
}
lean_dec(v_a_2911_);
lean_dec_ref(v_a_2910_);
lean_dec(v_a_2909_);
lean_dec_ref(v_a_2908_);
lean_dec(v_a_2907_);
lean_dec_ref(v_a_2906_);
return v_res_2913_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3___closed__0(void){
_start:
{
lean_object* v___x_2914_; lean_object* v___x_2915_; 
v___x_2914_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig___closed__1, &l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig___closed__1_once, _init_l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig___closed__1);
v___x_2915_ = l_Lean_MessageData_ofExpr(v___x_2914_);
return v___x_2915_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3___closed__1(void){
_start:
{
lean_object* v___x_2916_; lean_object* v___x_2917_; lean_object* v___x_2918_; 
v___x_2916_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3___closed__0, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3___closed__0_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3___closed__0);
v___x_2917_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__5, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__5_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__5);
v___x_2918_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2918_, 0, v___x_2917_);
lean_ctor_set(v___x_2918_, 1, v___x_2916_);
return v___x_2918_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3___closed__2(void){
_start:
{
lean_object* v___x_2919_; lean_object* v___x_2920_; lean_object* v___x_2921_; 
v___x_2919_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__3, &l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__3_once, _init_l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__3);
v___x_2920_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3___closed__1, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3___closed__1_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3___closed__1);
v___x_2921_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2921_, 0, v___x_2920_);
lean_ctor_set(v___x_2921_, 1, v___x_2919_);
return v___x_2921_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3(lean_object* v_stx_2922_, lean_object* v_a_2923_, lean_object* v_a_2924_, lean_object* v_a_2925_, lean_object* v_a_2926_, lean_object* v_a_2927_, lean_object* v_a_2928_){
_start:
{
lean_object* v_ty_x3f_2930_; uint8_t v___x_2931_; lean_object* v___x_2932_; lean_object* v___x_2933_; lean_object* v___x_2934_; lean_object* v___x_2935_; lean_object* v_toCold_2936_; lean_object* v_currRecDepth_2937_; lean_object* v_ref_2938_; uint16_t v_optionFlags_2939_; uint8_t v_suppressElabErrors_2940_; uint8_t v_checkDeprecated_2941_; uint8_t v_isRecordingDeps_2942_; uint8_t v___x_2943_; lean_object* v_ref_2944_; lean_object* v___x_2945_; lean_object* v___y_2946_; uint8_t v___y_2947_; 
v_ty_x3f_2930_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig___closed__2, &l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig___closed__2_once, _init_l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig___closed__2);
v___x_2931_ = 1;
v___x_2932_ = lean_box(0);
v___x_2933_ = lean_box(v___x_2931_);
v___x_2934_ = lean_box(v___x_2931_);
lean_inc(v_stx_2922_);
v___x_2935_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_elabTermEnsuringType___boxed), 12, 5);
lean_closure_set(v___x_2935_, 0, v_stx_2922_);
lean_closure_set(v___x_2935_, 1, v_ty_x3f_2930_);
lean_closure_set(v___x_2935_, 2, v___x_2933_);
lean_closure_set(v___x_2935_, 3, v___x_2934_);
lean_closure_set(v___x_2935_, 4, v___x_2932_);
v_toCold_2936_ = lean_ctor_get(v_a_2927_, 0);
v_currRecDepth_2937_ = lean_ctor_get(v_a_2927_, 1);
v_ref_2938_ = lean_ctor_get(v_a_2927_, 2);
v_optionFlags_2939_ = lean_ctor_get_uint16(v_a_2927_, sizeof(void*)*3);
v_suppressElabErrors_2940_ = lean_ctor_get_uint8(v_a_2927_, sizeof(void*)*3 + 2);
v_checkDeprecated_2941_ = lean_ctor_get_uint8(v_a_2927_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2942_ = lean_ctor_get_uint8(v_a_2927_, sizeof(void*)*3 + 4);
v___x_2943_ = 1;
v_ref_2944_ = l_Lean_replaceRef(v_stx_2922_, v_ref_2938_);
lean_dec(v_stx_2922_);
lean_inc(v_currRecDepth_2937_);
lean_inc_ref(v_toCold_2936_);
v___x_2945_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2945_, 0, v_toCold_2936_);
lean_ctor_set(v___x_2945_, 1, v_currRecDepth_2937_);
lean_ctor_set(v___x_2945_, 2, v_ref_2944_);
lean_ctor_set_uint16(v___x_2945_, sizeof(void*)*3, v_optionFlags_2939_);
lean_ctor_set_uint8(v___x_2945_, sizeof(void*)*3 + 2, v_suppressElabErrors_2940_);
lean_ctor_set_uint8(v___x_2945_, sizeof(void*)*3 + 3, v_checkDeprecated_2941_);
lean_ctor_set_uint8(v___x_2945_, sizeof(void*)*3 + 4, v_isRecordingDeps_2942_);
{
struct lean_results_1 _res = l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_box(0), v___x_2935_, v___x_2943_, v_a_2923_, v_a_2924_, v_a_2925_, v_a_2926_, v___x_2945_, v_a_2928_);
v___y_2946_ = _res.v0;
v___y_2947_ = _res.v1;
}
if (v___y_2947_ == 0)
{
lean_object* v___y_2948_; uint8_t v___y_2949_; lean_object* v___y_2951_; lean_object* v___y_2952_; lean_object* v___y_2953_; lean_object* v___y_2954_; lean_object* v___y_2955_; lean_object* v___y_2956_; lean_object* v___y_2980_; lean_object* v___y_2981_; lean_object* v___y_2982_; lean_object* v___y_2983_; lean_object* v___y_2984_; lean_object* v___y_2985_; lean_object* v___y_2997_; lean_object* v___y_2998_; lean_object* v___y_2999_; lean_object* v___y_3000_; lean_object* v___y_3001_; lean_object* v___y_3002_; uint8_t v___x_3009_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__6___redArg(v___y_2946_, v_a_2926_);
v___y_2948_ = _res.v0;
v___y_2949_ = _res.v1;
}
v___x_3009_ = l_Lean_Expr_hasSorry(v___y_2948_);
if (v___x_3009_ == 0)
{
v___y_2980_ = v_a_2923_;
v___y_2981_ = v_a_2924_;
v___y_2982_ = v_a_2925_;
v___y_2983_ = v_a_2926_;
v___y_2984_ = v___x_2945_;
v___y_2985_ = v_a_2928_;
goto v___jp_2979_;
}
else
{
uint8_t v___x_3010_; 
v___x_3010_ = l_Lean_Expr_hasSyntheticSorry(v___y_2948_);
if (v___x_3010_ == 0)
{
v___y_2997_ = v_a_2923_;
v___y_2998_ = v_a_2924_;
v___y_2999_ = v_a_2925_;
v___y_3000_ = v_a_2926_;
v___y_3001_ = v___x_2945_;
v___y_3002_ = v_a_2928_;
goto v___jp_2996_;
}
else
{
lean_object* v___y_3011_; uint8_t v___y_3012_; uint8_t v_tag_3013_; 
lean_dec(v___y_2948_);
lean_dec_ref_known(v___x_2945_, 3);
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__8___redArg();
v___y_3011_ = _res.v0;
v___y_3012_ = _res.v1;
}
v_tag_3013_ = 1;
struct lean_results_1 _res = {v___y_3011_, v_tag_3013_};
return _res;
}
}
v___jp_2950_:
{
lean_object* v___x_2957_; lean_object* v___y_2958_; uint8_t v___y_2959_; 
v___x_2957_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_inc(v___y_2948_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr(v___y_2948_, v___y_2953_, v___y_2954_, v___y_2955_, v___y_2956_);
v___y_2958_ = _res.v0;
v___y_2959_ = _res.v1;
}
if (v___y_2959_ == 0)
{
lean_dec_ref(v___y_2955_);
lean_dec(v___y_2948_);
struct lean_results_1 _res = {v___y_2958_, v___y_2959_};
return _res;
}
else
{
uint8_t v___x_2960_; 
v___x_2960_ = l_Lean_Exception_isInterrupt(v___y_2958_);
if (v___x_2960_ == 0)
{
uint8_t v___x_2961_; 
lean_inc(v___y_2958_);
v___x_2961_ = l_Lean_Exception_isRuntime(v___y_2958_);
if (v___x_2961_ == 0)
{
if (lean_obj_tag(v___y_2958_) == 0)
{
lean_dec_ref(v___y_2955_);
lean_dec(v___y_2948_);
struct lean_results_1 _res = {v___y_2958_, v___y_2959_};
return _res;
}
else
{
lean_object* v_id_2962_; uint8_t v___x_2963_; 
v_id_2962_ = lean_ctor_get(v___y_2958_, 0);
v___x_2963_ = l_Lean_instBEqInternalExceptionId_beq(v___x_2957_, v_id_2962_);
if (v___x_2963_ == 0)
{
lean_dec_ref(v___y_2955_);
lean_dec(v___y_2948_);
struct lean_results_1 _res = {v___y_2958_, v___y_2959_};
return _res;
}
else
{
lean_object* v___x_2965_; uint8_t v_isShared_2966_; uint8_t v_isSharedCheck_2976_; 
v_isSharedCheck_2976_ = !lean_is_exclusive(v___y_2958_);
if (v_isSharedCheck_2976_ == 0)
{
lean_object* v_unused_2977_; lean_object* v_unused_2978_; 
v_unused_2977_ = lean_ctor_get(v___y_2958_, 1);
lean_dec(v_unused_2977_);
v_unused_2978_ = lean_ctor_get(v___y_2958_, 0);
lean_dec(v_unused_2978_);
v___x_2965_ = v___y_2958_;
v_isShared_2966_ = v_isSharedCheck_2976_;
goto v_resetjp_2964_;
}
else
{
lean_dec(v___y_2958_);
v___x_2965_ = lean_box(0);
v_isShared_2966_ = v_isSharedCheck_2976_;
goto v_resetjp_2964_;
}
v_resetjp_2964_:
{
lean_object* v___x_2967_; lean_object* v___x_2968_; lean_object* v___x_2969_; lean_object* v___x_2971_; 
v___x_2967_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3___closed__2, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3___closed__2_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3___closed__2);
v___x_2968_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__10, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__10_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__10);
v___x_2969_ = l_Lean_indentExpr(v___y_2948_);
if (v_isShared_2966_ == 0)
{
lean_ctor_set_tag(v___x_2965_, 8);
lean_ctor_set(v___x_2965_, 1, v___x_2969_);
lean_ctor_set(v___x_2965_, 0, v___x_2968_);
v___x_2971_ = v___x_2965_;
goto v_reusejp_2970_;
}
else
{
lean_object* v_reuseFailAlloc_2975_; 
v_reuseFailAlloc_2975_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2975_, 0, v___x_2968_);
lean_ctor_set(v_reuseFailAlloc_2975_, 1, v___x_2969_);
v___x_2971_ = v_reuseFailAlloc_2975_;
goto v_reusejp_2970_;
}
v_reusejp_2970_:
{
lean_object* v___x_2972_; lean_object* v___y_2973_; uint8_t v___y_2974_; 
v___x_2972_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2972_, 0, v___x_2971_);
lean_ctor_set(v___x_2972_, 1, v___x_2967_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7___redArg(v___x_2972_, v___y_2951_, v___y_2952_, v___y_2953_, v___y_2954_, v___y_2955_, v___y_2956_);
v___y_2973_ = _res.v0;
v___y_2974_ = _res.v1;
}
lean_dec_ref(v___y_2955_);
struct lean_results_1 _res = {v___y_2973_, v___y_2974_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v___y_2955_);
lean_dec(v___y_2948_);
struct lean_results_1 _res = {v___y_2958_, v___y_2959_};
return _res;
}
}
else
{
lean_dec_ref(v___y_2955_);
lean_dec(v___y_2948_);
struct lean_results_1 _res = {v___y_2958_, v___y_2959_};
return _res;
}
}
}
v___jp_2979_:
{
lean_object* v___y_2986_; uint8_t v___y_2987_; 
lean_inc(v___y_2948_);
{
struct lean_results_1 _res = l_Lean_Meta_getMVars(v___y_2948_, v___y_2982_, v___y_2983_, v___y_2984_, v___y_2985_);
v___y_2986_ = _res.v0;
v___y_2987_ = _res.v1;
}
if (v___y_2987_ == 0)
{
lean_object* v___y_2988_; uint8_t v___y_2989_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_logUnassignedUsingErrorInfos(v___y_2986_, v___x_2932_, v___y_2980_, v___y_2981_, v___y_2982_, v___y_2983_, v___y_2984_, v___y_2985_);
v___y_2988_ = _res.v0;
v___y_2989_ = _res.v1;
}
lean_dec(v___y_2986_);
if (v___y_2989_ == 0)
{
uint8_t v___x_2990_; 
v___x_2990_ = lean_unbox(v___y_2988_);
lean_dec(v___y_2988_);
if (v___x_2990_ == 0)
{
v___y_2951_ = v___y_2980_;
v___y_2952_ = v___y_2981_;
v___y_2953_ = v___y_2982_;
v___y_2954_ = v___y_2983_;
v___y_2955_ = v___y_2984_;
v___y_2956_ = v___y_2985_;
goto v___jp_2950_;
}
else
{
lean_object* v___y_2991_; uint8_t v___y_2992_; uint8_t v_tag_2993_; 
lean_dec_ref(v___y_2984_);
lean_dec(v___y_2948_);
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__8___redArg();
v___y_2991_ = _res.v0;
v___y_2992_ = _res.v1;
}
v_tag_2993_ = 1;
struct lean_results_1 _res = {v___y_2991_, v_tag_2993_};
return _res;
}
}
else
{
uint8_t v_tag_2994_; 
lean_dec_ref(v___y_2984_);
lean_dec(v___y_2948_);
v_tag_2994_ = 1;
struct lean_results_1 _res = {v___y_2988_, v_tag_2994_};
return _res;
}
}
else
{
uint8_t v_tag_2995_; 
lean_dec_ref(v___y_2984_);
lean_dec(v___y_2948_);
v_tag_2995_ = 1;
struct lean_results_1 _res = {v___y_2986_, v_tag_2995_};
return _res;
}
}
v___jp_2996_:
{
lean_object* v___x_3003_; lean_object* v___x_3004_; lean_object* v___x_3005_; lean_object* v___y_3006_; uint8_t v___y_3007_; uint8_t v_tag_3008_; 
v___x_3003_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__12, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__12_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__12);
v___x_3004_ = l_Lean_indentExpr(v___y_2948_);
v___x_3005_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3005_, 0, v___x_3003_);
lean_ctor_set(v___x_3005_, 1, v___x_3004_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7___redArg(v___x_3005_, v___y_2997_, v___y_2998_, v___y_2999_, v___y_3000_, v___y_3001_, v___y_3002_);
v___y_3006_ = _res.v0;
v___y_3007_ = _res.v1;
}
lean_dec_ref(v___y_3001_);
v_tag_3008_ = 1;
struct lean_results_1 _res = {v___y_3006_, v_tag_3008_};
return _res;
}
}
else
{
uint8_t v_tag_3014_; 
lean_dec_ref_known(v___x_2945_, 3);
v_tag_3014_ = 1;
struct lean_results_1 _res = {v___y_2946_, v_tag_3014_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3___boxed(lean_object* v_stx_3015_, lean_object* v_a_3016_, lean_object* v_a_3017_, lean_object* v_a_3018_, lean_object* v_a_3019_, lean_object* v_a_3020_, lean_object* v_a_3021_, lean_object* v_a_3022_){
_start:
{
lean_object* v_res_3023_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3(v_stx_3015_, v_a_3016_, v_a_3017_, v_a_3018_, v_a_3019_, v_a_3020_, v_a_3021_);
v_res_3023_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3023_, 0, _res.v0);
}
lean_dec(v_a_3021_);
lean_dec_ref(v_a_3020_);
lean_dec(v_a_3019_);
lean_dec_ref(v_a_3018_);
lean_dec(v_a_3017_);
lean_dec_ref(v_a_3016_);
return v_res_3023_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__2(void){
_start:
{
lean_object* v___x_3029_; lean_object* v___x_3030_; lean_object* v___x_3031_; 
v___x_3029_ = lean_box(0);
v___x_3030_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__1));
v___x_3031_ = l_Lean_Expr_const___override(v___x_3030_, v___x_3029_);
return v___x_3031_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__3(void){
_start:
{
lean_object* v___x_3032_; lean_object* v_ty_x3f_3033_; 
v___x_3032_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__2, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__2_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__2);
v_ty_x3f_3033_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_ty_x3f_3033_, 0, v___x_3032_);
return v_ty_x3f_3033_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__4(void){
_start:
{
lean_object* v___x_3034_; lean_object* v___x_3035_; 
v___x_3034_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__2, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__2_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__2);
v___x_3035_ = l_Lean_MessageData_ofExpr(v___x_3034_);
return v___x_3035_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__5(void){
_start:
{
lean_object* v___x_3036_; lean_object* v___x_3037_; lean_object* v___x_3038_; 
v___x_3036_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__4, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__4_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__4);
v___x_3037_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__5, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__5_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__5);
v___x_3038_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3038_, 0, v___x_3037_);
lean_ctor_set(v___x_3038_, 1, v___x_3036_);
return v___x_3038_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__6(void){
_start:
{
lean_object* v___x_3039_; lean_object* v___x_3040_; lean_object* v___x_3041_; 
v___x_3039_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__3, &l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__3_once, _init_l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_foldRWRulesSeq_go___redArg___closed__3);
v___x_3040_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__5, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__5_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__5);
v___x_3041_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3041_, 0, v___x_3040_);
lean_ctor_set(v___x_3041_, 1, v___x_3039_);
return v___x_3041_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0(lean_object* v_stx_3042_, lean_object* v_a_3043_, lean_object* v_a_3044_, lean_object* v_a_3045_, lean_object* v_a_3046_, lean_object* v_a_3047_, lean_object* v_a_3048_){
_start:
{
lean_object* v_ty_x3f_3050_; uint8_t v___x_3051_; lean_object* v___x_3052_; lean_object* v___x_3053_; lean_object* v___x_3054_; lean_object* v___x_3055_; lean_object* v_toCold_3056_; lean_object* v_currRecDepth_3057_; lean_object* v_ref_3058_; uint16_t v_optionFlags_3059_; uint8_t v_suppressElabErrors_3060_; uint8_t v_checkDeprecated_3061_; uint8_t v_isRecordingDeps_3062_; uint8_t v___x_3063_; lean_object* v_ref_3064_; lean_object* v___x_3065_; lean_object* v___y_3066_; uint8_t v___y_3067_; 
v_ty_x3f_3050_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__3, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__3_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__3);
v___x_3051_ = 1;
v___x_3052_ = lean_box(0);
v___x_3053_ = lean_box(v___x_3051_);
v___x_3054_ = lean_box(v___x_3051_);
lean_inc(v_stx_3042_);
v___x_3055_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_elabTermEnsuringType___boxed), 12, 5);
lean_closure_set(v___x_3055_, 0, v_stx_3042_);
lean_closure_set(v___x_3055_, 1, v_ty_x3f_3050_);
lean_closure_set(v___x_3055_, 2, v___x_3053_);
lean_closure_set(v___x_3055_, 3, v___x_3054_);
lean_closure_set(v___x_3055_, 4, v___x_3052_);
v_toCold_3056_ = lean_ctor_get(v_a_3047_, 0);
v_currRecDepth_3057_ = lean_ctor_get(v_a_3047_, 1);
v_ref_3058_ = lean_ctor_get(v_a_3047_, 2);
v_optionFlags_3059_ = lean_ctor_get_uint16(v_a_3047_, sizeof(void*)*3);
v_suppressElabErrors_3060_ = lean_ctor_get_uint8(v_a_3047_, sizeof(void*)*3 + 2);
v_checkDeprecated_3061_ = lean_ctor_get_uint8(v_a_3047_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3062_ = lean_ctor_get_uint8(v_a_3047_, sizeof(void*)*3 + 4);
v___x_3063_ = 1;
v_ref_3064_ = l_Lean_replaceRef(v_stx_3042_, v_ref_3058_);
lean_dec(v_stx_3042_);
lean_inc(v_currRecDepth_3057_);
lean_inc_ref(v_toCold_3056_);
v___x_3065_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3065_, 0, v_toCold_3056_);
lean_ctor_set(v___x_3065_, 1, v_currRecDepth_3057_);
lean_ctor_set(v___x_3065_, 2, v_ref_3064_);
lean_ctor_set_uint16(v___x_3065_, sizeof(void*)*3, v_optionFlags_3059_);
lean_ctor_set_uint8(v___x_3065_, sizeof(void*)*3 + 2, v_suppressElabErrors_3060_);
lean_ctor_set_uint8(v___x_3065_, sizeof(void*)*3 + 3, v_checkDeprecated_3061_);
lean_ctor_set_uint8(v___x_3065_, sizeof(void*)*3 + 4, v_isRecordingDeps_3062_);
{
struct lean_results_1 _res = l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_box(0), v___x_3055_, v___x_3063_, v_a_3043_, v_a_3044_, v_a_3045_, v_a_3046_, v___x_3065_, v_a_3048_);
v___y_3066_ = _res.v0;
v___y_3067_ = _res.v1;
}
if (v___y_3067_ == 0)
{
lean_object* v___y_3068_; uint8_t v___y_3069_; lean_object* v___y_3071_; lean_object* v___y_3072_; lean_object* v___y_3073_; lean_object* v___y_3074_; lean_object* v___y_3075_; lean_object* v___y_3076_; lean_object* v___y_3100_; lean_object* v___y_3101_; lean_object* v___y_3102_; lean_object* v___y_3103_; lean_object* v___y_3104_; lean_object* v___y_3105_; lean_object* v___y_3117_; lean_object* v___y_3118_; lean_object* v___y_3119_; lean_object* v___y_3120_; lean_object* v___y_3121_; lean_object* v___y_3122_; uint8_t v___x_3129_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__6___redArg(v___y_3066_, v_a_3046_);
v___y_3068_ = _res.v0;
v___y_3069_ = _res.v1;
}
v___x_3129_ = l_Lean_Expr_hasSorry(v___y_3068_);
if (v___x_3129_ == 0)
{
v___y_3100_ = v_a_3043_;
v___y_3101_ = v_a_3044_;
v___y_3102_ = v_a_3045_;
v___y_3103_ = v_a_3046_;
v___y_3104_ = v___x_3065_;
v___y_3105_ = v_a_3048_;
goto v___jp_3099_;
}
else
{
uint8_t v___x_3130_; 
v___x_3130_ = l_Lean_Expr_hasSyntheticSorry(v___y_3068_);
if (v___x_3130_ == 0)
{
v___y_3117_ = v_a_3043_;
v___y_3118_ = v_a_3044_;
v___y_3119_ = v_a_3045_;
v___y_3120_ = v_a_3046_;
v___y_3121_ = v___x_3065_;
v___y_3122_ = v_a_3048_;
goto v___jp_3116_;
}
else
{
lean_object* v___y_3131_; uint8_t v___y_3132_; uint8_t v_tag_3133_; 
lean_dec(v___y_3068_);
lean_dec_ref_known(v___x_3065_, 3);
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__8___redArg();
v___y_3131_ = _res.v0;
v___y_3132_ = _res.v1;
}
v_tag_3133_ = 1;
struct lean_results_1 _res = {v___y_3131_, v_tag_3133_};
return _res;
}
}
v___jp_3070_:
{
lean_object* v___x_3077_; lean_object* v___y_3078_; uint8_t v___y_3079_; 
v___x_3077_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_inc(v___y_3068_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_instEvalExprTransparencyMode_evalExpr(v___y_3068_, v___y_3073_, v___y_3074_, v___y_3075_, v___y_3076_);
v___y_3078_ = _res.v0;
v___y_3079_ = _res.v1;
}
if (v___y_3079_ == 0)
{
lean_dec_ref(v___y_3075_);
lean_dec(v___y_3068_);
struct lean_results_1 _res = {v___y_3078_, v___y_3079_};
return _res;
}
else
{
uint8_t v___x_3080_; 
v___x_3080_ = l_Lean_Exception_isInterrupt(v___y_3078_);
if (v___x_3080_ == 0)
{
uint8_t v___x_3081_; 
lean_inc(v___y_3078_);
v___x_3081_ = l_Lean_Exception_isRuntime(v___y_3078_);
if (v___x_3081_ == 0)
{
if (lean_obj_tag(v___y_3078_) == 0)
{
lean_dec_ref(v___y_3075_);
lean_dec(v___y_3068_);
struct lean_results_1 _res = {v___y_3078_, v___y_3079_};
return _res;
}
else
{
lean_object* v_id_3082_; uint8_t v___x_3083_; 
v_id_3082_ = lean_ctor_get(v___y_3078_, 0);
v___x_3083_ = l_Lean_instBEqInternalExceptionId_beq(v___x_3077_, v_id_3082_);
if (v___x_3083_ == 0)
{
lean_dec_ref(v___y_3075_);
lean_dec(v___y_3068_);
struct lean_results_1 _res = {v___y_3078_, v___y_3079_};
return _res;
}
else
{
lean_object* v___x_3085_; uint8_t v_isShared_3086_; uint8_t v_isSharedCheck_3096_; 
v_isSharedCheck_3096_ = !lean_is_exclusive(v___y_3078_);
if (v_isSharedCheck_3096_ == 0)
{
lean_object* v_unused_3097_; lean_object* v_unused_3098_; 
v_unused_3097_ = lean_ctor_get(v___y_3078_, 1);
lean_dec(v_unused_3097_);
v_unused_3098_ = lean_ctor_get(v___y_3078_, 0);
lean_dec(v_unused_3098_);
v___x_3085_ = v___y_3078_;
v_isShared_3086_ = v_isSharedCheck_3096_;
goto v_resetjp_3084_;
}
else
{
lean_dec(v___y_3078_);
v___x_3085_ = lean_box(0);
v_isShared_3086_ = v_isSharedCheck_3096_;
goto v_resetjp_3084_;
}
v_resetjp_3084_:
{
lean_object* v___x_3087_; lean_object* v___x_3088_; lean_object* v___x_3089_; lean_object* v___x_3091_; 
v___x_3087_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__6, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__6_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___closed__6);
v___x_3088_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__10, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__10_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__10);
v___x_3089_ = l_Lean_indentExpr(v___y_3068_);
if (v_isShared_3086_ == 0)
{
lean_ctor_set_tag(v___x_3085_, 8);
lean_ctor_set(v___x_3085_, 1, v___x_3089_);
lean_ctor_set(v___x_3085_, 0, v___x_3088_);
v___x_3091_ = v___x_3085_;
goto v_reusejp_3090_;
}
else
{
lean_object* v_reuseFailAlloc_3095_; 
v_reuseFailAlloc_3095_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3095_, 0, v___x_3088_);
lean_ctor_set(v_reuseFailAlloc_3095_, 1, v___x_3089_);
v___x_3091_ = v_reuseFailAlloc_3095_;
goto v_reusejp_3090_;
}
v_reusejp_3090_:
{
lean_object* v___x_3092_; lean_object* v___y_3093_; uint8_t v___y_3094_; 
v___x_3092_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3092_, 0, v___x_3091_);
lean_ctor_set(v___x_3092_, 1, v___x_3087_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7___redArg(v___x_3092_, v___y_3071_, v___y_3072_, v___y_3073_, v___y_3074_, v___y_3075_, v___y_3076_);
v___y_3093_ = _res.v0;
v___y_3094_ = _res.v1;
}
lean_dec_ref(v___y_3075_);
struct lean_results_1 _res = {v___y_3093_, v___y_3094_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v___y_3075_);
lean_dec(v___y_3068_);
struct lean_results_1 _res = {v___y_3078_, v___y_3079_};
return _res;
}
}
else
{
lean_dec_ref(v___y_3075_);
lean_dec(v___y_3068_);
struct lean_results_1 _res = {v___y_3078_, v___y_3079_};
return _res;
}
}
}
v___jp_3099_:
{
lean_object* v___y_3106_; uint8_t v___y_3107_; 
lean_inc(v___y_3068_);
{
struct lean_results_1 _res = l_Lean_Meta_getMVars(v___y_3068_, v___y_3102_, v___y_3103_, v___y_3104_, v___y_3105_);
v___y_3106_ = _res.v0;
v___y_3107_ = _res.v1;
}
if (v___y_3107_ == 0)
{
lean_object* v___y_3108_; uint8_t v___y_3109_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_logUnassignedUsingErrorInfos(v___y_3106_, v___x_3052_, v___y_3100_, v___y_3101_, v___y_3102_, v___y_3103_, v___y_3104_, v___y_3105_);
v___y_3108_ = _res.v0;
v___y_3109_ = _res.v1;
}
lean_dec(v___y_3106_);
if (v___y_3109_ == 0)
{
uint8_t v___x_3110_; 
v___x_3110_ = lean_unbox(v___y_3108_);
lean_dec(v___y_3108_);
if (v___x_3110_ == 0)
{
v___y_3071_ = v___y_3100_;
v___y_3072_ = v___y_3101_;
v___y_3073_ = v___y_3102_;
v___y_3074_ = v___y_3103_;
v___y_3075_ = v___y_3104_;
v___y_3076_ = v___y_3105_;
goto v___jp_3070_;
}
else
{
lean_object* v___y_3111_; uint8_t v___y_3112_; uint8_t v_tag_3113_; 
lean_dec_ref(v___y_3104_);
lean_dec(v___y_3068_);
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__8___redArg();
v___y_3111_ = _res.v0;
v___y_3112_ = _res.v1;
}
v_tag_3113_ = 1;
struct lean_results_1 _res = {v___y_3111_, v_tag_3113_};
return _res;
}
}
else
{
uint8_t v_tag_3114_; 
lean_dec_ref(v___y_3104_);
lean_dec(v___y_3068_);
v_tag_3114_ = 1;
struct lean_results_1 _res = {v___y_3108_, v_tag_3114_};
return _res;
}
}
else
{
uint8_t v_tag_3115_; 
lean_dec_ref(v___y_3104_);
lean_dec(v___y_3068_);
v_tag_3115_ = 1;
struct lean_results_1 _res = {v___y_3106_, v_tag_3115_};
return _res;
}
}
v___jp_3116_:
{
lean_object* v___x_3123_; lean_object* v___x_3124_; lean_object* v___x_3125_; lean_object* v___y_3126_; uint8_t v___y_3127_; uint8_t v_tag_3128_; 
v___x_3123_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__12, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__12_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2_spec__4___closed__12);
v___x_3124_ = l_Lean_indentExpr(v___y_3068_);
v___x_3125_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3125_, 0, v___x_3123_);
lean_ctor_set(v___x_3125_, 1, v___x_3124_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7___redArg(v___x_3125_, v___y_3117_, v___y_3118_, v___y_3119_, v___y_3120_, v___y_3121_, v___y_3122_);
v___y_3126_ = _res.v0;
v___y_3127_ = _res.v1;
}
lean_dec_ref(v___y_3121_);
v_tag_3128_ = 1;
struct lean_results_1 _res = {v___y_3126_, v_tag_3128_};
return _res;
}
}
else
{
uint8_t v_tag_3134_; 
lean_dec_ref_known(v___x_3065_, 3);
v_tag_3134_ = 1;
struct lean_results_1 _res = {v___y_3066_, v_tag_3134_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0___boxed(lean_object* v_stx_3135_, lean_object* v_a_3136_, lean_object* v_a_3137_, lean_object* v_a_3138_, lean_object* v_a_3139_, lean_object* v_a_3140_, lean_object* v_a_3141_, lean_object* v_a_3142_){
_start:
{
lean_object* v_res_3143_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0(v_stx_3135_, v_a_3136_, v_a_3137_, v_a_3138_, v_a_3139_, v_a_3140_, v_a_3141_);
v_res_3143_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3143_, 0, _res.v0);
}
lean_dec(v_a_3141_);
lean_dec_ref(v_a_3140_);
lean_dec(v_a_3139_);
lean_dec_ref(v_a_3138_);
lean_dec(v_a_3137_);
lean_dec_ref(v_a_3136_);
return v_res_3143_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0(lean_object* v_stx_3144_, lean_object* v_a_3145_, lean_object* v_a_3146_, lean_object* v_a_3147_, lean_object* v_a_3148_, lean_object* v_a_3149_, lean_object* v_a_3150_){
_start:
{
lean_object* v_toCold_3152_; lean_object* v_currRecDepth_3153_; lean_object* v_ref_3154_; uint16_t v_optionFlags_3155_; uint8_t v_suppressElabErrors_3156_; uint8_t v_checkDeprecated_3157_; uint8_t v_isRecordingDeps_3158_; lean_object* v___x_3159_; lean_object* v_ref_3160_; lean_object* v___x_3161_; lean_object* v___y_3162_; uint8_t v___y_3163_; 
v_toCold_3152_ = lean_ctor_get(v_a_3149_, 0);
v_currRecDepth_3153_ = lean_ctor_get(v_a_3149_, 1);
v_ref_3154_ = lean_ctor_get(v_a_3149_, 2);
v_optionFlags_3155_ = lean_ctor_get_uint16(v_a_3149_, sizeof(void*)*3);
v_suppressElabErrors_3156_ = lean_ctor_get_uint8(v_a_3149_, sizeof(void*)*3 + 2);
v_checkDeprecated_3157_ = lean_ctor_get_uint8(v_a_3149_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3158_ = lean_ctor_get_uint8(v_a_3149_, sizeof(void*)*3 + 4);
v___x_3159_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v_ref_3160_ = l_Lean_replaceRef(v_stx_3144_, v_ref_3154_);
lean_inc(v_currRecDepth_3153_);
lean_inc_ref(v_toCold_3152_);
v___x_3161_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3161_, 0, v_toCold_3152_);
lean_ctor_set(v___x_3161_, 1, v_currRecDepth_3153_);
lean_ctor_set(v___x_3161_, 2, v_ref_3160_);
lean_ctor_set_uint16(v___x_3161_, sizeof(void*)*3, v_optionFlags_3155_);
lean_ctor_set_uint8(v___x_3161_, sizeof(void*)*3 + 2, v_suppressElabErrors_3156_);
lean_ctor_set_uint8(v___x_3161_, sizeof(void*)*3 + 3, v_checkDeprecated_3157_);
lean_ctor_set_uint8(v___x_3161_, sizeof(void*)*3 + 4, v_isRecordingDeps_3158_);
lean_inc(v_stx_3144_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_instEvalTermTransparencyMode_evalTerm(v_stx_3144_, v_a_3145_, v_a_3146_, v_a_3147_, v_a_3148_, v___x_3161_, v_a_3150_);
v___y_3162_ = _res.v0;
v___y_3163_ = _res.v1;
}
if (v___y_3163_ == 0)
{
lean_object* v_fst_3164_; uint8_t v_tag_3165_; 
lean_dec_ref_known(v___x_3161_, 3);
lean_dec(v_stx_3144_);
v_fst_3164_ = lean_ctor_get(v___y_3162_, 0);
lean_inc(v_fst_3164_);
lean_dec(v___y_3162_);
v_tag_3165_ = 0;
struct lean_results_1 _res = {v_fst_3164_, v_tag_3165_};
return _res;
}
else
{
lean_object* v___x_3166_; uint8_t v___x_3167_; 
lean_inc(v___y_3162_);
v___x_3166_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3166_, 0, v___y_3162_);
v___x_3167_ = l_Lean_Exception_isInterrupt(v___y_3162_);
if (v___x_3167_ == 0)
{
uint8_t v___x_3168_; 
lean_inc(v___y_3162_);
v___x_3168_ = l_Lean_Exception_isRuntime(v___y_3162_);
if (v___x_3168_ == 0)
{
if (lean_obj_tag(v___y_3162_) == 0)
{
lean_dec_ref_known(v___y_3162_, 2);
lean_dec_ref_known(v___x_3161_, 3);
lean_dec(v_stx_3144_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3166_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3166_);
lean_dec_ref(v___x_3166_);
return _res;
}
else
{
lean_object* v_id_3169_; uint8_t v___x_3170_; 
v_id_3169_ = lean_ctor_get(v___y_3162_, 0);
lean_inc(v_id_3169_);
lean_dec_ref_known(v___y_3162_, 2);
v___x_3170_ = l_Lean_instBEqInternalExceptionId_beq(v___x_3159_, v_id_3169_);
lean_dec(v_id_3169_);
if (v___x_3170_ == 0)
{
lean_dec_ref_known(v___x_3161_, 3);
lean_dec(v_stx_3144_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3166_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3166_);
lean_dec_ref(v___x_3166_);
return _res;
}
else
{
lean_object* v___y_3171_; uint8_t v___y_3172_; 
lean_dec_ref_known(v___x_3166_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0_spec__0(v_stx_3144_, v_a_3145_, v_a_3146_, v_a_3147_, v_a_3148_, v___x_3161_, v_a_3150_);
v___y_3171_ = _res.v0;
v___y_3172_ = _res.v1;
}
lean_dec_ref_known(v___x_3161_, 3);
struct lean_results_1 _res = {v___y_3171_, v___y_3172_};
return _res;
}
}
}
else
{
lean_dec(v___y_3162_);
lean_dec_ref_known(v___x_3161_, 3);
lean_dec(v_stx_3144_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3166_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3166_);
lean_dec_ref(v___x_3166_);
return _res;
}
}
else
{
lean_dec(v___y_3162_);
lean_dec_ref_known(v___x_3161_, 3);
lean_dec(v_stx_3144_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3166_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3166_);
lean_dec_ref(v___x_3166_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0___boxed(lean_object* v_stx_3173_, lean_object* v_a_3174_, lean_object* v_a_3175_, lean_object* v_a_3176_, lean_object* v_a_3177_, lean_object* v_a_3178_, lean_object* v_a_3179_, lean_object* v_a_3180_){
_start:
{
lean_object* v_res_3181_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0(v_stx_3173_, v_a_3174_, v_a_3175_, v_a_3176_, v_a_3177_, v_a_3178_, v_a_3179_);
v_res_3181_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3181_, 0, _res.v0);
}
lean_dec(v_a_3179_);
lean_dec_ref(v_a_3178_);
lean_dec(v_a_3177_);
lean_dec_ref(v_a_3176_);
lean_dec(v_a_3175_);
lean_dec_ref(v_a_3174_);
return v_res_3181_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0(lean_object* v_config_3213_, lean_object* v_item_3214_, lean_object* v___y_3215_, lean_object* v___y_3216_, lean_object* v___y_3217_, lean_object* v___y_3218_, lean_object* v___y_3219_, lean_object* v___y_3220_){
_start:
{
lean_object* v_item_3223_; lean_object* v___x_3227_; lean_object* v___y_3228_; uint8_t v___y_3229_; 
v___x_3227_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__4));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo(v_item_3214_, v___x_3227_, v___y_3215_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_);
v___y_3228_ = _res.v0;
v___y_3229_ = _res.v1;
}
if (v___y_3229_ == 0)
{
uint8_t v___x_3230_; 
lean_dec(v___y_3228_);
v___x_3230_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v_item_3214_);
if (v___x_3230_ == 0)
{
lean_object* v___x_3231_; lean_object* v___x_3232_; lean_object* v___x_3233_; uint8_t v___x_3234_; 
v___x_3231_ = l_Lean_Elab_ConfigEval_ConfigItem_getRootStr(v_item_3214_);
lean_inc_ref(v_item_3214_);
v___x_3232_ = l_Lean_Elab_ConfigEval_ConfigItem_shift(v_item_3214_);
v___x_3233_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__1));
v___x_3234_ = lean_string_dec_eq(v___x_3231_, v___x_3233_);
if (v___x_3234_ == 0)
{
lean_object* v___x_3235_; uint8_t v___x_3236_; 
v___x_3235_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__2));
v___x_3236_ = lean_string_dec_eq(v___x_3231_, v___x_3235_);
if (v___x_3236_ == 0)
{
lean_object* v___x_3237_; uint8_t v___x_3238_; 
v___x_3237_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__3));
v___x_3238_ = lean_string_dec_eq(v___x_3231_, v___x_3237_);
if (v___x_3238_ == 0)
{
lean_object* v___x_3239_; uint8_t v___x_3240_; 
v___x_3239_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__4));
v___x_3240_ = lean_string_dec_eq(v___x_3231_, v___x_3239_);
if (v___x_3240_ == 0)
{
lean_object* v___x_3241_; uint8_t v___x_3242_; 
v___x_3241_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__5));
v___x_3242_ = lean_string_dec_eq(v___x_3231_, v___x_3241_);
lean_dec_ref(v___x_3231_);
if (v___x_3242_ == 0)
{
lean_dec_ref(v_item_3214_);
lean_dec_ref(v_config_3213_);
v_item_3223_ = v___x_3232_;
goto v___jp_3222_;
}
else
{
lean_object* v___x_3243_; lean_object* v___y_3244_; uint8_t v___y_3245_; 
v___x_3243_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__6));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_3214_, v___x_3243_, v___y_3215_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_);
v___y_3244_ = _res.v0;
v___y_3245_ = _res.v1;
}
if (v___y_3245_ == 0)
{
uint8_t v___x_3246_; 
lean_dec(v___y_3244_);
v___x_3246_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_3232_);
if (v___x_3246_ == 0)
{
lean_dec_ref(v_item_3214_);
lean_dec_ref(v_config_3213_);
v_item_3223_ = v___x_3232_;
goto v___jp_3222_;
}
else
{
lean_object* v___y_3247_; uint8_t v___y_3248_; 
lean_dec_ref(v___x_3232_);
lean_inc_ref(v_item_3214_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool(v_item_3214_, v___y_3215_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_);
v___y_3247_ = _res.v0;
v___y_3248_ = _res.v1;
}
if (v___y_3248_ == 0)
{
lean_object* v_value_3249_; lean_object* v___y_3250_; uint8_t v___y_3251_; 
lean_dec(v___y_3247_);
v_value_3249_ = lean_ctor_get(v_item_3214_, 2);
lean_inc(v_value_3249_);
lean_dec_ref(v_item_3214_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__0(v_value_3249_, v___y_3215_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_);
v___y_3250_ = _res.v0;
v___y_3251_ = _res.v1;
}
if (v___y_3251_ == 0)
{
uint8_t v_offsetCnstrs_3252_; lean_object* v_occs_3253_; uint8_t v_newGoals_3254_; lean_object* v___x_3256_; uint8_t v_isShared_3257_; uint8_t v_isSharedCheck_3263_; 
v_offsetCnstrs_3252_ = lean_ctor_get_uint8(v_config_3213_, sizeof(void*)*1 + 1);
v_occs_3253_ = lean_ctor_get(v_config_3213_, 0);
v_newGoals_3254_ = lean_ctor_get_uint8(v_config_3213_, sizeof(void*)*1 + 2);
v_isSharedCheck_3263_ = !lean_is_exclusive(v_config_3213_);
if (v_isSharedCheck_3263_ == 0)
{
v___x_3256_ = v_config_3213_;
v_isShared_3257_ = v_isSharedCheck_3263_;
goto v_resetjp_3255_;
}
else
{
lean_inc(v_occs_3253_);
lean_dec(v_config_3213_);
v___x_3256_ = lean_box(0);
v_isShared_3257_ = v_isSharedCheck_3263_;
goto v_resetjp_3255_;
}
v_resetjp_3255_:
{
lean_object* v___x_3259_; 
if (v_isShared_3257_ == 0)
{
v___x_3259_ = v___x_3256_;
goto v_reusejp_3258_;
}
else
{
lean_object* v_reuseFailAlloc_3262_; 
v_reuseFailAlloc_3262_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v_reuseFailAlloc_3262_, 0, v_occs_3253_);
v___x_3259_ = v_reuseFailAlloc_3262_;
goto v_reusejp_3258_;
}
v_reusejp_3258_:
{
uint8_t v___x_3260_; uint8_t v_tag_3261_; 
v___x_3260_ = lean_unbox(v___y_3250_);
lean_dec(v___y_3250_);
lean_ctor_set_uint8(v___x_3259_, sizeof(void*)*1, v___x_3260_);
lean_ctor_set_uint8(v___x_3259_, sizeof(void*)*1 + 1, v_offsetCnstrs_3252_);
lean_ctor_set_uint8(v___x_3259_, sizeof(void*)*1 + 2, v_newGoals_3254_);
v_tag_3261_ = 0;
struct lean_results_1 _res = {v___x_3259_, v_tag_3261_};
return _res;
}
}
}
else
{
uint8_t v_tag_3264_; 
lean_dec_ref(v_config_3213_);
v_tag_3264_ = 1;
struct lean_results_1 _res = {v___y_3250_, v_tag_3264_};
return _res;
}
}
else
{
uint8_t v_tag_3265_; 
lean_dec_ref(v_item_3214_);
lean_dec_ref(v_config_3213_);
v_tag_3265_ = 1;
struct lean_results_1 _res = {v___y_3247_, v_tag_3265_};
return _res;
}
}
}
else
{
uint8_t v_tag_3266_; 
lean_dec_ref(v___x_3232_);
lean_dec_ref(v_item_3214_);
lean_dec_ref(v_config_3213_);
v_tag_3266_ = 1;
struct lean_results_1 _res = {v___y_3244_, v_tag_3266_};
return _res;
}
}
}
else
{
lean_object* v___x_3267_; lean_object* v___y_3268_; uint8_t v___y_3269_; 
lean_dec_ref(v___x_3231_);
v___x_3267_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__7));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_3214_, v___x_3267_, v___y_3215_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_);
v___y_3268_ = _res.v0;
v___y_3269_ = _res.v1;
}
if (v___y_3269_ == 0)
{
uint8_t v___x_3270_; 
lean_dec(v___y_3268_);
v___x_3270_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_3232_);
if (v___x_3270_ == 0)
{
lean_dec_ref(v_item_3214_);
lean_dec_ref(v_config_3213_);
v_item_3223_ = v___x_3232_;
goto v___jp_3222_;
}
else
{
lean_object* v___y_3271_; uint8_t v___y_3272_; 
lean_dec_ref(v___x_3232_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_3214_, v___y_3215_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_);
v___y_3271_ = _res.v0;
v___y_3272_ = _res.v1;
}
if (v___y_3272_ == 0)
{
uint8_t v_transparency_3273_; lean_object* v_occs_3274_; uint8_t v_newGoals_3275_; lean_object* v___x_3277_; uint8_t v_isShared_3278_; uint8_t v_isSharedCheck_3284_; 
v_transparency_3273_ = lean_ctor_get_uint8(v_config_3213_, sizeof(void*)*1);
v_occs_3274_ = lean_ctor_get(v_config_3213_, 0);
v_newGoals_3275_ = lean_ctor_get_uint8(v_config_3213_, sizeof(void*)*1 + 2);
v_isSharedCheck_3284_ = !lean_is_exclusive(v_config_3213_);
if (v_isSharedCheck_3284_ == 0)
{
v___x_3277_ = v_config_3213_;
v_isShared_3278_ = v_isSharedCheck_3284_;
goto v_resetjp_3276_;
}
else
{
lean_inc(v_occs_3274_);
lean_dec(v_config_3213_);
v___x_3277_ = lean_box(0);
v_isShared_3278_ = v_isSharedCheck_3284_;
goto v_resetjp_3276_;
}
v_resetjp_3276_:
{
lean_object* v___x_3280_; 
if (v_isShared_3278_ == 0)
{
v___x_3280_ = v___x_3277_;
goto v_reusejp_3279_;
}
else
{
lean_object* v_reuseFailAlloc_3283_; 
v_reuseFailAlloc_3283_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v_reuseFailAlloc_3283_, 0, v_occs_3274_);
lean_ctor_set_uint8(v_reuseFailAlloc_3283_, sizeof(void*)*1, v_transparency_3273_);
v___x_3280_ = v_reuseFailAlloc_3283_;
goto v_reusejp_3279_;
}
v_reusejp_3279_:
{
uint8_t v___x_3281_; uint8_t v_tag_3282_; 
v___x_3281_ = lean_unbox(v___y_3271_);
lean_dec(v___y_3271_);
lean_ctor_set_uint8(v___x_3280_, sizeof(void*)*1 + 1, v___x_3281_);
lean_ctor_set_uint8(v___x_3280_, sizeof(void*)*1 + 2, v_newGoals_3275_);
v_tag_3282_ = 0;
struct lean_results_1 _res = {v___x_3280_, v_tag_3282_};
return _res;
}
}
}
else
{
uint8_t v_tag_3285_; 
lean_dec_ref(v_config_3213_);
v_tag_3285_ = 1;
struct lean_results_1 _res = {v___y_3271_, v_tag_3285_};
return _res;
}
}
}
else
{
uint8_t v_tag_3286_; 
lean_dec_ref(v___x_3232_);
lean_dec_ref(v_item_3214_);
lean_dec_ref(v_config_3213_);
v_tag_3286_ = 1;
struct lean_results_1 _res = {v___y_3268_, v_tag_3286_};
return _res;
}
}
}
else
{
lean_object* v___x_3287_; lean_object* v___y_3288_; uint8_t v___y_3289_; 
lean_dec_ref(v___x_3231_);
v___x_3287_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__8));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_3214_, v___x_3287_, v___y_3215_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_);
v___y_3288_ = _res.v0;
v___y_3289_ = _res.v1;
}
if (v___y_3289_ == 0)
{
uint8_t v___x_3290_; 
lean_dec(v___y_3288_);
v___x_3290_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_3232_);
if (v___x_3290_ == 0)
{
lean_dec_ref(v_item_3214_);
lean_dec_ref(v_config_3213_);
v_item_3223_ = v___x_3232_;
goto v___jp_3222_;
}
else
{
lean_object* v___y_3291_; uint8_t v___y_3292_; 
lean_dec_ref(v___x_3232_);
lean_inc_ref(v_item_3214_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool(v_item_3214_, v___y_3215_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_);
v___y_3291_ = _res.v0;
v___y_3292_ = _res.v1;
}
if (v___y_3292_ == 0)
{
lean_object* v_value_3293_; lean_object* v___y_3294_; uint8_t v___y_3295_; 
lean_dec(v___y_3291_);
v_value_3293_ = lean_ctor_get(v_item_3214_, 2);
lean_inc(v_value_3293_);
lean_dec_ref(v_item_3214_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__1(v_value_3293_, v___y_3215_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_);
v___y_3294_ = _res.v0;
v___y_3295_ = _res.v1;
}
if (v___y_3295_ == 0)
{
uint8_t v_transparency_3296_; uint8_t v_offsetCnstrs_3297_; uint8_t v_newGoals_3298_; lean_object* v___x_3300_; uint8_t v_isShared_3301_; uint8_t v_isSharedCheck_3306_; 
v_transparency_3296_ = lean_ctor_get_uint8(v_config_3213_, sizeof(void*)*1);
v_offsetCnstrs_3297_ = lean_ctor_get_uint8(v_config_3213_, sizeof(void*)*1 + 1);
v_newGoals_3298_ = lean_ctor_get_uint8(v_config_3213_, sizeof(void*)*1 + 2);
v_isSharedCheck_3306_ = !lean_is_exclusive(v_config_3213_);
if (v_isSharedCheck_3306_ == 0)
{
lean_object* v_unused_3307_; 
v_unused_3307_ = lean_ctor_get(v_config_3213_, 0);
lean_dec(v_unused_3307_);
v___x_3300_ = v_config_3213_;
v_isShared_3301_ = v_isSharedCheck_3306_;
goto v_resetjp_3299_;
}
else
{
lean_dec(v_config_3213_);
v___x_3300_ = lean_box(0);
v_isShared_3301_ = v_isSharedCheck_3306_;
goto v_resetjp_3299_;
}
v_resetjp_3299_:
{
lean_object* v___x_3303_; 
if (v_isShared_3301_ == 0)
{
lean_ctor_set(v___x_3300_, 0, v___y_3294_);
v___x_3303_ = v___x_3300_;
goto v_reusejp_3302_;
}
else
{
lean_object* v_reuseFailAlloc_3305_; 
v_reuseFailAlloc_3305_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v_reuseFailAlloc_3305_, 0, v___y_3294_);
lean_ctor_set_uint8(v_reuseFailAlloc_3305_, sizeof(void*)*1, v_transparency_3296_);
lean_ctor_set_uint8(v_reuseFailAlloc_3305_, sizeof(void*)*1 + 1, v_offsetCnstrs_3297_);
lean_ctor_set_uint8(v_reuseFailAlloc_3305_, sizeof(void*)*1 + 2, v_newGoals_3298_);
v___x_3303_ = v_reuseFailAlloc_3305_;
goto v_reusejp_3302_;
}
v_reusejp_3302_:
{
uint8_t v_tag_3304_; 
v_tag_3304_ = 0;
struct lean_results_1 _res = {v___x_3303_, v_tag_3304_};
return _res;
}
}
}
else
{
uint8_t v_tag_3308_; 
lean_dec_ref(v_config_3213_);
v_tag_3308_ = 1;
struct lean_results_1 _res = {v___y_3294_, v_tag_3308_};
return _res;
}
}
else
{
uint8_t v_tag_3309_; 
lean_dec_ref(v_item_3214_);
lean_dec_ref(v_config_3213_);
v_tag_3309_ = 1;
struct lean_results_1 _res = {v___y_3291_, v_tag_3309_};
return _res;
}
}
}
else
{
uint8_t v_tag_3310_; 
lean_dec_ref(v___x_3232_);
lean_dec_ref(v_item_3214_);
lean_dec_ref(v_config_3213_);
v_tag_3310_ = 1;
struct lean_results_1 _res = {v___y_3288_, v_tag_3310_};
return _res;
}
}
}
else
{
lean_object* v___x_3311_; lean_object* v___y_3312_; uint8_t v___y_3313_; 
lean_dec_ref(v___x_3231_);
v___x_3311_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__9));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_3214_, v___x_3311_, v___y_3215_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_);
v___y_3312_ = _res.v0;
v___y_3313_ = _res.v1;
}
if (v___y_3313_ == 0)
{
uint8_t v___x_3314_; 
lean_dec(v___y_3312_);
v___x_3314_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_3232_);
if (v___x_3314_ == 0)
{
lean_dec_ref(v_item_3214_);
lean_dec_ref(v_config_3213_);
v_item_3223_ = v___x_3232_;
goto v___jp_3222_;
}
else
{
lean_object* v___y_3315_; uint8_t v___y_3316_; 
lean_dec_ref(v___x_3232_);
lean_inc_ref(v_item_3214_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool(v_item_3214_, v___y_3215_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_);
v___y_3315_ = _res.v0;
v___y_3316_ = _res.v1;
}
if (v___y_3316_ == 0)
{
lean_object* v_value_3317_; lean_object* v___y_3318_; uint8_t v___y_3319_; 
lean_dec(v___y_3315_);
v_value_3317_ = lean_ctor_get(v_item_3214_, 2);
lean_inc(v_value_3317_);
lean_dec_ref(v_item_3214_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__2(v_value_3317_, v___y_3215_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_);
v___y_3318_ = _res.v0;
v___y_3319_ = _res.v1;
}
if (v___y_3319_ == 0)
{
uint8_t v_transparency_3320_; uint8_t v_offsetCnstrs_3321_; lean_object* v_occs_3322_; lean_object* v___x_3324_; uint8_t v_isShared_3325_; uint8_t v_isSharedCheck_3331_; 
v_transparency_3320_ = lean_ctor_get_uint8(v_config_3213_, sizeof(void*)*1);
v_offsetCnstrs_3321_ = lean_ctor_get_uint8(v_config_3213_, sizeof(void*)*1 + 1);
v_occs_3322_ = lean_ctor_get(v_config_3213_, 0);
v_isSharedCheck_3331_ = !lean_is_exclusive(v_config_3213_);
if (v_isSharedCheck_3331_ == 0)
{
v___x_3324_ = v_config_3213_;
v_isShared_3325_ = v_isSharedCheck_3331_;
goto v_resetjp_3323_;
}
else
{
lean_inc(v_occs_3322_);
lean_dec(v_config_3213_);
v___x_3324_ = lean_box(0);
v_isShared_3325_ = v_isSharedCheck_3331_;
goto v_resetjp_3323_;
}
v_resetjp_3323_:
{
lean_object* v___x_3327_; 
if (v_isShared_3325_ == 0)
{
v___x_3327_ = v___x_3324_;
goto v_reusejp_3326_;
}
else
{
lean_object* v_reuseFailAlloc_3330_; 
v_reuseFailAlloc_3330_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v_reuseFailAlloc_3330_, 0, v_occs_3322_);
lean_ctor_set_uint8(v_reuseFailAlloc_3330_, sizeof(void*)*1, v_transparency_3320_);
lean_ctor_set_uint8(v_reuseFailAlloc_3330_, sizeof(void*)*1 + 1, v_offsetCnstrs_3321_);
v___x_3327_ = v_reuseFailAlloc_3330_;
goto v_reusejp_3326_;
}
v_reusejp_3326_:
{
uint8_t v___x_3328_; uint8_t v_tag_3329_; 
v___x_3328_ = lean_unbox(v___y_3318_);
lean_dec(v___y_3318_);
lean_ctor_set_uint8(v___x_3327_, sizeof(void*)*1 + 2, v___x_3328_);
v_tag_3329_ = 0;
struct lean_results_1 _res = {v___x_3327_, v_tag_3329_};
return _res;
}
}
}
else
{
uint8_t v_tag_3332_; 
lean_dec_ref(v_config_3213_);
v_tag_3332_ = 1;
struct lean_results_1 _res = {v___y_3318_, v_tag_3332_};
return _res;
}
}
else
{
uint8_t v_tag_3333_; 
lean_dec_ref(v_item_3214_);
lean_dec_ref(v_config_3213_);
v_tag_3333_ = 1;
struct lean_results_1 _res = {v___y_3315_, v_tag_3333_};
return _res;
}
}
}
else
{
uint8_t v_tag_3334_; 
lean_dec_ref(v___x_3232_);
lean_dec_ref(v_item_3214_);
lean_dec_ref(v_config_3213_);
v_tag_3334_ = 1;
struct lean_results_1 _res = {v___y_3312_, v_tag_3334_};
return _res;
}
}
}
else
{
uint8_t v___x_3335_; 
lean_dec_ref(v___x_3231_);
lean_dec_ref(v_config_3213_);
v___x_3335_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_3232_);
if (v___x_3335_ == 0)
{
lean_dec_ref(v_item_3214_);
v_item_3223_ = v___x_3232_;
goto v___jp_3222_;
}
else
{
lean_object* v_value_3336_; 
lean_dec_ref(v___x_3232_);
v_value_3336_ = lean_ctor_get(v_item_3214_, 2);
lean_inc(v_value_3336_);
lean_dec_ref(v_item_3214_);
return l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3(v_value_3336_, v___y_3215_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_);
}
}
}
else
{
lean_dec_ref(v_config_3213_);
v_item_3223_ = v_item_3214_;
goto v___jp_3222_;
}
}
else
{
uint8_t v_tag_3339_; 
lean_dec_ref(v_item_3214_);
lean_dec_ref(v_config_3213_);
v_tag_3339_ = 1;
struct lean_results_1 _res = {v___y_3228_, v_tag_3339_};
return _res;
}
v___jp_3222_:
{
lean_object* v___x_3224_; 
v___x_3224_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___closed__0));
return l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg(v_item_3223_, v___x_3224_, v___y_3215_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0___boxed(lean_object* v_config_3340_, lean_object* v_item_3341_, lean_object* v___y_3342_, lean_object* v___y_3343_, lean_object* v___y_3344_, lean_object* v___y_3345_, lean_object* v___y_3346_, lean_object* v___y_3347_, lean_object* v___y_3348_){
_start:
{
lean_object* v_res_3349_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___lam__0(v_config_3340_, v_item_3341_, v___y_3342_, v___y_3343_, v___y_3344_, v___y_3345_, v___y_3346_, v___y_3347_);
v_res_3349_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3349_, 0, _res.v0);
}
lean_dec(v___y_3347_);
lean_dec_ref(v___y_3346_);
lean_dec(v___y_3345_);
lean_dec_ref(v___y_3344_);
lean_dec(v___y_3343_);
lean_dec_ref(v___y_3342_);
return v_res_3349_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__6(lean_object* v_e_3352_, lean_object* v___y_3353_, lean_object* v___y_3354_, lean_object* v___y_3355_, lean_object* v___y_3356_, lean_object* v___y_3357_, lean_object* v___y_3358_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__6___redArg(v_e_3352_, v___y_3356_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__6___boxed(lean_object* v_e_3362_, lean_object* v___y_3363_, lean_object* v___y_3364_, lean_object* v___y_3365_, lean_object* v___y_3366_, lean_object* v___y_3367_, lean_object* v___y_3368_, lean_object* v___y_3369_){
_start:
{
lean_object* v_res_3370_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__6(v_e_3362_, v___y_3363_, v___y_3364_, v___y_3365_, v___y_3366_, v___y_3367_, v___y_3368_);
v_res_3370_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3370_, 0, _res.v0);
}
lean_dec(v___y_3368_);
lean_dec_ref(v___y_3367_);
lean_dec(v___y_3366_);
lean_dec_ref(v___y_3365_);
lean_dec(v___y_3364_);
lean_dec_ref(v___y_3363_);
return v_res_3370_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__8(lean_object* v_00_u03b1_3371_, lean_object* v___y_3372_, lean_object* v___y_3373_, lean_object* v___y_3374_, lean_object* v___y_3375_, lean_object* v___y_3376_, lean_object* v___y_3377_){
_start:
{
return l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__8___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__8___boxed(lean_object* v_00_u03b1_3381_, lean_object* v___y_3382_, lean_object* v___y_3383_, lean_object* v___y_3384_, lean_object* v___y_3385_, lean_object* v___y_3386_, lean_object* v___y_3387_, lean_object* v___y_3388_){
_start:
{
lean_object* v_res_3389_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__8(v_00_u03b1_3381_, v___y_3382_, v___y_3383_, v___y_3384_, v___y_3385_, v___y_3386_, v___y_3387_);
v_res_3389_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3389_, 0, _res.v0);
}
lean_dec(v___y_3387_);
lean_dec_ref(v___y_3386_);
lean_dec(v___y_3385_);
lean_dec_ref(v___y_3384_);
lean_dec(v___y_3383_);
lean_dec_ref(v___y_3382_);
return v_res_3389_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7(lean_object* v_00_u03b1_3390_, lean_object* v_msg_3391_, lean_object* v___y_3392_, lean_object* v___y_3393_, lean_object* v___y_3394_, lean_object* v___y_3395_, lean_object* v___y_3396_, lean_object* v___y_3397_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7___redArg(v_msg_3391_, v___y_3392_, v___y_3393_, v___y_3394_, v___y_3395_, v___y_3396_, v___y_3397_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7___boxed(lean_object* v_00_u03b1_3401_, lean_object* v_msg_3402_, lean_object* v___y_3403_, lean_object* v___y_3404_, lean_object* v___y_3405_, lean_object* v___y_3406_, lean_object* v___y_3407_, lean_object* v___y_3408_, lean_object* v___y_3409_){
_start:
{
lean_object* v_res_3410_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7(v_00_u03b1_3401_, v_msg_3402_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_, v___y_3408_);
v_res_3410_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3410_, 0, _res.v0);
}
lean_dec(v___y_3408_);
lean_dec_ref(v___y_3407_);
lean_dec(v___y_3406_);
lean_dec_ref(v___y_3405_);
lean_dec(v___y_3404_);
lean_dec_ref(v___y_3403_);
return v_res_3410_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8(lean_object* v_msgData_3411_, lean_object* v_macroStack_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg(v_msgData_3411_, v_macroStack_3412_, v___y_3417_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8___boxed(lean_object* v_msgData_3422_, lean_object* v_macroStack_3423_, lean_object* v___y_3424_, lean_object* v___y_3425_, lean_object* v___y_3426_, lean_object* v___y_3427_, lean_object* v___y_3428_, lean_object* v___y_3429_, lean_object* v___y_3430_){
_start:
{
lean_object* v_res_3431_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem_spec__3_spec__7_spec__8(v_msgData_3422_, v_macroStack_3423_, v___y_3424_, v___y_3425_, v___y_3426_, v___y_3427_, v___y_3428_, v___y_3429_);
v_res_3431_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3431_, 0, _res.v0);
}
lean_dec(v___y_3429_);
lean_dec_ref(v___y_3428_);
lean_dec(v___y_3427_);
lean_dec_ref(v___y_3426_);
lean_dec(v___y_3425_);
lean_dec_ref(v___y_3424_);
return v_res_3431_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_elabRewriteConfig___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_3432_; lean_object* v___x_3433_; lean_object* v___x_3434_; 
v___x_3432_ = lean_box(0);
v___x_3433_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___closed__4));
v___x_3434_ = l_Lean_mkConst(v___x_3433_, v___x_3432_);
return v___x_3434_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_elabRewriteConfig___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_3435_; lean_object* v___x_3436_; 
v___x_3435_ = lean_obj_once(&l_Lean_Elab_Tactic_elabRewriteConfig___redArg___lam__0___closed__0, &l_Lean_Elab_Tactic_elabRewriteConfig___redArg___lam__0___closed__0_once, _init_l_Lean_Elab_Tactic_elabRewriteConfig___redArg___lam__0___closed__0);
v___x_3436_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3436_, 0, v___x_3435_);
return v___x_3436_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabRewriteConfig___redArg___lam__0(lean_object* v_cfg_3437_, lean_object* v_cfgItem_3438_, lean_object* v___y_3439_, lean_object* v___y_3440_, lean_object* v___y_3441_, lean_object* v___y_3442_, lean_object* v___y_3443_, lean_object* v___y_3444_){
_start:
{
lean_object* v___x_3446_; 
v___x_3446_ = lean_obj_once(&l_Lean_Elab_Tactic_elabRewriteConfig___redArg___lam__0___closed__1, &l_Lean_Elab_Tactic_elabRewriteConfig___redArg___lam__0___closed__1_once, _init_l_Lean_Elab_Tactic_elabRewriteConfig___redArg___lam__0___closed__1);
return l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg(v_cfg_3437_, v_cfgItem_3438_, v___x_3446_, v___y_3439_, v___y_3440_, v___y_3441_, v___y_3442_, v___y_3443_, v___y_3444_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabRewriteConfig___redArg___lam__0___boxed(lean_object* v_cfg_3449_, lean_object* v_cfgItem_3450_, lean_object* v___y_3451_, lean_object* v___y_3452_, lean_object* v___y_3453_, lean_object* v___y_3454_, lean_object* v___y_3455_, lean_object* v___y_3456_, lean_object* v___y_3457_){
_start:
{
lean_object* v_res_3458_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabRewriteConfig___redArg___lam__0(v_cfg_3449_, v_cfgItem_3450_, v___y_3451_, v___y_3452_, v___y_3453_, v___y_3454_, v___y_3455_, v___y_3456_);
v_res_3458_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3458_, 0, _res.v0);
}
lean_dec(v___y_3456_);
lean_dec_ref(v___y_3455_);
lean_dec(v___y_3454_);
lean_dec_ref(v___y_3453_);
lean_dec(v___y_3452_);
lean_dec_ref(v___y_3451_);
lean_dec(v_cfgItem_3450_);
return v_res_3458_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabRewriteConfig___redArg(lean_object* v_cfg_3460_, lean_object* v_init_3461_, uint8_t v_logExceptions_3462_, lean_object* v_a_3463_, lean_object* v_a_3464_, lean_object* v_a_3465_){
_start:
{
lean_object* v_onErr_3467_; lean_object* v_eval_3468_; 
v_onErr_3467_ = ((lean_object*)(l_Lean_Elab_Tactic_elabRewriteConfig___redArg___closed__0));
v_eval_3468_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_elabRewriteConfig_evalConfigItem___closed__0));
if (v_logExceptions_3462_ == 0)
{
return l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27___redArg(v_eval_3468_, v_init_3461_, v_cfg_3460_, v_onErr_3467_, v_logExceptions_3462_, v_a_3464_, v_a_3465_);
}
else
{
uint8_t v_recover_3471_; 
v_recover_3471_ = lean_ctor_get_uint8(v_a_3463_, sizeof(void*)*1);
return l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27___redArg(v_eval_3468_, v_init_3461_, v_cfg_3460_, v_onErr_3467_, v_recover_3471_, v_a_3464_, v_a_3465_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabRewriteConfig___redArg___boxed(lean_object* v_cfg_3474_, lean_object* v_init_3475_, lean_object* v_logExceptions_3476_, lean_object* v_a_3477_, lean_object* v_a_3478_, lean_object* v_a_3479_, lean_object* v_a_3480_){
_start:
{
uint8_t v_logExceptions_boxed_3481_; lean_object* v_res_3482_; 
v_logExceptions_boxed_3481_ = lean_unbox(v_logExceptions_3476_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabRewriteConfig___redArg(v_cfg_3474_, v_init_3475_, v_logExceptions_boxed_3481_, v_a_3477_, v_a_3478_, v_a_3479_);
v_res_3482_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3482_, 0, _res.v0);
}
lean_dec(v_a_3479_);
lean_dec_ref(v_a_3478_);
lean_dec_ref(v_a_3477_);
return v_res_3482_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabRewriteConfig(lean_object* v_cfg_3483_, lean_object* v_init_3484_, uint8_t v_logExceptions_3485_, lean_object* v_a_3486_, lean_object* v_a_3487_, lean_object* v_a_3488_, lean_object* v_a_3489_, lean_object* v_a_3490_, lean_object* v_a_3491_, lean_object* v_a_3492_, lean_object* v_a_3493_){
_start:
{
return l_Lean_Elab_Tactic_elabRewriteConfig___redArg(v_cfg_3483_, v_init_3484_, v_logExceptions_3485_, v_a_3486_, v_a_3492_, v_a_3493_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabRewriteConfig___boxed(lean_object* v_cfg_3497_, lean_object* v_init_3498_, lean_object* v_logExceptions_3499_, lean_object* v_a_3500_, lean_object* v_a_3501_, lean_object* v_a_3502_, lean_object* v_a_3503_, lean_object* v_a_3504_, lean_object* v_a_3505_, lean_object* v_a_3506_, lean_object* v_a_3507_, lean_object* v_a_3508_){
_start:
{
uint8_t v_logExceptions_boxed_3509_; lean_object* v_res_3510_; 
v_logExceptions_boxed_3509_ = lean_unbox(v_logExceptions_3499_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabRewriteConfig(v_cfg_3497_, v_init_3498_, v_logExceptions_boxed_3509_, v_a_3500_, v_a_3501_, v_a_3502_, v_a_3503_, v_a_3504_, v_a_3505_, v_a_3506_, v_a_3507_);
v_res_3510_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3510_, 0, _res.v0);
}
lean_dec(v_a_3507_);
lean_dec_ref(v_a_3506_);
lean_dec(v_a_3505_);
lean_dec_ref(v_a_3504_);
lean_dec(v_a_3503_);
lean_dec_ref(v_a_3502_);
lean_dec(v_a_3501_);
lean_dec_ref(v_a_3500_);
return v_res_3510_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalRewriteSeq___lam__0(lean_object* v_x_3521_, lean_object* v___y_3522_, lean_object* v___y_3523_, lean_object* v___y_3524_, lean_object* v___y_3525_, lean_object* v___y_3526_, lean_object* v___y_3527_, lean_object* v___y_3528_, lean_object* v___y_3529_){
_start:
{
lean_object* v___x_3531_; lean_object* v___x_3532_; lean_object* v___x_3533_; 
v___x_3531_ = ((lean_object*)(l_Lean_Elab_Tactic_evalRewriteSeq___lam__0___closed__1));
v___x_3532_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3532_, 0, v_x_3521_);
v___x_3533_ = ((lean_object*)(l_Lean_Elab_Tactic_evalRewriteSeq___lam__0___closed__5));
return l_Lean_Meta_throwTacticEx___redArg(v___x_3531_, v___x_3532_, v___x_3533_, v___y_3526_, v___y_3527_, v___y_3528_, v___y_3529_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalRewriteSeq___lam__0___boxed(lean_object* v_x_3536_, lean_object* v___y_3537_, lean_object* v___y_3538_, lean_object* v___y_3539_, lean_object* v___y_3540_, lean_object* v___y_3541_, lean_object* v___y_3542_, lean_object* v___y_3543_, lean_object* v___y_3544_, lean_object* v___y_3545_){
_start:
{
lean_object* v_res_3546_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalRewriteSeq___lam__0(v_x_3536_, v___y_3537_, v___y_3538_, v___y_3539_, v___y_3540_, v___y_3541_, v___y_3542_, v___y_3543_, v___y_3544_);
v_res_3546_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3546_, 0, _res.v0);
}
lean_dec(v___y_3544_);
lean_dec_ref(v___y_3543_);
lean_dec(v___y_3542_);
lean_dec_ref(v___y_3541_);
lean_dec(v___y_3540_);
lean_dec_ref(v___y_3539_);
lean_dec(v___y_3538_);
lean_dec_ref(v___y_3537_);
return v_res_3546_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalRewriteSeq___lam__1(lean_object* v_term_3547_, uint8_t v_symm_3548_, lean_object* v_a_3549_, lean_object* v_x_3550_, lean_object* v___y_3551_, lean_object* v___y_3552_, lean_object* v___y_3553_, lean_object* v___y_3554_, lean_object* v___y_3555_, lean_object* v___y_3556_, lean_object* v___y_3557_, lean_object* v___y_3558_){
_start:
{
return l_Lean_Elab_Tactic_rewriteLocalDecl(v_term_3547_, v_symm_3548_, v_x_3550_, v_a_3549_, v___y_3551_, v___y_3552_, v___y_3553_, v___y_3554_, v___y_3555_, v___y_3556_, v___y_3557_, v___y_3558_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalRewriteSeq___lam__1___boxed(lean_object* v_term_3562_, lean_object* v_symm_3563_, lean_object* v_a_3564_, lean_object* v_x_3565_, lean_object* v___y_3566_, lean_object* v___y_3567_, lean_object* v___y_3568_, lean_object* v___y_3569_, lean_object* v___y_3570_, lean_object* v___y_3571_, lean_object* v___y_3572_, lean_object* v___y_3573_, lean_object* v___y_3574_){
_start:
{
uint8_t v_symm_boxed_3575_; lean_object* v_res_3576_; 
v_symm_boxed_3575_ = lean_unbox(v_symm_3563_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalRewriteSeq___lam__1(v_term_3562_, v_symm_boxed_3575_, v_a_3564_, v_x_3565_, v___y_3566_, v___y_3567_, v___y_3568_, v___y_3569_, v___y_3570_, v___y_3571_, v___y_3572_, v___y_3573_);
v_res_3576_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3576_, 0, _res.v0);
}
lean_dec(v___y_3573_);
lean_dec_ref(v___y_3572_);
lean_dec(v___y_3571_);
lean_dec_ref(v___y_3570_);
lean_dec(v___y_3569_);
lean_dec_ref(v___y_3568_);
lean_dec(v___y_3567_);
lean_dec_ref(v___y_3566_);
return v_res_3576_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalRewriteSeq___lam__2(lean_object* v_a_3577_, lean_object* v___x_3578_, lean_object* v___f_3579_, uint8_t v_symm_3580_, lean_object* v_term_3581_, lean_object* v___y_3582_, lean_object* v___y_3583_, lean_object* v___y_3584_, lean_object* v___y_3585_, lean_object* v___y_3586_, lean_object* v___y_3587_, lean_object* v___y_3588_, lean_object* v___y_3589_){
_start:
{
lean_object* v___x_3591_; lean_object* v___f_3592_; lean_object* v___x_3593_; lean_object* v___x_3594_; 
v___x_3591_ = lean_box(v_symm_3580_);
lean_inc_ref(v_a_3577_);
lean_inc(v_term_3581_);
v___f_3592_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalRewriteSeq___lam__1___boxed), 13, 3);
lean_closure_set(v___f_3592_, 0, v_term_3581_);
lean_closure_set(v___f_3592_, 1, v___x_3591_);
lean_closure_set(v___f_3592_, 2, v_a_3577_);
v___x_3593_ = lean_box(v_symm_3580_);
v___x_3594_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_rewriteTarget___boxed), 12, 3);
lean_closure_set(v___x_3594_, 0, v_term_3581_);
lean_closure_set(v___x_3594_, 1, v___x_3593_);
lean_closure_set(v___x_3594_, 2, v_a_3577_);
return l_Lean_Elab_Tactic_withLocation(v___x_3578_, v___f_3592_, v___x_3594_, v___f_3579_, v___y_3582_, v___y_3583_, v___y_3584_, v___y_3585_, v___y_3586_, v___y_3587_, v___y_3588_, v___y_3589_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalRewriteSeq___lam__2___boxed(lean_object* v_a_3597_, lean_object* v___x_3598_, lean_object* v___f_3599_, lean_object* v_symm_3600_, lean_object* v_term_3601_, lean_object* v___y_3602_, lean_object* v___y_3603_, lean_object* v___y_3604_, lean_object* v___y_3605_, lean_object* v___y_3606_, lean_object* v___y_3607_, lean_object* v___y_3608_, lean_object* v___y_3609_, lean_object* v___y_3610_){
_start:
{
uint8_t v_symm_boxed_3611_; lean_object* v_res_3612_; 
v_symm_boxed_3611_ = lean_unbox(v_symm_3600_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalRewriteSeq___lam__2(v_a_3597_, v___x_3598_, v___f_3599_, v_symm_boxed_3611_, v_term_3601_, v___y_3602_, v___y_3603_, v___y_3604_, v___y_3605_, v___y_3606_, v___y_3607_, v___y_3608_, v___y_3609_);
v_res_3612_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3612_, 0, _res.v0);
}
lean_dec(v___y_3609_);
lean_dec_ref(v___y_3608_);
lean_dec(v___y_3607_);
lean_dec_ref(v___y_3606_);
lean_dec(v___y_3605_);
lean_dec_ref(v___y_3604_);
lean_dec(v___y_3603_);
lean_dec_ref(v___y_3602_);
lean_dec(v___x_3598_);
return v_res_3612_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalRewriteSeq(lean_object* v_stx_3619_, lean_object* v_a_3620_, lean_object* v_a_3621_, lean_object* v_a_3622_, lean_object* v_a_3623_, lean_object* v_a_3624_, lean_object* v_a_3625_, lean_object* v_a_3626_, lean_object* v_a_3627_){
_start:
{
lean_object* v___f_3629_; lean_object* v___x_3630_; lean_object* v___x_3631_; uint8_t v___x_3632_; lean_object* v___x_3633_; lean_object* v___y_3634_; uint8_t v___y_3635_; 
v___f_3629_ = ((lean_object*)(l_Lean_Elab_Tactic_evalRewriteSeq___closed__0));
v___x_3630_ = lean_unsigned_to_nat(1u);
v___x_3631_ = l_Lean_Syntax_getArg(v_stx_3619_, v___x_3630_);
v___x_3632_ = 1;
v___x_3633_ = ((lean_object*)(l_Lean_Elab_Tactic_evalRewriteSeq___closed__1));
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabRewriteConfig___redArg(v___x_3631_, v___x_3633_, v___x_3632_, v_a_3620_, v_a_3626_, v_a_3627_);
v___y_3634_ = _res.v0;
v___y_3635_ = _res.v1;
}
if (v___y_3635_ == 0)
{
lean_object* v___x_3636_; lean_object* v___x_3637_; lean_object* v___x_3638_; lean_object* v___f_3639_; lean_object* v___x_3640_; lean_object* v___x_3641_; lean_object* v___x_3642_; lean_object* v___x_3643_; lean_object* v___y_3644_; uint8_t v___y_3645_; 
v___x_3636_ = lean_unsigned_to_nat(3u);
v___x_3637_ = l_Lean_Syntax_getArg(v_stx_3619_, v___x_3636_);
v___x_3638_ = l_Lean_Elab_Tactic_expandOptLocation(v___x_3637_);
lean_dec(v___x_3637_);
v___f_3639_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalRewriteSeq___lam__2___boxed), 14, 3);
lean_closure_set(v___f_3639_, 0, v___y_3634_);
lean_closure_set(v___f_3639_, 1, v___x_3638_);
lean_closure_set(v___f_3639_, 2, v___f_3629_);
v___x_3640_ = lean_unsigned_to_nat(0u);
v___x_3641_ = l_Lean_Syntax_getArg(v_stx_3619_, v___x_3640_);
v___x_3642_ = lean_unsigned_to_nat(2u);
v___x_3643_ = l_Lean_Syntax_getArg(v_stx_3619_, v___x_3642_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_withRWRulesSeq(v___x_3641_, v___x_3643_, v___f_3639_, v_a_3620_, v_a_3621_, v_a_3622_, v_a_3623_, v_a_3624_, v_a_3625_, v_a_3626_, v_a_3627_);
v___y_3644_ = _res.v0;
v___y_3645_ = _res.v1;
}
lean_dec(v___x_3643_);
struct lean_results_1 _res = {v___y_3644_, v___y_3645_};
return _res;
}
else
{
uint8_t v_tag_3646_; 
v_tag_3646_ = 1;
struct lean_results_1 _res = {v___y_3634_, v_tag_3646_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalRewriteSeq___boxed(lean_object* v_stx_3647_, lean_object* v_a_3648_, lean_object* v_a_3649_, lean_object* v_a_3650_, lean_object* v_a_3651_, lean_object* v_a_3652_, lean_object* v_a_3653_, lean_object* v_a_3654_, lean_object* v_a_3655_, lean_object* v_a_3656_){
_start:
{
lean_object* v_res_3657_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalRewriteSeq(v_stx_3647_, v_a_3648_, v_a_3649_, v_a_3650_, v_a_3651_, v_a_3652_, v_a_3653_, v_a_3654_, v_a_3655_);
v_res_3657_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3657_, 0, _res.v0);
}
lean_dec(v_a_3655_);
lean_dec_ref(v_a_3654_);
lean_dec(v_a_3653_);
lean_dec_ref(v_a_3652_);
lean_dec(v_a_3651_);
lean_dec_ref(v_a_3650_);
lean_dec(v_a_3649_);
lean_dec_ref(v_a_3648_);
lean_dec(v_stx_3647_);
return v_res_3657_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1(){
_start:
{
lean_object* v___x_3673_; lean_object* v___x_3674_; lean_object* v___x_3675_; lean_object* v___x_3676_; 
v___x_3673_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_3674_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__2));
v___x_3675_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__5));
v___x_3676_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalRewriteSeq___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3673_, v___x_3674_, v___x_3675_, v___x_3676_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___boxed(lean_object* v_a_3679_){
_start:
{
lean_object* v_res_3680_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1();
v_res_3680_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3680_, 0, _res.v0);
}
return v_res_3680_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3(){
_start:
{
lean_object* v___x_3707_; lean_object* v___x_3708_; 
v___x_3707_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___closed__5));
v___x_3708_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_3707_, v___x_3708_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___boxed(lean_object* v_a_3711_){
_start:
{
lean_object* v_res_3712_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3();
v_res_3712_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3712_, 0, _res.v0);
}
return v_res_3712_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Rewrite(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Replace(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_Location(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_ConfigEval(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Eqns(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_Rewrite(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Replace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Location(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_ConfigEval(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Eqns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig = _init_l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig();
lean_mark_persistent(l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig);
res = l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_evalRewriteSeq___regBuiltin_Lean_Elab_Tactic_evalRewriteSeq_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_Rewrite(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Rewrite(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Replace(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_Location(uint8_t builtin);
lean_object* initialize_Lean_Elab_ConfigEval(uint8_t builtin);
lean_object* initialize_Lean_Meta_Eqns(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_Rewrite(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Replace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_Location(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_ConfigEval(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Eqns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_Rewrite(builtin);
}
#ifdef __cplusplus
}
#endif
