// Lean compiler output
// Module: Lean.Elab.Tactic.Impossible
// Imports: public import Lean.Elab.Tactic.Basic public import Lean.Elab.ConfigEval public import Lean.Meta.Tactic.Cleanup public import Lean.Meta.Tactic.Revert public import Lean.Meta.Tactic.Intro public import Lean.Meta.Closure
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
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_ConfigEval_unsupportedExprExceptionId;
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_withSimpleEvalExpr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(lean_object*);
lean_object* l_Lean_Elab_ConfigEval_ConfigItem_getRootStr(lean_object*);
lean_object* l_Lean_Elab_ConfigEval_ConfigItem_shift(lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_evalBoolItem(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Term_elabTermEnsuringType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
uint8_t l_Lean_instBEqInternalExceptionId_beq(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
struct lean_results_1 l_Lean_Meta_getMVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_logUnassignedUsingErrorInfos(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_abortTermExceptionId;
uint8_t l_Lean_Expr_hasSorry(lean_object*);
uint8_t l_Lean_Expr_hasSyntheticSorry(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
struct lean_results_1 l_Lean_Elab_Tactic_setGoals___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepth;
struct lean_results_1 l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
struct lean_results_1 l_Lean_Elab_Tactic_getMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l_Lean_MVarId_revertAll(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_mkArrow(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkNot(lean_object*);
struct lean_results_1 l_Lean_Meta_Closure_mkValueTypeClosure(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_instantiateLevelParamsArray(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
struct lean_results_1 l_Lean_MVarId_getDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshLevelMVar(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_admitGoal(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_getUnsolvedGoals(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVarAt(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
struct lean_results_1 l_Lean_Meta_introNCore(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_evalTactic___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_mkInitialTacticInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_done(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkMVar(lean_object*);
lean_object* l_Lean_DeclNameGenerator_mkUniqueName(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_async;
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(lean_object*);
uint8_t l_Lean_Expr_hasLevelMVar(lean_object*);
extern lean_object* l_Lean_Elab_Tactic_tacticElabAttribute;
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__0___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "False"};
static const lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(227, 122, 176, 177, 50, 175, 152, 12)}};
static const lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__2(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__1___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "True"};
static const lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(78, 21, 103, 131, 118, 13, 187, 164)}};
static const lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__1___closed__1_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__1___closed__2;
static const lean_closure_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__0___boxed, .m_arity = 9, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__1___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mk"};
static const lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "failed"};
static const lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___lam__0___closed__1_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___lam__0___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__0;
static const lean_string_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__3_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "ImpossibleConfig"};
static const lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__3_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__5_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__4_value),LEAN_SCALAR_PTR_LITERAL(194, 120, 150, 23, 148, 41, 121, 54)}};
static const lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig___closed__1;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig___closed__2;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__5___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__5___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__5___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__5___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__5___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__5___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__5___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__5___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__5___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__5___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__5___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__5(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__2___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__2___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__2___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "\nof type `"};
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__0_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__1;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__2;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__3;
static const lean_string_object l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__4 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__4_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__5;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__6;
static const lean_string_object l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Could not evaluate the expression"};
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__7 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__7_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__8;
static const lean_string_object l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Expression contains `sorry`:"};
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__9 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__9_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__10;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "config"};
static const lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "levels"};
static const lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__3_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0___closed__3_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__4_value),LEAN_SCALAR_PTR_LITERAL(194, 120, 150, 23, 148, 41, 121, 54)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0___closed__3_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(14, 254, 80, 38, 246, 227, 14, 53)}};
static const lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem = (const lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_Tactic_elabImpossibleConfig___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_elabImpossibleConfig___redArg___lam__0___closed__0;
static lean_once_cell_t l_Lean_Elab_Tactic_elabImpossibleConfig___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_elabImpossibleConfig___redArg___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabImpossibleConfig___redArg___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabImpossibleConfig___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_elabImpossibleConfig___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_elabImpossibleConfig___redArg___lam__0___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_elabImpossibleConfig___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_elabImpossibleConfig___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabImpossibleConfig___redArg(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabImpossibleConfig___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabImpossibleConfig(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabImpossibleConfig___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_evalImpossible_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_evalImpossible_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_evalImpossible_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_evalImpossible_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_evalImpossible_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_evalImpossible_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_evalImpossible_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_evalImpossible_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_evalImpossible_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_evalImpossible_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkAuxDeclName___at___00Lean_Elab_Tactic_evalImpossible_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkAuxDeclName___at___00Lean_Elab_Tactic_evalImpossible_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkAuxDeclName___at___00Lean_Elab_Tactic_evalImpossible_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkAuxDeclName___at___00Lean_Elab_Tactic_evalImpossible_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_Tactic_evalImpossible_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_Tactic_evalImpossible_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalImpossible___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalImpossible___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalImpossible___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalImpossible___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Tactic_evalImpossible_spec__5_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Tactic_evalImpossible_spec__5_spec__6___closed__0 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Tactic_evalImpossible_spec__5_spec__6___closed__0_value;
static const lean_ctor_object l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Tactic_evalImpossible_spec__5_spec__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Tactic_evalImpossible_spec__5_spec__6___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Tactic_evalImpossible_spec__5_spec__6___closed__1 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Tactic_evalImpossible_spec__5_spec__6___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Tactic_evalImpossible_spec__5_spec__6(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Tactic_evalImpossible_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Elab_Tactic_evalImpossible_spec__5(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Elab_Tactic_evalImpossible_spec__5___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2_spec__2___redArg___closed__0;
static lean_once_cell_t l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2_spec__2___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_evalImpossible_spec__6_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_evalImpossible_spec__6_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_evalImpossible_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_evalImpossible_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_Tactic_evalImpossible___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_evalImpossible___closed__0;
static lean_once_cell_t l_Lean_Elab_Tactic_evalImpossible___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_evalImpossible___closed__1;
static lean_once_cell_t l_Lean_Elab_Tactic_evalImpossible___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_evalImpossible___closed__2;
static lean_once_cell_t l_Lean_Elab_Tactic_evalImpossible___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_evalImpossible___closed__3;
static lean_once_cell_t l_Lean_Elab_Tactic_evalImpossible___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_evalImpossible___closed__4;
static lean_once_cell_t l_Lean_Elab_Tactic_evalImpossible___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_evalImpossible___closed__5;
static lean_once_cell_t l_Lean_Elab_Tactic_evalImpossible___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_evalImpossible___closed__6;
static const lean_array_object l_Lean_Elab_Tactic_evalImpossible___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Tactic_evalImpossible___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_evalImpossible___closed__7_value;
static const lean_string_object l_Lean_Elab_Tactic_evalImpossible___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_impossible"};
static const lean_object* l_Lean_Elab_Tactic_evalImpossible___closed__8 = (const lean_object*)&l_Lean_Elab_Tactic_evalImpossible___closed__8_value;
static const lean_ctor_object l_Lean_Elab_Tactic_evalImpossible___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_evalImpossible___closed__8_value),LEAN_SCALAR_PTR_LITERAL(88, 100, 77, 38, 182, 7, 158, 172)}};
static const lean_object* l_Lean_Elab_Tactic_evalImpossible___closed__9 = (const lean_object*)&l_Lean_Elab_Tactic_evalImpossible___closed__9_value;
static const lean_string_object l_Lean_Elab_Tactic_evalImpossible___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 51, .m_capacity = 51, .m_length = 50, .m_data = "`impossible`: goal contains universe metavariables"};
static const lean_object* l_Lean_Elab_Tactic_evalImpossible___closed__10 = (const lean_object*)&l_Lean_Elab_Tactic_evalImpossible___closed__10_value;
static lean_once_cell_t l_Lean_Elab_Tactic_evalImpossible___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_evalImpossible___closed__11;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalImpossible(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalImpossible___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_evalImpossible_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_evalImpossible_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_evalImpossible_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_evalImpossible_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "impossible"};
static const lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__3_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(241, 33, 97, 219, 32, 14, 246, 112)}};
static const lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "evalImpossible"};
static const lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__3_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__4_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(131, 140, 35, 12, 176, 15, 39, 113)}};
static const lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__0___redArg___lam__0(lean_object* v_k_1_, lean_object* v_b_2_, lean_object* v_c_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_){
_start:
{
lean_object* v___x_9_; 
lean_inc(v___y_7_);
lean_inc_ref(v___y_6_);
lean_inc(v___y_5_);
lean_inc_ref(v___y_4_);
v___x_9_ = lean_apply_7(v_k_1_, v_b_2_, v_c_3_, v___y_4_, v___y_5_, v___y_6_, v___y_7_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_9_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_9_);
lean_dec_ref(v___x_9_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__0___redArg___lam__0___boxed(lean_object* v_k_10_, lean_object* v_b_11_, lean_object* v_c_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_){
_start:
{
lean_object* v_res_18_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__0___redArg___lam__0(v_k_10_, v_b_11_, v_c_12_, v___y_13_, v___y_14_, v___y_15_, v___y_16_);
v_res_18_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_18_, 0, _res.v0);
}
lean_dec(v___y_16_);
lean_dec_ref(v___y_15_);
lean_dec(v___y_14_);
lean_dec_ref(v___y_13_);
return v_res_18_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__0___redArg(lean_object* v_type_19_, lean_object* v_maxFVars_x3f_20_, lean_object* v_k_21_, uint8_t v_cleanupAnnotations_22_, uint8_t v_whnfType_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_){
_start:
{
lean_object* v___f_29_; lean_object* v___y_30_; uint8_t v___y_31_; 
v___f_29_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__0___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_29_, 0, v_k_21_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_19_, v_maxFVars_x3f_20_, v___f_29_, v_cleanupAnnotations_22_, v_whnfType_23_, v___y_24_, v___y_25_, v___y_26_, v___y_27_);
v___y_30_ = _res.v0;
v___y_31_ = _res.v1;
}
if (v___y_31_ == 0)
{
uint8_t v_tag_32_; 
v_tag_32_ = 0;
struct lean_results_1 _res = {v___y_30_, v_tag_32_};
return _res;
}
else
{
uint8_t v_tag_33_; 
v_tag_33_ = 1;
struct lean_results_1 _res = {v___y_30_, v_tag_33_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__0___redArg___boxed(lean_object* v_type_34_, lean_object* v_maxFVars_x3f_35_, lean_object* v_k_36_, lean_object* v_cleanupAnnotations_37_, lean_object* v_whnfType_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_44_; uint8_t v_whnfType_boxed_45_; lean_object* v_res_46_; 
v_cleanupAnnotations_boxed_44_ = lean_unbox(v_cleanupAnnotations_37_);
v_whnfType_boxed_45_ = lean_unbox(v_whnfType_38_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__0___redArg(v_type_34_, v_maxFVars_x3f_35_, v_k_36_, v_cleanupAnnotations_boxed_44_, v_whnfType_boxed_45_, v___y_39_, v___y_40_, v___y_41_, v___y_42_);
v_res_46_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_46_, 0, _res.v0);
}
lean_dec(v___y_42_);
lean_dec_ref(v___y_41_);
lean_dec(v___y_40_);
lean_dec_ref(v___y_39_);
return v_res_46_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__0(lean_object* v_00_u03b1_47_, lean_object* v_type_48_, lean_object* v_maxFVars_x3f_49_, lean_object* v_k_50_, uint8_t v_cleanupAnnotations_51_, uint8_t v_whnfType_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_){
_start:
{
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__0___redArg(v_type_48_, v_maxFVars_x3f_49_, v_k_50_, v_cleanupAnnotations_51_, v_whnfType_52_, v___y_53_, v___y_54_, v___y_55_, v___y_56_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__0___boxed(lean_object* v_00_u03b1_60_, lean_object* v_type_61_, lean_object* v_maxFVars_x3f_62_, lean_object* v_k_63_, lean_object* v_cleanupAnnotations_64_, lean_object* v_whnfType_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_71_; uint8_t v_whnfType_boxed_72_; lean_object* v_res_73_; 
v_cleanupAnnotations_boxed_71_ = lean_unbox(v_cleanupAnnotations_64_);
v_whnfType_boxed_72_ = lean_unbox(v_whnfType_65_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__0(v_00_u03b1_60_, v_type_61_, v_maxFVars_x3f_62_, v_k_63_, v_cleanupAnnotations_boxed_71_, v_whnfType_boxed_72_, v___y_66_, v___y_67_, v___y_68_, v___y_69_);
v_res_73_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_73_, 0, _res.v0);
}
lean_dec(v___y_69_);
lean_dec_ref(v___y_68_);
lean_dec(v___y_67_);
lean_dec_ref(v___y_66_);
return v_res_73_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__3___redArg(lean_object* v_mvarId_74_, lean_object* v_x_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_){
_start:
{
lean_object* v___y_81_; uint8_t v___y_82_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_74_, v_x_75_, v___y_76_, v___y_77_, v___y_78_, v___y_79_);
v___y_81_ = _res.v0;
v___y_82_ = _res.v1;
}
if (v___y_82_ == 0)
{
uint8_t v_tag_83_; 
v_tag_83_ = 0;
struct lean_results_1 _res = {v___y_81_, v_tag_83_};
return _res;
}
else
{
uint8_t v_tag_84_; 
v_tag_84_ = 1;
struct lean_results_1 _res = {v___y_81_, v_tag_84_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__3___redArg___boxed(lean_object* v_mvarId_85_, lean_object* v_x_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_){
_start:
{
lean_object* v_res_92_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__3___redArg(v_mvarId_85_, v_x_86_, v___y_87_, v___y_88_, v___y_89_, v___y_90_);
v_res_92_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_92_, 0, _res.v0);
}
lean_dec(v___y_90_);
lean_dec_ref(v___y_89_);
lean_dec(v___y_88_);
lean_dec_ref(v___y_87_);
return v_res_92_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__3(lean_object* v_00_u03b1_93_, lean_object* v_mvarId_94_, lean_object* v_x_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_, lean_object* v___y_99_){
_start:
{
return l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__3___redArg(v_mvarId_94_, v_x_95_, v___y_96_, v___y_97_, v___y_98_, v___y_99_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__3___boxed(lean_object* v_00_u03b1_103_, lean_object* v_mvarId_104_, lean_object* v_x_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_){
_start:
{
lean_object* v_res_111_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__3(v_00_u03b1_103_, v_mvarId_104_, v_x_105_, v___y_106_, v___y_107_, v___y_108_, v___y_109_);
v_res_111_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_111_, 0, _res.v0);
}
lean_dec(v___y_109_);
lean_dec_ref(v___y_108_);
lean_dec(v___y_107_);
lean_dec_ref(v___y_106_);
return v_res_111_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__0(uint8_t v___x_115_, lean_object* v___x_116_, lean_object* v_ms_117_, lean_object* v_revBody_118_, lean_object* v___y_119_, lean_object* v___y_120_, lean_object* v___y_121_, lean_object* v___y_122_){
_start:
{
lean_object* v_negBody_125_; lean_object* v___y_130_; uint8_t v___y_131_; 
lean_inc_ref(v_revBody_118_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_revBody_118_, v___y_119_, v___y_120_, v___y_121_, v___y_122_);
v___y_130_ = _res.v0;
v___y_131_ = _res.v1;
}
if (v___y_131_ == 0)
{
uint8_t v___x_132_; 
v___x_132_ = lean_unbox(v___y_130_);
lean_dec(v___y_130_);
if (v___x_132_ == 0)
{
lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___y_135_; uint8_t v___y_136_; 
v___x_133_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__0___closed__1));
v___x_134_ = l_Lean_mkConst(v___x_133_, v___x_116_);
{
struct lean_results_1 _res = l_Lean_mkArrow(v_revBody_118_, v___x_134_, v___y_121_, v___y_122_);
v___y_135_ = _res.v0;
v___y_136_ = _res.v1;
}
if (v___y_136_ == 0)
{
v_negBody_125_ = v___y_135_;
goto v___jp_124_;
}
else
{
struct lean_results_1 _res = {v___y_135_, v___y_136_};
return _res;
}
}
else
{
lean_object* v___x_137_; 
lean_dec(v___x_116_);
v___x_137_ = l_Lean_mkNot(v_revBody_118_);
v_negBody_125_ = v___x_137_;
goto v___jp_124_;
}
}
else
{
uint8_t v_tag_138_; 
lean_dec_ref(v_revBody_118_);
lean_dec(v___x_116_);
v_tag_138_ = 1;
struct lean_results_1 _res = {v___y_130_, v_tag_138_};
return _res;
}
v___jp_124_:
{
uint8_t v___x_126_; uint8_t v___x_127_; 
v___x_126_ = 1;
v___x_127_ = 1;
return l_Lean_Meta_mkForallFVars(v_ms_117_, v_negBody_125_, v___x_115_, v___x_126_, v___x_126_, v___x_127_, v___y_119_, v___y_120_, v___y_121_, v___y_122_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__0___boxed(lean_object* v___x_139_, lean_object* v___x_140_, lean_object* v_ms_141_, lean_object* v_revBody_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_, lean_object* v___y_147_){
_start:
{
uint8_t v___x_2665__boxed_148_; lean_object* v_res_149_; 
v___x_2665__boxed_148_ = lean_unbox(v___x_139_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__0(v___x_2665__boxed_148_, v___x_140_, v_ms_141_, v_revBody_142_, v___y_143_, v___y_144_, v___y_145_, v___y_146_);
v_res_149_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_149_, 0, _res.v0);
}
lean_dec(v___y_146_);
lean_dec_ref(v___y_145_);
lean_dec(v___y_144_);
lean_dec_ref(v___y_143_);
lean_dec_ref(v_ms_141_);
return v_res_149_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__2(size_t v_sz_150_, size_t v_i_151_, lean_object* v_bs_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_){
_start:
{
uint8_t v___x_158_; 
v___x_158_ = lean_usize_dec_lt(v_i_151_, v_sz_150_);
if (v___x_158_ == 0)
{
uint8_t v_tag_159_; 
v_tag_159_ = 0;
struct lean_results_1 _res = {v_bs_152_, v_tag_159_};
return _res;
}
else
{
lean_object* v___x_160_; lean_object* v_bs_x27_161_; lean_object* v___y_162_; uint8_t v___y_163_; 
v___x_160_ = lean_unsigned_to_nat(0u);
v_bs_x27_161_ = lean_array_uset(v_bs_152_, v_i_151_, v___x_160_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshLevelMVar(v___y_153_, v___y_154_, v___y_155_, v___y_156_);
v___y_162_ = _res.v0;
v___y_163_ = _res.v1;
}
if (v___y_163_ == 0)
{
size_t v___x_164_; size_t v___x_165_; lean_object* v___x_166_; 
v___x_164_ = ((size_t)1ULL);
v___x_165_ = lean_usize_add(v_i_151_, v___x_164_);
v___x_166_ = lean_array_uset(v_bs_x27_161_, v_i_151_, v___y_162_);
v_i_151_ = v___x_165_;
v_bs_152_ = v___x_166_;
goto _start;
}
else
{
uint8_t v_tag_169_; 
lean_dec_ref(v_bs_x27_161_);
v_tag_169_ = 1;
struct lean_results_1 _res = {v___y_162_, v_tag_169_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__2___boxed(lean_object* v_sz_170_, lean_object* v_i_171_, lean_object* v_bs_172_, lean_object* v___y_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_){
_start:
{
size_t v_sz_boxed_178_; size_t v_i_boxed_179_; lean_object* v_res_180_; 
v_sz_boxed_178_ = lean_unbox_usize(v_sz_170_);
lean_dec(v_sz_170_);
v_i_boxed_179_ = lean_unbox_usize(v_i_171_);
lean_dec(v_i_171_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__2(v_sz_boxed_178_, v_i_boxed_179_, v_bs_172_, v___y_173_, v___y_174_, v___y_175_, v___y_176_);
v_res_180_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_180_, 0, _res.v0);
}
lean_dec(v___y_176_);
lean_dec_ref(v___y_175_);
lean_dec(v___y_174_);
lean_dec_ref(v___y_173_);
return v_res_180_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__1(size_t v_sz_184_, size_t v_i_185_, lean_object* v_bs_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_){
_start:
{
uint8_t v___x_192_; 
v___x_192_ = lean_usize_dec_lt(v_i_185_, v_sz_184_);
if (v___x_192_ == 0)
{
uint8_t v_tag_193_; 
v_tag_193_ = 0;
struct lean_results_1 _res = {v_bs_186_, v_tag_193_};
return _res;
}
else
{
lean_object* v_v_194_; lean_object* v___x_195_; lean_object* v_bs_x27_196_; lean_object* v_a_198_; 
v_v_194_ = lean_array_uget(v_bs_186_, v_i_185_);
v___x_195_ = lean_unsigned_to_nat(0u);
v_bs_x27_196_ = lean_array_uset(v_bs_186_, v_i_185_, v___x_195_);
if (lean_obj_tag(v_v_194_) == 2)
{
lean_object* v_mvarId_204_; lean_object* v___y_205_; uint8_t v___y_206_; 
v_mvarId_204_ = lean_ctor_get(v_v_194_, 0);
lean_inc(v_mvarId_204_);
lean_dec_ref_known(v_v_194_, 1);
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v_mvarId_204_, v___y_187_, v___y_188_, v___y_189_, v___y_190_);
v___y_205_ = _res.v0;
v___y_206_ = _res.v1;
}
if (v___y_206_ == 0)
{
lean_object* v_userName_207_; uint8_t v___x_208_; 
v_userName_207_ = lean_ctor_get(v___y_205_, 0);
lean_inc(v_userName_207_);
lean_dec(v___y_205_);
v___x_208_ = l_Lean_Name_isAnonymous(v_userName_207_);
if (v___x_208_ == 0)
{
v_a_198_ = v_userName_207_;
goto v___jp_197_;
}
else
{
lean_object* v___x_209_; 
lean_dec(v_userName_207_);
v___x_209_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__1___closed__1));
v_a_198_ = v___x_209_;
goto v___jp_197_;
}
}
else
{
uint8_t v_tag_210_; 
lean_dec_ref(v_bs_x27_196_);
v_tag_210_ = 1;
struct lean_results_1 _res = {v___y_205_, v_tag_210_};
return _res;
}
}
else
{
lean_object* v___x_211_; 
lean_dec(v_v_194_);
v___x_211_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__1___closed__1));
v_a_198_ = v___x_211_;
goto v___jp_197_;
}
v___jp_197_:
{
size_t v___x_199_; size_t v___x_200_; lean_object* v___x_201_; 
v___x_199_ = ((size_t)1ULL);
v___x_200_ = lean_usize_add(v_i_185_, v___x_199_);
v___x_201_ = lean_array_uset(v_bs_x27_196_, v_i_185_, v_a_198_);
v_i_185_ = v___x_200_;
v_bs_186_ = v___x_201_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__1___boxed(lean_object* v_sz_212_, lean_object* v_i_213_, lean_object* v_bs_214_, lean_object* v___y_215_, lean_object* v___y_216_, lean_object* v___y_217_, lean_object* v___y_218_, lean_object* v___y_219_){
_start:
{
size_t v_sz_boxed_220_; size_t v_i_boxed_221_; lean_object* v_res_222_; 
v_sz_boxed_220_ = lean_unbox_usize(v_sz_212_);
lean_dec(v_sz_212_);
v_i_boxed_221_ = lean_unbox_usize(v_i_213_);
lean_dec(v_i_213_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__1(v_sz_boxed_220_, v_i_boxed_221_, v_bs_214_, v___y_215_, v___y_216_, v___y_217_, v___y_218_);
v_res_222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_222_, 0, _res.v0);
}
lean_dec(v___y_218_);
lean_dec_ref(v___y_217_);
lean_dec(v___y_216_);
lean_dec_ref(v___y_215_);
return v_res_222_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__1___closed__2(void){
_start:
{
lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; 
v___x_226_ = lean_box(0);
v___x_227_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__1___closed__1));
v___x_228_ = l_Lean_mkConst(v___x_227_, v___x_226_);
return v___x_228_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__1(lean_object* v_goalType_233_, lean_object* v___x_234_, uint8_t v_cfg_235_, lean_object* v___y_236_, lean_object* v___y_237_, lean_object* v___y_238_, lean_object* v___y_239_){
_start:
{
lean_object* v___y_241_; uint8_t v___y_242_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_goalType_233_, v___x_234_, v___y_236_, v___y_237_, v___y_238_, v___y_239_);
v___y_241_ = _res.v0;
v___y_242_ = _res.v1;
}
if (v___y_242_ == 0)
{
lean_object* v___x_243_; lean_object* v___y_244_; uint8_t v___y_245_; 
v___x_243_ = l_Lean_Expr_mvarId_x21(v___y_241_);
lean_dec(v___y_241_);
{
struct lean_results_1 _res = l_Lean_MVarId_revertAll(v___x_243_, v___y_236_, v___y_237_, v___y_238_, v___y_239_);
v___y_244_ = _res.v0;
v___y_245_ = _res.v1;
}
if (v___y_245_ == 0)
{
lean_object* v___y_246_; uint8_t v___y_247_; 
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v___y_244_, v___y_236_, v___y_237_, v___y_238_, v___y_239_);
v___y_246_ = _res.v0;
v___y_247_ = _res.v1;
}
if (v___y_247_ == 0)
{
lean_object* v___x_248_; uint8_t v___x_249_; lean_object* v___f_250_; lean_object* v___y_251_; uint8_t v___y_252_; 
v___x_248_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__1___closed__2, &l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__1___closed__2_once, _init_l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__1___closed__2);
v___x_249_ = 0;
v___f_250_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__1___closed__3));
{
struct lean_results_1 _res = l_Lean_Meta_Closure_mkValueTypeClosure(v___y_246_, v___x_248_, v___x_249_, v___y_236_, v___y_237_, v___y_238_, v___y_239_);
v___y_251_ = _res.v0;
v___y_252_ = _res.v1;
}
if (v___y_252_ == 0)
{
lean_object* v_rTypeLevels_254_; lean_object* v___y_255_; lean_object* v___y_256_; lean_object* v___y_257_; lean_object* v___y_258_; 
if (v_cfg_235_ == 0)
{
lean_object* v_levelArgs_275_; 
v_levelArgs_275_ = lean_ctor_get(v___y_251_, 3);
lean_inc_ref(v_levelArgs_275_);
v_rTypeLevels_254_ = v_levelArgs_275_;
v___y_255_ = v___y_236_;
v___y_256_ = v___y_237_;
v___y_257_ = v___y_238_;
v___y_258_ = v___y_239_;
goto v___jp_253_;
}
else
{
lean_object* v_levelParams_276_; size_t v_sz_277_; size_t v___x_278_; lean_object* v___y_279_; uint8_t v___y_280_; 
v_levelParams_276_ = lean_ctor_get(v___y_251_, 0);
v_sz_277_ = lean_array_size(v_levelParams_276_);
v___x_278_ = ((size_t)0ULL);
lean_inc_ref(v_levelParams_276_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__2(v_sz_277_, v___x_278_, v_levelParams_276_, v___y_236_, v___y_237_, v___y_238_, v___y_239_);
v___y_279_ = _res.v0;
v___y_280_ = _res.v1;
}
if (v___y_280_ == 0)
{
v_rTypeLevels_254_ = v___y_279_;
v___y_255_ = v___y_236_;
v___y_256_ = v___y_237_;
v___y_257_ = v___y_238_;
v___y_258_ = v___y_239_;
goto v___jp_253_;
}
else
{
uint8_t v_tag_281_; 
lean_dec(v___y_251_);
v_tag_281_ = 1;
struct lean_results_1 _res = {v___y_279_, v_tag_281_};
return _res;
}
}
v___jp_253_:
{
lean_object* v_levelParams_259_; lean_object* v_type_260_; lean_object* v_exprArgs_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___y_265_; uint8_t v___y_266_; 
v_levelParams_259_ = lean_ctor_get(v___y_251_, 0);
lean_inc_ref(v_levelParams_259_);
v_type_260_ = lean_ctor_get(v___y_251_, 1);
lean_inc_ref(v_type_260_);
v_exprArgs_261_ = lean_ctor_get(v___y_251_, 4);
lean_inc_ref(v_exprArgs_261_);
lean_dec(v___y_251_);
v___x_262_ = l_Lean_Expr_instantiateLevelParamsArray(v_type_260_, v_levelParams_259_, v_rTypeLevels_254_);
lean_dec_ref(v_type_260_);
v___x_263_ = lean_array_get_size(v_exprArgs_261_);
v___x_264_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_264_, 0, v___x_263_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__0___redArg(v___x_262_, v___x_264_, v___f_250_, v___x_249_, v___x_249_, v___y_255_, v___y_256_, v___y_257_, v___y_258_);
v___y_265_ = _res.v0;
v___y_266_ = _res.v1;
}
if (v___y_266_ == 0)
{
size_t v_sz_267_; size_t v___x_268_; lean_object* v___y_269_; uint8_t v___y_270_; 
v_sz_267_ = lean_array_size(v_exprArgs_261_);
v___x_268_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__1(v_sz_267_, v___x_268_, v_exprArgs_261_, v___y_255_, v___y_256_, v___y_257_, v___y_258_);
v___y_269_ = _res.v0;
v___y_270_ = _res.v1;
}
if (v___y_270_ == 0)
{
lean_object* v___x_271_; uint8_t v_tag_272_; 
v___x_271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_271_, 0, v___y_265_);
lean_ctor_set(v___x_271_, 1, v___y_269_);
v_tag_272_ = 0;
struct lean_results_1 _res = {v___x_271_, v_tag_272_};
return _res;
}
else
{
uint8_t v_tag_273_; 
lean_dec(v___y_265_);
v_tag_273_ = 1;
struct lean_results_1 _res = {v___y_269_, v_tag_273_};
return _res;
}
}
else
{
uint8_t v_tag_274_; 
lean_dec_ref(v_exprArgs_261_);
v_tag_274_ = 1;
struct lean_results_1 _res = {v___y_265_, v_tag_274_};
return _res;
}
}
}
else
{
uint8_t v_tag_282_; 
v_tag_282_ = 1;
struct lean_results_1 _res = {v___y_251_, v_tag_282_};
return _res;
}
}
else
{
uint8_t v_tag_283_; 
v_tag_283_ = 1;
struct lean_results_1 _res = {v___y_246_, v_tag_283_};
return _res;
}
}
else
{
uint8_t v_tag_284_; 
v_tag_284_ = 1;
struct lean_results_1 _res = {v___y_244_, v_tag_284_};
return _res;
}
}
else
{
uint8_t v_tag_285_; 
v_tag_285_ = 1;
struct lean_results_1 _res = {v___y_241_, v_tag_285_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__1___boxed(lean_object* v_goalType_286_, lean_object* v___x_287_, lean_object* v_cfg_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_, lean_object* v___y_292_, lean_object* v___y_293_){
_start:
{
uint8_t v_cfg_boxed_294_; lean_object* v_res_295_; 
v_cfg_boxed_294_ = lean_unbox(v_cfg_288_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__1(v_goalType_286_, v___x_287_, v_cfg_boxed_294_, v___y_289_, v___y_290_, v___y_291_, v___y_292_);
v_res_295_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_295_, 0, _res.v0);
}
lean_dec(v___y_292_);
lean_dec_ref(v___y_291_);
lean_dec(v___y_290_);
lean_dec_ref(v___y_289_);
return v_res_295_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType(lean_object* v_mainGoal_296_, lean_object* v_goalType_297_, uint8_t v_cfg_298_, lean_object* v_a_299_, lean_object* v_a_300_, lean_object* v_a_301_, lean_object* v_a_302_){
_start:
{
lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___f_306_; 
v___x_304_ = lean_box(0);
v___x_305_ = lean_box(v_cfg_298_);
v___f_306_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___lam__1___boxed), 8, 3);
lean_closure_set(v___f_306_, 0, v_goalType_297_);
lean_closure_set(v___f_306_, 1, v___x_304_);
lean_closure_set(v___f_306_, 2, v___x_305_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType_spec__3___redArg(v_mainGoal_296_, v___f_306_, v_a_299_, v_a_300_, v_a_301_, v_a_302_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType___boxed(lean_object* v_mainGoal_309_, lean_object* v_goalType_310_, lean_object* v_cfg_311_, lean_object* v_a_312_, lean_object* v_a_313_, lean_object* v_a_314_, lean_object* v_a_315_, lean_object* v_a_316_){
_start:
{
uint8_t v_cfg_boxed_317_; lean_object* v_res_318_; 
v_cfg_boxed_317_ = lean_unbox(v_cfg_311_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType(v_mainGoal_309_, v_goalType_310_, v_cfg_boxed_317_, v_a_312_, v_a_313_, v_a_314_, v_a_315_);
v_res_318_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_318_, 0, _res.v0);
}
lean_dec(v_a_315_);
lean_dec_ref(v_a_314_);
lean_dec(v_a_313_);
lean_dec_ref(v_a_312_);
return v_res_318_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; 
v___x_319_ = lean_box(0);
v___x_320_ = l_Lean_Elab_ConfigEval_unsupportedExprExceptionId;
v___x_321_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_321_, 0, v___x_320_);
lean_ctor_set(v___x_321_, 1, v___x_319_);
return v___x_321_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__0___redArg(){
_start:
{
lean_object* v___x_323_; uint8_t v_tag_324_; 
v___x_323_ = lean_obj_once(&l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__0___redArg___closed__0, &l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__0___redArg___closed__0);
v_tag_324_ = 1;
struct lean_results_1 _res = {v___x_323_, v_tag_324_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__0___redArg___boxed(lean_object* v___y_325_){
_start:
{
lean_object* v_res_326_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__0___redArg();
v_res_326_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_326_, 0, _res.v0);
}
return v_res_326_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__0(lean_object* v_00_u03b1_327_, lean_object* v___y_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_){
_start:
{
return l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__0___boxed(lean_object* v_00_u03b1_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_){
_start:
{
lean_object* v_res_341_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__0(v_00_u03b1_335_, v___y_336_, v___y_337_, v___y_338_, v___y_339_);
v_res_341_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_341_, 0, _res.v0);
}
lean_dec(v___y_339_);
lean_dec_ref(v___y_338_);
lean_dec(v___y_337_);
lean_dec_ref(v___y_336_);
return v_res_341_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__1_spec__1(lean_object* v_msgData_342_, lean_object* v___y_343_, lean_object* v___y_344_, lean_object* v___y_345_, lean_object* v___y_346_){
_start:
{
lean_object* v___x_348_; lean_object* v_env_349_; uint8_t v___x_350_; lean_object* v_env_351_; lean_object* v___x_352_; lean_object* v_toCold_353_; lean_object* v_mctx_354_; lean_object* v_lctx_355_; lean_object* v_options_356_; lean_object* v___x_357_; lean_object* v___x_358_; uint8_t v_tag_359_; 
v___x_348_ = lean_st_ref_get(v___y_346_);
v_env_349_ = lean_ctor_get(v___x_348_, 0);
lean_inc_ref(v_env_349_);
lean_dec(v___x_348_);
v___x_350_ = 0;
v_env_351_ = l_Lean_Environment_setRecordingDeps(v_env_349_, v___x_350_);
v___x_352_ = lean_st_ref_get(v___y_344_);
v_toCold_353_ = lean_ctor_get(v___y_345_, 0);
v_mctx_354_ = lean_ctor_get(v___x_352_, 0);
lean_inc_ref(v_mctx_354_);
lean_dec(v___x_352_);
v_lctx_355_ = lean_ctor_get(v___y_343_, 2);
v_options_356_ = lean_ctor_get(v_toCold_353_, 2);
lean_inc_ref(v_options_356_);
lean_inc_ref(v_lctx_355_);
v___x_357_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_357_, 0, v_env_351_);
lean_ctor_set(v___x_357_, 1, v_mctx_354_);
lean_ctor_set(v___x_357_, 2, v_lctx_355_);
lean_ctor_set(v___x_357_, 3, v_options_356_);
v___x_358_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_358_, 0, v___x_357_);
lean_ctor_set(v___x_358_, 1, v_msgData_342_);
v_tag_359_ = 0;
struct lean_results_1 _res = {v___x_358_, v_tag_359_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__1_spec__1___boxed(lean_object* v_msgData_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_){
_start:
{
lean_object* v_res_366_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__1_spec__1(v_msgData_360_, v___y_361_, v___y_362_, v___y_363_, v___y_364_);
v_res_366_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_366_, 0, _res.v0);
}
lean_dec(v___y_364_);
lean_dec_ref(v___y_363_);
lean_dec(v___y_362_);
lean_dec_ref(v___y_361_);
return v_res_366_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__1___redArg(lean_object* v_msg_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_){
_start:
{
lean_object* v_ref_373_; lean_object* v___y_374_; uint8_t v___y_375_; lean_object* v___x_376_; uint8_t v_tag_377_; 
v_ref_373_ = lean_ctor_get(v___y_370_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__1_spec__1(v_msg_367_, v___y_368_, v___y_369_, v___y_370_, v___y_371_);
v___y_374_ = _res.v0;
v___y_375_ = _res.v1;
}
lean_inc(v_ref_373_);
v___x_376_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_376_, 0, v_ref_373_);
lean_ctor_set(v___x_376_, 1, v___y_374_);
v_tag_377_ = 1;
struct lean_results_1 _res = {v___x_376_, v_tag_377_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__1___redArg___boxed(lean_object* v_msg_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_){
_start:
{
lean_object* v_res_384_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__1___redArg(v_msg_378_, v___y_379_, v___y_380_, v___y_381_, v___y_382_);
v_res_384_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_384_, 0, _res.v0);
}
lean_dec(v___y_382_);
lean_dec_ref(v___y_381_);
lean_dec(v___y_380_);
lean_dec_ref(v___y_379_);
return v_res_384_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___lam__0___closed__2(void){
_start:
{
lean_object* v___x_387_; lean_object* v___x_388_; 
v___x_387_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___lam__0___closed__1));
v___x_388_ = l_Lean_stringToMessageData(v___x_387_);
return v___x_388_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___lam__0(lean_object* v___x_389_, lean_object* v_ctor_390_, lean_object* v_args_391_, lean_object* v___y_392_, lean_object* v___y_393_, lean_object* v___y_394_, lean_object* v___y_395_){
_start:
{
lean_object* v___x_404_; uint8_t v___x_405_; 
v___x_404_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___lam__0___closed__0));
v___x_405_ = lean_string_dec_eq(v_ctor_390_, v___x_404_);
if (v___x_405_ == 0)
{
return l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__0___redArg();
}
else
{
lean_object* v___x_408_; lean_object* v___x_409_; uint8_t v___x_410_; 
v___x_408_ = lean_array_get_size(v_args_391_);
v___x_409_ = lean_unsigned_to_nat(1u);
v___x_410_ = lean_nat_dec_eq(v___x_408_, v___x_409_);
if (v___x_410_ == 0)
{
lean_object* v___x_411_; lean_object* v___y_412_; uint8_t v___y_413_; uint8_t v_tag_414_; 
v___x_411_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___lam__0___closed__2, &l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___lam__0___closed__2_once, _init_l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___lam__0___closed__2);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__1___redArg(v___x_411_, v___y_392_, v___y_393_, v___y_394_, v___y_395_);
v___y_412_ = _res.v0;
v___y_413_ = _res.v1;
}
v_tag_414_ = 1;
struct lean_results_1 _res = {v___y_412_, v_tag_414_};
return _res;
}
else
{
goto v___jp_397_;
}
}
v___jp_397_:
{
lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___y_400_; uint8_t v___y_401_; 
v___x_398_ = lean_unsigned_to_nat(0u);
v___x_399_ = lean_array_get_borrowed(v___x_389_, v_args_391_, v___x_398_);
lean_inc(v___x_399_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(v___x_399_, v___y_392_, v___y_393_, v___y_394_, v___y_395_);
v___y_400_ = _res.v0;
v___y_401_ = _res.v1;
}
if (v___y_401_ == 0)
{
uint8_t v_tag_402_; 
v_tag_402_ = 0;
struct lean_results_1 _res = {v___y_400_, v_tag_402_};
return _res;
}
else
{
uint8_t v_tag_403_; 
v_tag_403_ = 1;
struct lean_results_1 _res = {v___y_400_, v_tag_403_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___lam__0___boxed(lean_object* v___x_415_, lean_object* v_ctor_416_, lean_object* v_args_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_, lean_object* v___y_421_, lean_object* v___y_422_){
_start:
{
lean_object* v_res_423_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___lam__0(v___x_415_, v_ctor_416_, v_args_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_);
v_res_423_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_423_, 0, _res.v0);
}
lean_dec(v___y_421_);
lean_dec_ref(v___y_420_);
lean_dec(v___y_419_);
lean_dec_ref(v___y_418_);
lean_dec_ref(v_args_417_);
lean_dec_ref(v_ctor_416_);
lean_dec_ref(v___x_415_);
return v_res_423_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__0(void){
_start:
{
lean_object* v___x_424_; lean_object* v___f_425_; 
v___x_424_ = l_Lean_instInhabitedExpr;
v___f_425_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___lam__0___boxed), 8, 1);
lean_closure_set(v___f_425_, 0, v___x_424_);
return v___f_425_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr(lean_object* v_a_435_, lean_object* v_a_436_, lean_object* v_a_437_, lean_object* v_a_438_, lean_object* v_a_439_){
_start:
{
lean_object* v___f_441_; lean_object* v___x_442_; 
v___f_441_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__0, &l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__0_once, _init_l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__0);
v___x_442_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__5));
return l_Lean_Elab_ConfigEval_EvalExpr_withSimpleEvalExpr___redArg(v___x_442_, v___f_441_, v_a_435_, v_a_436_, v_a_437_, v_a_438_, v_a_439_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___boxed(lean_object* v_a_445_, lean_object* v_a_446_, lean_object* v_a_447_, lean_object* v_a_448_, lean_object* v_a_449_, lean_object* v_a_450_){
_start:
{
lean_object* v_res_451_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr(v_a_445_, v_a_446_, v_a_447_, v_a_448_, v_a_449_);
v_res_451_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_451_, 0, _res.v0);
}
lean_dec(v_a_449_);
lean_dec_ref(v_a_448_);
lean_dec(v_a_447_);
lean_dec_ref(v_a_446_);
return v_res_451_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__1(lean_object* v_00_u03b1_452_, lean_object* v_msg_453_, lean_object* v___y_454_, lean_object* v___y_455_, lean_object* v___y_456_, lean_object* v___y_457_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__1___redArg(v_msg_453_, v___y_454_, v___y_455_, v___y_456_, v___y_457_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__1___boxed(lean_object* v_00_u03b1_461_, lean_object* v_msg_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_){
_start:
{
lean_object* v_res_468_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__1(v_00_u03b1_461_, v_msg_462_, v___y_463_, v___y_464_, v___y_465_, v___y_466_);
v_res_468_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_468_, 0, _res.v0);
}
lean_dec(v___y_466_);
lean_dec_ref(v___y_465_);
lean_dec(v___y_464_);
lean_dec_ref(v___y_463_);
return v_res_468_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig___closed__1(void){
_start:
{
lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; 
v___x_470_ = lean_box(0);
v___x_471_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__5));
v___x_472_ = l_Lean_Expr_const___override(v___x_471_, v___x_470_);
return v___x_472_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig___closed__2(void){
_start:
{
lean_object* v___x_473_; lean_object* v___x_474_; 
v___x_473_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig___closed__1, &l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig___closed__1_once, _init_l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig___closed__1);
v___x_474_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_474_, 0, v___x_473_);
return v___x_474_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig___closed__3(void){
_start:
{
lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; 
v___x_475_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig___closed__2, &l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig___closed__2_once, _init_l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig___closed__2);
v___x_476_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig___closed__0));
v___x_477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_477_, 0, v___x_476_);
lean_ctor_set(v___x_477_, 1, v___x_475_);
return v___x_477_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig(void){
_start:
{
lean_object* v___x_478_; 
v___x_478_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig___closed__3, &l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig___closed__3_once, _init_l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig___closed__3);
return v___x_478_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__5(lean_object* v_x_486_, lean_object* v_x_487_){
_start:
{
if (!lean_is_scalar(v_x_487_))
{
lean_object* v_head_488_; lean_object* v_tail_489_; lean_object* v___x_491_; uint8_t v_isShared_492_; uint8_t v_isSharedCheck_511_; 
v_head_488_ = lean_ctor_get(v_x_487_, 0);
v_tail_489_ = lean_ctor_get(v_x_487_, 1);
v_isSharedCheck_511_ = !lean_is_exclusive(v_x_487_);
if (v_isSharedCheck_511_ == 0)
{
v___x_491_ = v_x_487_;
v_isShared_492_ = v_isSharedCheck_511_;
goto v_resetjp_490_;
}
else
{
lean_inc(v_tail_489_);
lean_inc(v_head_488_);
lean_dec(v_x_487_);
v___x_491_ = lean_box(0);
v_isShared_492_ = v_isSharedCheck_511_;
goto v_resetjp_490_;
}
v_resetjp_490_:
{
lean_object* v_before_493_; lean_object* v___x_495_; uint8_t v_isShared_496_; uint8_t v_isSharedCheck_509_; 
v_before_493_ = lean_ctor_get(v_head_488_, 0);
v_isSharedCheck_509_ = !lean_is_exclusive(v_head_488_);
if (v_isSharedCheck_509_ == 0)
{
lean_object* v_unused_510_; 
v_unused_510_ = lean_ctor_get(v_head_488_, 1);
lean_dec(v_unused_510_);
v___x_495_ = v_head_488_;
v_isShared_496_ = v_isSharedCheck_509_;
goto v_resetjp_494_;
}
else
{
lean_inc(v_before_493_);
lean_dec(v_head_488_);
v___x_495_ = lean_box(0);
v_isShared_496_ = v_isSharedCheck_509_;
goto v_resetjp_494_;
}
v_resetjp_494_:
{
lean_object* v___x_497_; lean_object* v___x_499_; 
v___x_497_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__5___closed__0));
if (v_isShared_496_ == 0)
{
lean_ctor_set_tag(v___x_495_, 8);
lean_ctor_set(v___x_495_, 1, v___x_497_);
lean_ctor_set(v___x_495_, 0, v_x_486_);
v___x_499_ = v___x_495_;
goto v_reusejp_498_;
}
else
{
lean_object* v_reuseFailAlloc_508_; 
v_reuseFailAlloc_508_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_508_, 0, v_x_486_);
lean_ctor_set(v_reuseFailAlloc_508_, 1, v___x_497_);
v___x_499_ = v_reuseFailAlloc_508_;
goto v_reusejp_498_;
}
v_reusejp_498_:
{
lean_object* v___x_500_; lean_object* v___x_502_; 
v___x_500_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__5___closed__3));
if (v_isShared_492_ == 0)
{
lean_ctor_set_tag(v___x_491_, 8);
lean_ctor_set(v___x_491_, 1, v___x_500_);
lean_ctor_set(v___x_491_, 0, v___x_499_);
v___x_502_ = v___x_491_;
goto v_reusejp_501_;
}
else
{
lean_object* v_reuseFailAlloc_507_; 
v_reuseFailAlloc_507_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_507_, 0, v___x_499_);
lean_ctor_set(v_reuseFailAlloc_507_, 1, v___x_500_);
v___x_502_ = v_reuseFailAlloc_507_;
goto v_reusejp_501_;
}
v_reusejp_501_:
{
lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; 
v___x_503_ = l_Lean_MessageData_ofSyntax(v_before_493_);
v___x_504_ = l_Lean_indentD(v___x_503_);
v___x_505_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_505_, 0, v___x_502_);
lean_ctor_set(v___x_505_, 1, v___x_504_);
v_x_486_ = v___x_505_;
v_x_487_ = v_tail_489_;
goto _start;
}
}
}
}
}
else
{
return v_x_486_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__4(lean_object* v_opts_512_, lean_object* v_opt_513_){
_start:
{
lean_object* v_name_514_; lean_object* v_defValue_515_; lean_object* v_map_516_; lean_object* v___x_517_; 
v_name_514_ = lean_ctor_get(v_opt_513_, 0);
v_defValue_515_ = lean_ctor_get(v_opt_513_, 1);
v_map_516_ = lean_ctor_get(v_opts_512_, 0);
v___x_517_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_516_, v_name_514_);
if (!lean_is_scalar(v___x_517_))
{
lean_object* v_val_519_; 
v_val_519_ = lean_ctor_get(v___x_517_, 0);
lean_inc(v_val_519_);
lean_dec_ref_known(v___x_517_, 1);
if (lean_obj_tag(v_val_519_) == 1)
{
uint8_t v_v_520_; 
v_v_520_ = lean_ctor_get_uint8(v_val_519_, 0);
lean_dec_ref_known(v_val_519_, 0);
return v_v_520_;
}
else
{
uint8_t v___x_521_; 
lean_dec(v_val_519_);
v___x_521_ = lean_unbox(v_defValue_515_);
return v___x_521_;
}
}
else
{
uint8_t v___x_518_; 
v___x_518_ = lean_unbox(v_defValue_515_);
return v___x_518_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__4___boxed(lean_object* v_opts_522_, lean_object* v_opt_523_){
_start:
{
uint8_t v_res_524_; lean_object* v_r_525_; 
v_res_524_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__4(v_opts_522_, v_opt_523_);
lean_dec_ref(v_opt_523_);
lean_dec_ref(v_opts_522_);
v_r_525_ = lean_box(v_res_524_);
return v_r_525_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg(lean_object* v_msgData_531_, lean_object* v_macroStack_532_, lean_object* v___y_533_){
_start:
{
lean_object* v___x_535_; lean_object* v___x_536_; uint8_t v___x_537_; 
v___x_535_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_533_);
v___x_536_ = l_Lean_Elab_pp_macroStack;
v___x_537_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__4(v___x_535_, v___x_536_);
lean_dec_ref(v___x_535_);
if (v___x_537_ == 0)
{
uint8_t v_tag_538_; 
lean_dec(v_macroStack_532_);
v_tag_538_ = 0;
struct lean_results_1 _res = {v_msgData_531_, v_tag_538_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_532_))
{
lean_object* v_head_540_; lean_object* v_after_541_; lean_object* v___x_543_; uint8_t v_isShared_544_; uint8_t v_isSharedCheck_556_; 
v_head_540_ = lean_ctor_get(v_macroStack_532_, 0);
lean_inc(v_head_540_);
v_after_541_ = lean_ctor_get(v_head_540_, 1);
v_isSharedCheck_556_ = !lean_is_exclusive(v_head_540_);
if (v_isSharedCheck_556_ == 0)
{
lean_object* v_unused_557_; 
v_unused_557_ = lean_ctor_get(v_head_540_, 0);
lean_dec(v_unused_557_);
v___x_543_ = v_head_540_;
v_isShared_544_ = v_isSharedCheck_556_;
goto v_resetjp_542_;
}
else
{
lean_inc(v_after_541_);
lean_dec(v_head_540_);
v___x_543_ = lean_box(0);
v_isShared_544_ = v_isSharedCheck_556_;
goto v_resetjp_542_;
}
v_resetjp_542_:
{
lean_object* v___x_545_; lean_object* v___x_547_; 
v___x_545_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__5___closed__0));
if (v_isShared_544_ == 0)
{
lean_ctor_set_tag(v___x_543_, 8);
lean_ctor_set(v___x_543_, 1, v___x_545_);
lean_ctor_set(v___x_543_, 0, v_msgData_531_);
v___x_547_ = v___x_543_;
goto v_reusejp_546_;
}
else
{
lean_object* v_reuseFailAlloc_555_; 
v_reuseFailAlloc_555_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_555_, 0, v_msgData_531_);
lean_ctor_set(v_reuseFailAlloc_555_, 1, v___x_545_);
v___x_547_ = v_reuseFailAlloc_555_;
goto v_reusejp_546_;
}
v_reusejp_546_:
{
lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v_msgData_552_; lean_object* v___x_553_; uint8_t v_tag_554_; 
v___x_548_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg___closed__2));
v___x_549_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_549_, 0, v___x_547_);
lean_ctor_set(v___x_549_, 1, v___x_548_);
v___x_550_ = l_Lean_MessageData_ofSyntax(v_after_541_);
v___x_551_ = l_Lean_indentD(v___x_550_);
v_msgData_552_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_552_, 0, v___x_549_);
lean_ctor_set(v_msgData_552_, 1, v___x_551_);
v___x_553_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__5(v_msgData_552_, v_macroStack_532_);
v_tag_554_ = 0;
struct lean_results_1 _res = {v___x_553_, v_tag_554_};
return _res;
}
}
}
else
{
uint8_t v_tag_539_; 
v_tag_539_ = 0;
struct lean_results_1 _res = {v_msgData_531_, v_tag_539_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_msgData_558_, lean_object* v_macroStack_559_, lean_object* v___y_560_, lean_object* v___y_561_){
_start:
{
lean_object* v_res_562_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg(v_msgData_558_, v_macroStack_559_, v___y_560_);
v_res_562_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_562_, 0, _res.v0);
}
lean_dec_ref(v___y_560_);
return v_res_562_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1___redArg(lean_object* v_msg_563_, lean_object* v___y_564_, lean_object* v___y_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_){
_start:
{
lean_object* v_ref_571_; lean_object* v_macroStack_572_; lean_object* v___x_573_; lean_object* v___y_574_; uint8_t v___y_575_; lean_object* v___y_576_; uint8_t v___y_577_; lean_object* v___x_578_; uint8_t v_tag_579_; 
v_ref_571_ = lean_ctor_get(v___y_568_, 2);
v_macroStack_572_ = lean_ctor_get(v___y_564_, 1);
v___x_573_ = l_Lean_Elab_getBetterRef(v_ref_571_, v_macroStack_572_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__1_spec__1(v_msg_563_, v___y_566_, v___y_567_, v___y_568_, v___y_569_);
v___y_574_ = _res.v0;
v___y_575_ = _res.v1;
}
lean_inc(v_macroStack_572_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg(v___y_574_, v_macroStack_572_, v___y_568_);
v___y_576_ = _res.v0;
v___y_577_ = _res.v1;
}
v___x_578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_578_, 0, v___x_573_);
lean_ctor_set(v___x_578_, 1, v___y_576_);
v_tag_579_ = 1;
struct lean_results_1 _res = {v___x_578_, v_tag_579_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1___redArg___boxed(lean_object* v_msg_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_){
_start:
{
lean_object* v_res_588_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1___redArg(v_msg_580_, v___y_581_, v___y_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_);
v_res_588_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_588_, 0, _res.v0);
}
lean_dec(v___y_586_);
lean_dec_ref(v___y_585_);
lean_dec(v___y_584_);
lean_dec_ref(v___y_583_);
lean_dec(v___y_582_);
lean_dec_ref(v___y_581_);
return v_res_588_;
}
}
static lean_object* _init_l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; 
v___x_589_ = lean_box(0);
v___x_590_ = l_Lean_Elab_abortTermExceptionId;
v___x_591_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_591_, 0, v___x_590_);
lean_ctor_set(v___x_591_, 1, v___x_589_);
return v___x_591_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__2___redArg(){
_start:
{
lean_object* v___x_593_; uint8_t v_tag_594_; 
v___x_593_ = lean_obj_once(&l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__2___redArg___closed__0, &l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__2___redArg___closed__0_once, _init_l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__2___redArg___closed__0);
v_tag_594_ = 1;
struct lean_results_1 _res = {v___x_593_, v_tag_594_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__2___redArg___boxed(lean_object* v___y_595_){
_start:
{
lean_object* v_res_596_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__2___redArg();
v_res_596_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_596_, 0, _res.v0);
}
return v_res_596_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__0___redArg(lean_object* v_e_597_, lean_object* v___y_598_){
_start:
{
uint8_t v___x_600_; 
v___x_600_ = l_Lean_Expr_hasMVar(v_e_597_);
if (v___x_600_ == 0)
{
uint8_t v_tag_601_; 
v_tag_601_ = 0;
struct lean_results_1 _res = {v_e_597_, v_tag_601_};
return _res;
}
else
{
lean_object* v___x_602_; lean_object* v_mctx_603_; lean_object* v___x_604_; lean_object* v_fst_605_; lean_object* v_snd_606_; lean_object* v___x_607_; lean_object* v_cache_608_; lean_object* v_zetaDeltaFVarIds_609_; lean_object* v_postponed_610_; lean_object* v_diag_611_; lean_object* v___x_613_; uint8_t v_isShared_614_; uint8_t v_isSharedCheck_620_; 
v___x_602_ = lean_st_ref_get(v___y_598_);
v_mctx_603_ = lean_ctor_get(v___x_602_, 0);
lean_inc_ref(v_mctx_603_);
lean_dec(v___x_602_);
v___x_604_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_597_, v_mctx_603_);
v_fst_605_ = lean_ctor_get(v___x_604_, 0);
lean_inc(v_fst_605_);
v_snd_606_ = lean_ctor_get(v___x_604_, 1);
lean_inc(v_snd_606_);
lean_dec_ref(v___x_604_);
v___x_607_ = lean_st_ref_take(v___y_598_);
v_cache_608_ = lean_ctor_get(v___x_607_, 1);
v_zetaDeltaFVarIds_609_ = lean_ctor_get(v___x_607_, 2);
v_postponed_610_ = lean_ctor_get(v___x_607_, 3);
v_diag_611_ = lean_ctor_get(v___x_607_, 4);
v_isSharedCheck_620_ = !lean_is_exclusive(v___x_607_);
if (v_isSharedCheck_620_ == 0)
{
lean_object* v_unused_621_; 
v_unused_621_ = lean_ctor_get(v___x_607_, 0);
lean_dec(v_unused_621_);
v___x_613_ = v___x_607_;
v_isShared_614_ = v_isSharedCheck_620_;
goto v_resetjp_612_;
}
else
{
lean_inc(v_diag_611_);
lean_inc(v_postponed_610_);
lean_inc(v_zetaDeltaFVarIds_609_);
lean_inc(v_cache_608_);
lean_dec(v___x_607_);
v___x_613_ = lean_box(0);
v_isShared_614_ = v_isSharedCheck_620_;
goto v_resetjp_612_;
}
v_resetjp_612_:
{
lean_object* v___x_616_; 
if (v_isShared_614_ == 0)
{
lean_ctor_set(v___x_613_, 0, v_snd_606_);
v___x_616_ = v___x_613_;
goto v_reusejp_615_;
}
else
{
lean_object* v_reuseFailAlloc_619_; 
v_reuseFailAlloc_619_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_619_, 0, v_snd_606_);
lean_ctor_set(v_reuseFailAlloc_619_, 1, v_cache_608_);
lean_ctor_set(v_reuseFailAlloc_619_, 2, v_zetaDeltaFVarIds_609_);
lean_ctor_set(v_reuseFailAlloc_619_, 3, v_postponed_610_);
lean_ctor_set(v_reuseFailAlloc_619_, 4, v_diag_611_);
v___x_616_ = v_reuseFailAlloc_619_;
goto v_reusejp_615_;
}
v_reusejp_615_:
{
lean_object* v___x_617_; uint8_t v_tag_618_; 
v___x_617_ = lean_st_ref_put(v___y_598_, v___x_616_);
v_tag_618_ = 0;
struct lean_results_1 _res = {v_fst_605_, v_tag_618_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__0___redArg___boxed(lean_object* v_e_622_, lean_object* v___y_623_, lean_object* v___y_624_){
_start:
{
lean_object* v_res_625_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__0___redArg(v_e_622_, v___y_623_);
v_res_625_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_625_, 0, _res.v0);
}
lean_dec(v___y_623_);
return v_res_625_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__1(void){
_start:
{
lean_object* v___x_627_; lean_object* v___x_628_; 
v___x_627_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__0));
v___x_628_ = l_Lean_stringToMessageData(v___x_627_);
return v___x_628_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__2(void){
_start:
{
lean_object* v___x_629_; lean_object* v___x_630_; 
v___x_629_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig___closed__1, &l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig___closed__1_once, _init_l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig___closed__1);
v___x_630_ = l_Lean_MessageData_ofExpr(v___x_629_);
return v___x_630_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__3(void){
_start:
{
lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; 
v___x_631_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__2, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__2_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__2);
v___x_632_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__1, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__1_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__1);
v___x_633_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_633_, 0, v___x_632_);
lean_ctor_set(v___x_633_, 1, v___x_631_);
return v___x_633_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__5(void){
_start:
{
lean_object* v___x_635_; lean_object* v___x_636_; 
v___x_635_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__4));
v___x_636_ = l_Lean_stringToMessageData(v___x_635_);
return v___x_636_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__6(void){
_start:
{
lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; 
v___x_637_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__5, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__5_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__5);
v___x_638_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__3, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__3_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__3);
v___x_639_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_639_, 0, v___x_638_);
lean_ctor_set(v___x_639_, 1, v___x_637_);
return v___x_639_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__8(void){
_start:
{
lean_object* v___x_641_; lean_object* v___x_642_; 
v___x_641_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__7));
v___x_642_ = l_Lean_stringToMessageData(v___x_641_);
return v___x_642_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__10(void){
_start:
{
lean_object* v___x_644_; lean_object* v___x_645_; 
v___x_644_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__9));
v___x_645_ = l_Lean_stringToMessageData(v___x_644_);
return v___x_645_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0(lean_object* v_stx_646_, lean_object* v_a_647_, lean_object* v_a_648_, lean_object* v_a_649_, lean_object* v_a_650_, lean_object* v_a_651_, lean_object* v_a_652_){
_start:
{
lean_object* v_ty_x3f_654_; uint8_t v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v_toCold_660_; lean_object* v_currRecDepth_661_; lean_object* v_ref_662_; uint16_t v_optionFlags_663_; uint8_t v_suppressElabErrors_664_; uint8_t v_checkDeprecated_665_; uint8_t v_isRecordingDeps_666_; uint8_t v___x_667_; lean_object* v_ref_668_; lean_object* v___x_669_; lean_object* v___y_670_; uint8_t v___y_671_; 
v_ty_x3f_654_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig___closed__2, &l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig___closed__2_once, _init_l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig___closed__2);
v___x_655_ = 1;
v___x_656_ = lean_box(0);
v___x_657_ = lean_box(v___x_655_);
v___x_658_ = lean_box(v___x_655_);
lean_inc(v_stx_646_);
v___x_659_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_elabTermEnsuringType___boxed), 12, 5);
lean_closure_set(v___x_659_, 0, v_stx_646_);
lean_closure_set(v___x_659_, 1, v_ty_x3f_654_);
lean_closure_set(v___x_659_, 2, v___x_657_);
lean_closure_set(v___x_659_, 3, v___x_658_);
lean_closure_set(v___x_659_, 4, v___x_656_);
v_toCold_660_ = lean_ctor_get(v_a_651_, 0);
v_currRecDepth_661_ = lean_ctor_get(v_a_651_, 1);
v_ref_662_ = lean_ctor_get(v_a_651_, 2);
v_optionFlags_663_ = lean_ctor_get_uint16(v_a_651_, sizeof(void*)*3);
v_suppressElabErrors_664_ = lean_ctor_get_uint8(v_a_651_, sizeof(void*)*3 + 2);
v_checkDeprecated_665_ = lean_ctor_get_uint8(v_a_651_, sizeof(void*)*3 + 3);
v_isRecordingDeps_666_ = lean_ctor_get_uint8(v_a_651_, sizeof(void*)*3 + 4);
v___x_667_ = 1;
v_ref_668_ = l_Lean_replaceRef(v_stx_646_, v_ref_662_);
lean_dec(v_stx_646_);
lean_inc(v_currRecDepth_661_);
lean_inc_ref(v_toCold_660_);
v___x_669_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_669_, 0, v_toCold_660_);
lean_ctor_set(v___x_669_, 1, v_currRecDepth_661_);
lean_ctor_set(v___x_669_, 2, v_ref_668_);
lean_ctor_set_uint16(v___x_669_, sizeof(void*)*3, v_optionFlags_663_);
lean_ctor_set_uint8(v___x_669_, sizeof(void*)*3 + 2, v_suppressElabErrors_664_);
lean_ctor_set_uint8(v___x_669_, sizeof(void*)*3 + 3, v_checkDeprecated_665_);
lean_ctor_set_uint8(v___x_669_, sizeof(void*)*3 + 4, v_isRecordingDeps_666_);
{
struct lean_results_1 _res = l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_box(0), v___x_659_, v___x_667_, v_a_647_, v_a_648_, v_a_649_, v_a_650_, v___x_669_, v_a_652_);
v___y_670_ = _res.v0;
v___y_671_ = _res.v1;
}
if (v___y_671_ == 0)
{
lean_object* v___y_672_; uint8_t v___y_673_; lean_object* v___y_675_; lean_object* v___y_676_; lean_object* v___y_677_; lean_object* v___y_678_; lean_object* v___y_679_; lean_object* v___y_680_; lean_object* v___y_704_; lean_object* v___y_705_; lean_object* v___y_706_; lean_object* v___y_707_; lean_object* v___y_708_; lean_object* v___y_709_; lean_object* v___y_721_; lean_object* v___y_722_; lean_object* v___y_723_; lean_object* v___y_724_; lean_object* v___y_725_; lean_object* v___y_726_; uint8_t v___x_733_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__0___redArg(v___y_670_, v_a_650_);
v___y_672_ = _res.v0;
v___y_673_ = _res.v1;
}
v___x_733_ = l_Lean_Expr_hasSorry(v___y_672_);
if (v___x_733_ == 0)
{
v___y_704_ = v_a_647_;
v___y_705_ = v_a_648_;
v___y_706_ = v_a_649_;
v___y_707_ = v_a_650_;
v___y_708_ = v___x_669_;
v___y_709_ = v_a_652_;
goto v___jp_703_;
}
else
{
uint8_t v___x_734_; 
v___x_734_ = l_Lean_Expr_hasSyntheticSorry(v___y_672_);
if (v___x_734_ == 0)
{
v___y_721_ = v_a_647_;
v___y_722_ = v_a_648_;
v___y_723_ = v_a_649_;
v___y_724_ = v_a_650_;
v___y_725_ = v___x_669_;
v___y_726_ = v_a_652_;
goto v___jp_720_;
}
else
{
lean_object* v___y_735_; uint8_t v___y_736_; uint8_t v_tag_737_; 
lean_dec(v___y_672_);
lean_dec_ref_known(v___x_669_, 3);
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__2___redArg();
v___y_735_ = _res.v0;
v___y_736_ = _res.v1;
}
v_tag_737_ = 1;
struct lean_results_1 _res = {v___y_735_, v_tag_737_};
return _res;
}
}
v___jp_674_:
{
lean_object* v___x_681_; lean_object* v___y_682_; uint8_t v___y_683_; 
v___x_681_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_inc(v___y_672_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr(v___y_672_, v___y_677_, v___y_678_, v___y_679_, v___y_680_);
v___y_682_ = _res.v0;
v___y_683_ = _res.v1;
}
if (v___y_683_ == 0)
{
lean_dec_ref(v___y_679_);
lean_dec(v___y_672_);
struct lean_results_1 _res = {v___y_682_, v___y_683_};
return _res;
}
else
{
uint8_t v___x_684_; 
v___x_684_ = l_Lean_Exception_isInterrupt(v___y_682_);
if (v___x_684_ == 0)
{
uint8_t v___x_685_; 
lean_inc(v___y_682_);
v___x_685_ = l_Lean_Exception_isRuntime(v___y_682_);
if (v___x_685_ == 0)
{
if (lean_obj_tag(v___y_682_) == 0)
{
lean_dec_ref(v___y_679_);
lean_dec(v___y_672_);
struct lean_results_1 _res = {v___y_682_, v___y_683_};
return _res;
}
else
{
lean_object* v_id_686_; uint8_t v___x_687_; 
v_id_686_ = lean_ctor_get(v___y_682_, 0);
v___x_687_ = l_Lean_instBEqInternalExceptionId_beq(v___x_681_, v_id_686_);
if (v___x_687_ == 0)
{
lean_dec_ref(v___y_679_);
lean_dec(v___y_672_);
struct lean_results_1 _res = {v___y_682_, v___y_683_};
return _res;
}
else
{
lean_object* v___x_689_; uint8_t v_isShared_690_; uint8_t v_isSharedCheck_700_; 
v_isSharedCheck_700_ = !lean_is_exclusive(v___y_682_);
if (v_isSharedCheck_700_ == 0)
{
lean_object* v_unused_701_; lean_object* v_unused_702_; 
v_unused_701_ = lean_ctor_get(v___y_682_, 1);
lean_dec(v_unused_701_);
v_unused_702_ = lean_ctor_get(v___y_682_, 0);
lean_dec(v_unused_702_);
v___x_689_ = v___y_682_;
v_isShared_690_ = v_isSharedCheck_700_;
goto v_resetjp_688_;
}
else
{
lean_dec(v___y_682_);
v___x_689_ = lean_box(0);
v_isShared_690_ = v_isSharedCheck_700_;
goto v_resetjp_688_;
}
v_resetjp_688_:
{
lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_695_; 
v___x_691_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__6, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__6_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__6);
v___x_692_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__8, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__8_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__8);
v___x_693_ = l_Lean_indentExpr(v___y_672_);
if (v_isShared_690_ == 0)
{
lean_ctor_set_tag(v___x_689_, 8);
lean_ctor_set(v___x_689_, 1, v___x_693_);
lean_ctor_set(v___x_689_, 0, v___x_692_);
v___x_695_ = v___x_689_;
goto v_reusejp_694_;
}
else
{
lean_object* v_reuseFailAlloc_699_; 
v_reuseFailAlloc_699_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_699_, 0, v___x_692_);
lean_ctor_set(v_reuseFailAlloc_699_, 1, v___x_693_);
v___x_695_ = v_reuseFailAlloc_699_;
goto v_reusejp_694_;
}
v_reusejp_694_:
{
lean_object* v___x_696_; lean_object* v___y_697_; uint8_t v___y_698_; 
v___x_696_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_696_, 0, v___x_695_);
lean_ctor_set(v___x_696_, 1, v___x_691_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1___redArg(v___x_696_, v___y_675_, v___y_676_, v___y_677_, v___y_678_, v___y_679_, v___y_680_);
v___y_697_ = _res.v0;
v___y_698_ = _res.v1;
}
lean_dec_ref(v___y_679_);
struct lean_results_1 _res = {v___y_697_, v___y_698_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v___y_679_);
lean_dec(v___y_672_);
struct lean_results_1 _res = {v___y_682_, v___y_683_};
return _res;
}
}
else
{
lean_dec_ref(v___y_679_);
lean_dec(v___y_672_);
struct lean_results_1 _res = {v___y_682_, v___y_683_};
return _res;
}
}
}
v___jp_703_:
{
lean_object* v___y_710_; uint8_t v___y_711_; 
lean_inc(v___y_672_);
{
struct lean_results_1 _res = l_Lean_Meta_getMVars(v___y_672_, v___y_706_, v___y_707_, v___y_708_, v___y_709_);
v___y_710_ = _res.v0;
v___y_711_ = _res.v1;
}
if (v___y_711_ == 0)
{
lean_object* v___y_712_; uint8_t v___y_713_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_logUnassignedUsingErrorInfos(v___y_710_, v___x_656_, v___y_704_, v___y_705_, v___y_706_, v___y_707_, v___y_708_, v___y_709_);
v___y_712_ = _res.v0;
v___y_713_ = _res.v1;
}
lean_dec(v___y_710_);
if (v___y_713_ == 0)
{
uint8_t v___x_714_; 
v___x_714_ = lean_unbox(v___y_712_);
lean_dec(v___y_712_);
if (v___x_714_ == 0)
{
v___y_675_ = v___y_704_;
v___y_676_ = v___y_705_;
v___y_677_ = v___y_706_;
v___y_678_ = v___y_707_;
v___y_679_ = v___y_708_;
v___y_680_ = v___y_709_;
goto v___jp_674_;
}
else
{
lean_object* v___y_715_; uint8_t v___y_716_; uint8_t v_tag_717_; 
lean_dec_ref(v___y_708_);
lean_dec(v___y_672_);
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__2___redArg();
v___y_715_ = _res.v0;
v___y_716_ = _res.v1;
}
v_tag_717_ = 1;
struct lean_results_1 _res = {v___y_715_, v_tag_717_};
return _res;
}
}
else
{
uint8_t v_tag_718_; 
lean_dec_ref(v___y_708_);
lean_dec(v___y_672_);
v_tag_718_ = 1;
struct lean_results_1 _res = {v___y_712_, v_tag_718_};
return _res;
}
}
else
{
uint8_t v_tag_719_; 
lean_dec_ref(v___y_708_);
lean_dec(v___y_672_);
v_tag_719_ = 1;
struct lean_results_1 _res = {v___y_710_, v_tag_719_};
return _res;
}
}
v___jp_720_:
{
lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___y_730_; uint8_t v___y_731_; uint8_t v_tag_732_; 
v___x_727_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__10, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__10_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___closed__10);
v___x_728_ = l_Lean_indentExpr(v___y_672_);
v___x_729_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_729_, 0, v___x_727_);
lean_ctor_set(v___x_729_, 1, v___x_728_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1___redArg(v___x_729_, v___y_721_, v___y_722_, v___y_723_, v___y_724_, v___y_725_, v___y_726_);
v___y_730_ = _res.v0;
v___y_731_ = _res.v1;
}
lean_dec_ref(v___y_725_);
v_tag_732_ = 1;
struct lean_results_1 _res = {v___y_730_, v_tag_732_};
return _res;
}
}
else
{
uint8_t v_tag_738_; 
lean_dec_ref_known(v___x_669_, 3);
v_tag_738_ = 1;
struct lean_results_1 _res = {v___y_670_, v_tag_738_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0___boxed(lean_object* v_stx_739_, lean_object* v_a_740_, lean_object* v_a_741_, lean_object* v_a_742_, lean_object* v_a_743_, lean_object* v_a_744_, lean_object* v_a_745_, lean_object* v_a_746_){
_start:
{
lean_object* v_res_747_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0(v_stx_739_, v_a_740_, v_a_741_, v_a_742_, v_a_743_, v_a_744_, v_a_745_);
v_res_747_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_747_, 0, _res.v0);
}
lean_dec(v_a_745_);
lean_dec_ref(v_a_744_);
lean_dec(v_a_743_);
lean_dec_ref(v_a_742_);
lean_dec(v_a_741_);
lean_dec_ref(v_a_740_);
return v_res_747_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0(uint8_t v_config_758_, lean_object* v_item_759_, lean_object* v___y_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_, lean_object* v___y_764_, lean_object* v___y_765_){
_start:
{
lean_object* v_item_768_; lean_object* v___x_772_; lean_object* v___y_773_; uint8_t v___y_774_; 
v___x_772_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__5));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo(v_item_759_, v___x_772_, v___y_760_, v___y_761_, v___y_762_, v___y_763_, v___y_764_, v___y_765_);
v___y_773_ = _res.v0;
v___y_774_ = _res.v1;
}
if (v___y_774_ == 0)
{
uint8_t v___x_775_; 
lean_dec(v___y_773_);
v___x_775_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v_item_759_);
if (v___x_775_ == 0)
{
lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; uint8_t v___x_779_; 
v___x_776_ = l_Lean_Elab_ConfigEval_ConfigItem_getRootStr(v_item_759_);
lean_inc_ref(v_item_759_);
v___x_777_ = l_Lean_Elab_ConfigEval_ConfigItem_shift(v_item_759_);
v___x_778_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0___closed__1));
v___x_779_ = lean_string_dec_eq(v___x_776_, v___x_778_);
if (v___x_779_ == 0)
{
lean_object* v___x_780_; uint8_t v___x_781_; 
v___x_780_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0___closed__2));
v___x_781_ = lean_string_dec_eq(v___x_776_, v___x_780_);
lean_dec_ref(v___x_776_);
if (v___x_781_ == 0)
{
lean_dec_ref(v_item_759_);
v_item_768_ = v___x_777_;
goto v___jp_767_;
}
else
{
lean_object* v___x_782_; lean_object* v___y_783_; uint8_t v___y_784_; 
v___x_782_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0___closed__3));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_759_, v___x_782_, v___y_760_, v___y_761_, v___y_762_, v___y_763_, v___y_764_, v___y_765_);
v___y_783_ = _res.v0;
v___y_784_ = _res.v1;
}
if (v___y_784_ == 0)
{
uint8_t v___x_785_; 
lean_dec(v___y_783_);
v___x_785_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_777_);
if (v___x_785_ == 0)
{
lean_dec_ref(v_item_759_);
v_item_768_ = v___x_777_;
goto v___jp_767_;
}
else
{
lean_object* v___y_786_; uint8_t v___y_787_; 
lean_dec_ref(v___x_777_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_759_, v___y_760_, v___y_761_, v___y_762_, v___y_763_, v___y_764_, v___y_765_);
v___y_786_ = _res.v0;
v___y_787_ = _res.v1;
}
if (v___y_787_ == 0)
{
uint8_t v_tag_788_; 
v_tag_788_ = 0;
struct lean_results_1 _res = {v___y_786_, v_tag_788_};
return _res;
}
else
{
uint8_t v_tag_789_; 
v_tag_789_ = 1;
struct lean_results_1 _res = {v___y_786_, v_tag_789_};
return _res;
}
}
}
else
{
uint8_t v_tag_790_; 
lean_dec_ref(v___x_777_);
lean_dec_ref(v_item_759_);
v_tag_790_ = 1;
struct lean_results_1 _res = {v___y_783_, v_tag_790_};
return _res;
}
}
}
else
{
uint8_t v___x_791_; 
lean_dec_ref(v___x_776_);
v___x_791_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_777_);
if (v___x_791_ == 0)
{
lean_dec_ref(v_item_759_);
v_item_768_ = v___x_777_;
goto v___jp_767_;
}
else
{
lean_object* v_value_792_; 
lean_dec_ref(v___x_777_);
v_value_792_ = lean_ctor_get(v_item_759_, 2);
lean_inc(v_value_792_);
lean_dec_ref(v_item_759_);
return l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0(v_value_792_, v___y_760_, v___y_761_, v___y_762_, v___y_763_, v___y_764_, v___y_765_);
}
}
}
else
{
v_item_768_ = v_item_759_;
goto v___jp_767_;
}
}
else
{
uint8_t v_tag_795_; 
lean_dec_ref(v_item_759_);
v_tag_795_ = 1;
struct lean_results_1 _res = {v___y_773_, v_tag_795_};
return _res;
}
v___jp_767_:
{
lean_object* v___x_769_; 
v___x_769_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0___closed__0));
return l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg(v_item_768_, v___x_769_, v___y_760_, v___y_761_, v___y_762_, v___y_763_, v___y_764_, v___y_765_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0___boxed(lean_object* v_config_796_, lean_object* v_item_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_, lean_object* v___y_801_, lean_object* v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_){
_start:
{
uint8_t v_config_2996__boxed_805_; lean_object* v_res_806_; 
v_config_2996__boxed_805_ = lean_unbox(v_config_796_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___lam__0(v_config_2996__boxed_805_, v_item_797_, v___y_798_, v___y_799_, v___y_800_, v___y_801_, v___y_802_, v___y_803_);
v_res_806_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_806_, 0, _res.v0);
}
lean_dec(v___y_803_);
lean_dec_ref(v___y_802_);
lean_dec(v___y_801_);
lean_dec_ref(v___y_800_);
lean_dec(v___y_799_);
lean_dec_ref(v___y_798_);
return v_res_806_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__0(lean_object* v_e_809_, lean_object* v___y_810_, lean_object* v___y_811_, lean_object* v___y_812_, lean_object* v___y_813_, lean_object* v___y_814_, lean_object* v___y_815_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__0___redArg(v_e_809_, v___y_813_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__0___boxed(lean_object* v_e_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_){
_start:
{
lean_object* v_res_827_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__0(v_e_819_, v___y_820_, v___y_821_, v___y_822_, v___y_823_, v___y_824_, v___y_825_);
v_res_827_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_827_, 0, _res.v0);
}
lean_dec(v___y_825_);
lean_dec_ref(v___y_824_);
lean_dec(v___y_823_);
lean_dec_ref(v___y_822_);
lean_dec(v___y_821_);
lean_dec_ref(v___y_820_);
return v_res_827_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__2(lean_object* v_00_u03b1_828_, lean_object* v___y_829_, lean_object* v___y_830_, lean_object* v___y_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_){
_start:
{
return l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__2___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__2___boxed(lean_object* v_00_u03b1_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_, lean_object* v___y_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_){
_start:
{
lean_object* v_res_846_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__2(v_00_u03b1_838_, v___y_839_, v___y_840_, v___y_841_, v___y_842_, v___y_843_, v___y_844_);
v_res_846_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_846_, 0, _res.v0);
}
lean_dec(v___y_844_);
lean_dec_ref(v___y_843_);
lean_dec(v___y_842_);
lean_dec_ref(v___y_841_);
lean_dec(v___y_840_);
lean_dec_ref(v___y_839_);
return v_res_846_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1(lean_object* v_00_u03b1_847_, lean_object* v_msg_848_, lean_object* v___y_849_, lean_object* v___y_850_, lean_object* v___y_851_, lean_object* v___y_852_, lean_object* v___y_853_, lean_object* v___y_854_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1___redArg(v_msg_848_, v___y_849_, v___y_850_, v___y_851_, v___y_852_, v___y_853_, v___y_854_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1___boxed(lean_object* v_00_u03b1_858_, lean_object* v_msg_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_, lean_object* v___y_866_){
_start:
{
lean_object* v_res_867_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1(v_00_u03b1_858_, v_msg_859_, v___y_860_, v___y_861_, v___y_862_, v___y_863_, v___y_864_, v___y_865_);
v_res_867_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_867_, 0, _res.v0);
}
lean_dec(v___y_865_);
lean_dec_ref(v___y_864_);
lean_dec(v___y_863_);
lean_dec_ref(v___y_862_);
lean_dec(v___y_861_);
lean_dec_ref(v___y_860_);
return v_res_867_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2(lean_object* v_msgData_868_, lean_object* v_macroStack_869_, lean_object* v___y_870_, lean_object* v___y_871_, lean_object* v___y_872_, lean_object* v___y_873_, lean_object* v___y_874_, lean_object* v___y_875_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg(v_msgData_868_, v_macroStack_869_, v___y_874_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2___boxed(lean_object* v_msgData_879_, lean_object* v_macroStack_880_, lean_object* v___y_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_, lean_object* v___y_886_, lean_object* v___y_887_){
_start:
{
lean_object* v_res_888_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem_spec__0_spec__1_spec__2(v_msgData_879_, v_macroStack_880_, v___y_881_, v___y_882_, v___y_883_, v___y_884_, v___y_885_, v___y_886_);
v_res_888_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_888_, 0, _res.v0);
}
lean_dec(v___y_886_);
lean_dec_ref(v___y_885_);
lean_dec(v___y_884_);
lean_dec_ref(v___y_883_);
lean_dec(v___y_882_);
lean_dec_ref(v___y_881_);
return v_res_888_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_elabImpossibleConfig___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; 
v___x_889_ = lean_box(0);
v___x_890_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___closed__5));
v___x_891_ = l_Lean_mkConst(v___x_890_, v___x_889_);
return v___x_891_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_elabImpossibleConfig___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_892_; lean_object* v___x_893_; 
v___x_892_ = lean_obj_once(&l_Lean_Elab_Tactic_elabImpossibleConfig___redArg___lam__0___closed__0, &l_Lean_Elab_Tactic_elabImpossibleConfig___redArg___lam__0___closed__0_once, _init_l_Lean_Elab_Tactic_elabImpossibleConfig___redArg___lam__0___closed__0);
v___x_893_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_893_, 0, v___x_892_);
return v___x_893_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabImpossibleConfig___redArg___lam__0(uint8_t v_cfg_894_, lean_object* v_cfgItem_895_, lean_object* v___y_896_, lean_object* v___y_897_, lean_object* v___y_898_, lean_object* v___y_899_, lean_object* v___y_900_, lean_object* v___y_901_){
_start:
{
lean_object* v___x_903_; lean_object* v___x_904_; 
v___x_903_ = lean_obj_once(&l_Lean_Elab_Tactic_elabImpossibleConfig___redArg___lam__0___closed__1, &l_Lean_Elab_Tactic_elabImpossibleConfig___redArg___lam__0___closed__1_once, _init_l_Lean_Elab_Tactic_elabImpossibleConfig___redArg___lam__0___closed__1);
v___x_904_ = lean_box(v_cfg_894_);
return l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg(v___x_904_, v_cfgItem_895_, v___x_903_, v___y_896_, v___y_897_, v___y_898_, v___y_899_, v___y_900_, v___y_901_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabImpossibleConfig___redArg___lam__0___boxed(lean_object* v_cfg_907_, lean_object* v_cfgItem_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_, lean_object* v___y_914_, lean_object* v___y_915_){
_start:
{
uint8_t v_cfg_boxed_916_; lean_object* v_res_917_; 
v_cfg_boxed_916_ = lean_unbox(v_cfg_907_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabImpossibleConfig___redArg___lam__0(v_cfg_boxed_916_, v_cfgItem_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_, v___y_914_);
v_res_917_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_917_, 0, _res.v0);
}
lean_dec(v___y_914_);
lean_dec_ref(v___y_913_);
lean_dec(v___y_912_);
lean_dec_ref(v___y_911_);
lean_dec(v___y_910_);
lean_dec_ref(v___y_909_);
lean_dec(v_cfgItem_908_);
return v_res_917_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabImpossibleConfig___redArg(lean_object* v_cfg_919_, uint8_t v_init_920_, uint8_t v_logExceptions_921_, lean_object* v_a_922_, lean_object* v_a_923_, lean_object* v_a_924_){
_start:
{
lean_object* v_onErr_926_; lean_object* v_eval_927_; 
v_onErr_926_ = ((lean_object*)(l_Lean_Elab_Tactic_elabImpossibleConfig___redArg___closed__0));
v_eval_927_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_elabImpossibleConfig_evalConfigItem___closed__0));
if (v_logExceptions_921_ == 0)
{
lean_object* v___x_928_; 
v___x_928_ = lean_box(v_init_920_);
return l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27___redArg(v_eval_927_, v___x_928_, v_cfg_919_, v_onErr_926_, v_logExceptions_921_, v_a_923_, v_a_924_);
}
else
{
uint8_t v_recover_931_; lean_object* v___x_932_; 
v_recover_931_ = lean_ctor_get_uint8(v_a_922_, sizeof(void*)*1);
v___x_932_ = lean_box(v_init_920_);
return l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27___redArg(v_eval_927_, v___x_932_, v_cfg_919_, v_onErr_926_, v_recover_931_, v_a_923_, v_a_924_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabImpossibleConfig___redArg___boxed(lean_object* v_cfg_935_, lean_object* v_init_936_, lean_object* v_logExceptions_937_, lean_object* v_a_938_, lean_object* v_a_939_, lean_object* v_a_940_, lean_object* v_a_941_){
_start:
{
uint8_t v_init_boxed_942_; uint8_t v_logExceptions_boxed_943_; lean_object* v_res_944_; 
v_init_boxed_942_ = lean_unbox(v_init_936_);
v_logExceptions_boxed_943_ = lean_unbox(v_logExceptions_937_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabImpossibleConfig___redArg(v_cfg_935_, v_init_boxed_942_, v_logExceptions_boxed_943_, v_a_938_, v_a_939_, v_a_940_);
v_res_944_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_944_, 0, _res.v0);
}
lean_dec(v_a_940_);
lean_dec_ref(v_a_939_);
lean_dec_ref(v_a_938_);
return v_res_944_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabImpossibleConfig(lean_object* v_cfg_945_, uint8_t v_init_946_, uint8_t v_logExceptions_947_, lean_object* v_a_948_, lean_object* v_a_949_, lean_object* v_a_950_, lean_object* v_a_951_, lean_object* v_a_952_, lean_object* v_a_953_, lean_object* v_a_954_, lean_object* v_a_955_){
_start:
{
return l_Lean_Elab_Tactic_elabImpossibleConfig___redArg(v_cfg_945_, v_init_946_, v_logExceptions_947_, v_a_948_, v_a_954_, v_a_955_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabImpossibleConfig___boxed(lean_object* v_cfg_959_, lean_object* v_init_960_, lean_object* v_logExceptions_961_, lean_object* v_a_962_, lean_object* v_a_963_, lean_object* v_a_964_, lean_object* v_a_965_, lean_object* v_a_966_, lean_object* v_a_967_, lean_object* v_a_968_, lean_object* v_a_969_, lean_object* v_a_970_){
_start:
{
uint8_t v_init_boxed_971_; uint8_t v_logExceptions_boxed_972_; lean_object* v_res_973_; 
v_init_boxed_971_ = lean_unbox(v_init_960_);
v_logExceptions_boxed_972_ = lean_unbox(v_logExceptions_961_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabImpossibleConfig(v_cfg_959_, v_init_boxed_971_, v_logExceptions_boxed_972_, v_a_962_, v_a_963_, v_a_964_, v_a_965_, v_a_966_, v_a_967_, v_a_968_, v_a_969_);
v_res_973_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_973_, 0, _res.v0);
}
lean_dec(v_a_969_);
lean_dec_ref(v_a_968_);
lean_dec(v_a_967_);
lean_dec_ref(v_a_966_);
lean_dec(v_a_965_);
lean_dec_ref(v_a_964_);
lean_dec(v_a_963_);
lean_dec_ref(v_a_962_);
return v_res_973_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_evalImpossible_spec__0___redArg(lean_object* v_e_974_, lean_object* v___y_975_){
_start:
{
uint8_t v___x_977_; 
v___x_977_ = l_Lean_Expr_hasMVar(v_e_974_);
if (v___x_977_ == 0)
{
uint8_t v_tag_978_; 
v_tag_978_ = 0;
struct lean_results_1 _res = {v_e_974_, v_tag_978_};
return _res;
}
else
{
lean_object* v___x_979_; lean_object* v_mctx_980_; lean_object* v___x_981_; lean_object* v_fst_982_; lean_object* v_snd_983_; lean_object* v___x_984_; lean_object* v_cache_985_; lean_object* v_zetaDeltaFVarIds_986_; lean_object* v_postponed_987_; lean_object* v_diag_988_; lean_object* v___x_990_; uint8_t v_isShared_991_; uint8_t v_isSharedCheck_997_; 
v___x_979_ = lean_st_ref_get(v___y_975_);
v_mctx_980_ = lean_ctor_get(v___x_979_, 0);
lean_inc_ref(v_mctx_980_);
lean_dec(v___x_979_);
v___x_981_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_974_, v_mctx_980_);
v_fst_982_ = lean_ctor_get(v___x_981_, 0);
lean_inc(v_fst_982_);
v_snd_983_ = lean_ctor_get(v___x_981_, 1);
lean_inc(v_snd_983_);
lean_dec_ref(v___x_981_);
v___x_984_ = lean_st_ref_take(v___y_975_);
v_cache_985_ = lean_ctor_get(v___x_984_, 1);
v_zetaDeltaFVarIds_986_ = lean_ctor_get(v___x_984_, 2);
v_postponed_987_ = lean_ctor_get(v___x_984_, 3);
v_diag_988_ = lean_ctor_get(v___x_984_, 4);
v_isSharedCheck_997_ = !lean_is_exclusive(v___x_984_);
if (v_isSharedCheck_997_ == 0)
{
lean_object* v_unused_998_; 
v_unused_998_ = lean_ctor_get(v___x_984_, 0);
lean_dec(v_unused_998_);
v___x_990_ = v___x_984_;
v_isShared_991_ = v_isSharedCheck_997_;
goto v_resetjp_989_;
}
else
{
lean_inc(v_diag_988_);
lean_inc(v_postponed_987_);
lean_inc(v_zetaDeltaFVarIds_986_);
lean_inc(v_cache_985_);
lean_dec(v___x_984_);
v___x_990_ = lean_box(0);
v_isShared_991_ = v_isSharedCheck_997_;
goto v_resetjp_989_;
}
v_resetjp_989_:
{
lean_object* v___x_993_; 
if (v_isShared_991_ == 0)
{
lean_ctor_set(v___x_990_, 0, v_snd_983_);
v___x_993_ = v___x_990_;
goto v_reusejp_992_;
}
else
{
lean_object* v_reuseFailAlloc_996_; 
v_reuseFailAlloc_996_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_996_, 0, v_snd_983_);
lean_ctor_set(v_reuseFailAlloc_996_, 1, v_cache_985_);
lean_ctor_set(v_reuseFailAlloc_996_, 2, v_zetaDeltaFVarIds_986_);
lean_ctor_set(v_reuseFailAlloc_996_, 3, v_postponed_987_);
lean_ctor_set(v_reuseFailAlloc_996_, 4, v_diag_988_);
v___x_993_ = v_reuseFailAlloc_996_;
goto v_reusejp_992_;
}
v_reusejp_992_:
{
lean_object* v___x_994_; uint8_t v_tag_995_; 
v___x_994_ = lean_st_ref_put(v___y_975_, v___x_993_);
v_tag_995_ = 0;
struct lean_results_1 _res = {v_fst_982_, v_tag_995_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_evalImpossible_spec__0___redArg___boxed(lean_object* v_e_999_, lean_object* v___y_1000_, lean_object* v___y_1001_){
_start:
{
lean_object* v_res_1002_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_evalImpossible_spec__0___redArg(v_e_999_, v___y_1000_);
v_res_1002_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1002_, 0, _res.v0);
}
lean_dec(v___y_1000_);
return v_res_1002_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_evalImpossible_spec__0(lean_object* v_e_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_evalImpossible_spec__0___redArg(v_e_1003_, v___y_1009_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_evalImpossible_spec__0___boxed(lean_object* v_e_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_){
_start:
{
lean_object* v_res_1025_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_evalImpossible_spec__0(v_e_1015_, v___y_1016_, v___y_1017_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_, v___y_1022_, v___y_1023_);
v_res_1025_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1025_, 0, _res.v0);
}
lean_dec(v___y_1023_);
lean_dec_ref(v___y_1022_);
lean_dec(v___y_1021_);
lean_dec_ref(v___y_1020_);
lean_dec(v___y_1019_);
lean_dec_ref(v___y_1018_);
lean_dec(v___y_1017_);
lean_dec_ref(v___y_1016_);
return v_res_1025_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_evalImpossible_spec__1___redArg___lam__0(lean_object* v_x_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_){
_start:
{
lean_object* v___x_1036_; 
lean_inc(v___y_1030_);
lean_inc_ref(v___y_1029_);
lean_inc(v___y_1028_);
lean_inc_ref(v___y_1027_);
v___x_1036_ = lean_apply_9(v_x_1026_, v___y_1027_, v___y_1028_, v___y_1029_, v___y_1030_, v___y_1031_, v___y_1032_, v___y_1033_, v___y_1034_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1036_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1036_);
lean_dec_ref(v___x_1036_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_evalImpossible_spec__1___redArg___lam__0___boxed(lean_object* v_x_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_){
_start:
{
lean_object* v_res_1047_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_evalImpossible_spec__1___redArg___lam__0(v_x_1037_, v___y_1038_, v___y_1039_, v___y_1040_, v___y_1041_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_);
v_res_1047_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1047_, 0, _res.v0);
}
lean_dec(v___y_1041_);
lean_dec_ref(v___y_1040_);
lean_dec(v___y_1039_);
lean_dec_ref(v___y_1038_);
return v_res_1047_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_evalImpossible_spec__1___redArg(lean_object* v_mvarId_1048_, lean_object* v_x_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_){
_start:
{
lean_object* v___f_1059_; lean_object* v___y_1060_; uint8_t v___y_1061_; 
lean_inc(v___y_1053_);
lean_inc_ref(v___y_1052_);
lean_inc(v___y_1051_);
lean_inc_ref(v___y_1050_);
v___f_1059_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_evalImpossible_spec__1___redArg___lam__0___boxed), 10, 5);
lean_closure_set(v___f_1059_, 0, v_x_1049_);
lean_closure_set(v___f_1059_, 1, v___y_1050_);
lean_closure_set(v___f_1059_, 2, v___y_1051_);
lean_closure_set(v___f_1059_, 3, v___y_1052_);
lean_closure_set(v___f_1059_, 4, v___y_1053_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1048_, v___f_1059_, v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_);
v___y_1060_ = _res.v0;
v___y_1061_ = _res.v1;
}
if (v___y_1061_ == 0)
{
struct lean_results_1 _res = {v___y_1060_, v___y_1061_};
return _res;
}
else
{
uint8_t v_tag_1062_; 
v_tag_1062_ = 1;
struct lean_results_1 _res = {v___y_1060_, v_tag_1062_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_evalImpossible_spec__1___redArg___boxed(lean_object* v_mvarId_1063_, lean_object* v_x_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_){
_start:
{
lean_object* v_res_1074_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_evalImpossible_spec__1___redArg(v_mvarId_1063_, v_x_1064_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_, v___y_1069_, v___y_1070_, v___y_1071_, v___y_1072_);
v_res_1074_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1074_, 0, _res.v0);
}
lean_dec(v___y_1072_);
lean_dec_ref(v___y_1071_);
lean_dec(v___y_1070_);
lean_dec_ref(v___y_1069_);
lean_dec(v___y_1068_);
lean_dec_ref(v___y_1067_);
lean_dec(v___y_1066_);
lean_dec_ref(v___y_1065_);
return v_res_1074_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_evalImpossible_spec__1(lean_object* v_00_u03b1_1075_, lean_object* v_mvarId_1076_, lean_object* v_x_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_evalImpossible_spec__1___redArg(v_mvarId_1076_, v_x_1077_, v___y_1078_, v___y_1079_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_, v___y_1085_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_evalImpossible_spec__1___boxed(lean_object* v_00_u03b1_1089_, lean_object* v_mvarId_1090_, lean_object* v_x_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_){
_start:
{
lean_object* v_res_1101_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_evalImpossible_spec__1(v_00_u03b1_1089_, v_mvarId_1090_, v_x_1091_, v___y_1092_, v___y_1093_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_, v___y_1098_, v___y_1099_);
v_res_1101_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1101_, 0, _res.v0);
}
lean_dec(v___y_1099_);
lean_dec_ref(v___y_1098_);
lean_dec(v___y_1097_);
lean_dec_ref(v___y_1096_);
lean_dec(v___y_1095_);
lean_dec_ref(v___y_1094_);
lean_dec(v___y_1093_);
lean_dec_ref(v___y_1092_);
return v_res_1101_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkAuxDeclName___at___00Lean_Elab_Tactic_evalImpossible_spec__3___redArg(lean_object* v_kind_1102_, lean_object* v___y_1103_){
_start:
{
lean_object* v___x_1105_; lean_object* v_auxDeclNGen_1106_; lean_object* v___x_1107_; lean_object* v_env_1108_; lean_object* v___x_1109_; lean_object* v_fst_1110_; lean_object* v_snd_1111_; lean_object* v___x_1112_; lean_object* v_env_1113_; lean_object* v_nextMacroScope_1114_; lean_object* v_ngen_1115_; lean_object* v_traceState_1116_; lean_object* v_cache_1117_; lean_object* v_recordedDeps_1118_; lean_object* v_messages_1119_; lean_object* v_infoState_1120_; lean_object* v_snapshotTasks_1121_; lean_object* v___x_1123_; uint8_t v_isShared_1124_; uint8_t v_isSharedCheck_1130_; 
v___x_1105_ = lean_st_ref_get(v___y_1103_);
v_auxDeclNGen_1106_ = lean_ctor_get(v___x_1105_, 3);
lean_inc_ref(v_auxDeclNGen_1106_);
lean_dec(v___x_1105_);
v___x_1107_ = lean_st_ref_get(v___y_1103_);
v_env_1108_ = lean_ctor_get(v___x_1107_, 0);
lean_inc_ref(v_env_1108_);
lean_dec(v___x_1107_);
v___x_1109_ = l_Lean_DeclNameGenerator_mkUniqueName(v_env_1108_, v_auxDeclNGen_1106_, v_kind_1102_);
v_fst_1110_ = lean_ctor_get(v___x_1109_, 0);
lean_inc(v_fst_1110_);
v_snd_1111_ = lean_ctor_get(v___x_1109_, 1);
lean_inc(v_snd_1111_);
lean_dec_ref(v___x_1109_);
v___x_1112_ = lean_st_ref_take(v___y_1103_);
v_env_1113_ = lean_ctor_get(v___x_1112_, 0);
v_nextMacroScope_1114_ = lean_ctor_get(v___x_1112_, 1);
v_ngen_1115_ = lean_ctor_get(v___x_1112_, 2);
v_traceState_1116_ = lean_ctor_get(v___x_1112_, 4);
v_cache_1117_ = lean_ctor_get(v___x_1112_, 5);
v_recordedDeps_1118_ = lean_ctor_get(v___x_1112_, 6);
v_messages_1119_ = lean_ctor_get(v___x_1112_, 7);
v_infoState_1120_ = lean_ctor_get(v___x_1112_, 8);
v_snapshotTasks_1121_ = lean_ctor_get(v___x_1112_, 9);
v_isSharedCheck_1130_ = !lean_is_exclusive(v___x_1112_);
if (v_isSharedCheck_1130_ == 0)
{
lean_object* v_unused_1131_; 
v_unused_1131_ = lean_ctor_get(v___x_1112_, 3);
lean_dec(v_unused_1131_);
v___x_1123_ = v___x_1112_;
v_isShared_1124_ = v_isSharedCheck_1130_;
goto v_resetjp_1122_;
}
else
{
lean_inc(v_snapshotTasks_1121_);
lean_inc(v_infoState_1120_);
lean_inc(v_messages_1119_);
lean_inc(v_recordedDeps_1118_);
lean_inc(v_cache_1117_);
lean_inc(v_traceState_1116_);
lean_inc(v_ngen_1115_);
lean_inc(v_nextMacroScope_1114_);
lean_inc(v_env_1113_);
lean_dec(v___x_1112_);
v___x_1123_ = lean_box(0);
v_isShared_1124_ = v_isSharedCheck_1130_;
goto v_resetjp_1122_;
}
v_resetjp_1122_:
{
lean_object* v___x_1126_; 
if (v_isShared_1124_ == 0)
{
lean_ctor_set(v___x_1123_, 3, v_snd_1111_);
v___x_1126_ = v___x_1123_;
goto v_reusejp_1125_;
}
else
{
lean_object* v_reuseFailAlloc_1129_; 
v_reuseFailAlloc_1129_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1129_, 0, v_env_1113_);
lean_ctor_set(v_reuseFailAlloc_1129_, 1, v_nextMacroScope_1114_);
lean_ctor_set(v_reuseFailAlloc_1129_, 2, v_ngen_1115_);
lean_ctor_set(v_reuseFailAlloc_1129_, 3, v_snd_1111_);
lean_ctor_set(v_reuseFailAlloc_1129_, 4, v_traceState_1116_);
lean_ctor_set(v_reuseFailAlloc_1129_, 5, v_cache_1117_);
lean_ctor_set(v_reuseFailAlloc_1129_, 6, v_recordedDeps_1118_);
lean_ctor_set(v_reuseFailAlloc_1129_, 7, v_messages_1119_);
lean_ctor_set(v_reuseFailAlloc_1129_, 8, v_infoState_1120_);
lean_ctor_set(v_reuseFailAlloc_1129_, 9, v_snapshotTasks_1121_);
v___x_1126_ = v_reuseFailAlloc_1129_;
goto v_reusejp_1125_;
}
v_reusejp_1125_:
{
lean_object* v___x_1127_; uint8_t v_tag_1128_; 
v___x_1127_ = lean_st_ref_put(v___y_1103_, v___x_1126_);
v_tag_1128_ = 0;
struct lean_results_1 _res = {v_fst_1110_, v_tag_1128_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkAuxDeclName___at___00Lean_Elab_Tactic_evalImpossible_spec__3___redArg___boxed(lean_object* v_kind_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_){
_start:
{
lean_object* v_res_1135_; 
{
struct lean_results_1 _res = l_Lean_mkAuxDeclName___at___00Lean_Elab_Tactic_evalImpossible_spec__3___redArg(v_kind_1132_, v___y_1133_);
v_res_1135_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1135_, 0, _res.v0);
}
lean_dec(v___y_1133_);
return v_res_1135_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkAuxDeclName___at___00Lean_Elab_Tactic_evalImpossible_spec__3(lean_object* v_kind_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_){
_start:
{
return l_Lean_mkAuxDeclName___at___00Lean_Elab_Tactic_evalImpossible_spec__3___redArg(v_kind_1136_, v___y_1144_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkAuxDeclName___at___00Lean_Elab_Tactic_evalImpossible_spec__3___boxed(lean_object* v_kind_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_){
_start:
{
lean_object* v_res_1158_; 
{
struct lean_results_1 _res = l_Lean_mkAuxDeclName___at___00Lean_Elab_Tactic_evalImpossible_spec__3(v_kind_1148_, v___y_1149_, v___y_1150_, v___y_1151_, v___y_1152_, v___y_1153_, v___y_1154_, v___y_1155_, v___y_1156_);
v_res_1158_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1158_, 0, _res.v0);
}
lean_dec(v___y_1156_);
lean_dec_ref(v___y_1155_);
lean_dec(v___y_1154_);
lean_dec_ref(v___y_1153_);
lean_dec(v___y_1152_);
lean_dec_ref(v___y_1151_);
lean_dec(v___y_1150_);
lean_dec_ref(v___y_1149_);
return v_res_1158_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_Tactic_evalImpossible_spec__4(lean_object* v_opts_1159_, lean_object* v_opt_1160_){
_start:
{
lean_object* v_name_1161_; lean_object* v_defValue_1162_; lean_object* v_map_1163_; lean_object* v___x_1164_; 
v_name_1161_ = lean_ctor_get(v_opt_1160_, 0);
v_defValue_1162_ = lean_ctor_get(v_opt_1160_, 1);
v_map_1163_ = lean_ctor_get(v_opts_1159_, 0);
v___x_1164_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1163_, v_name_1161_);
if (!lean_is_scalar(v___x_1164_))
{
lean_object* v_val_1165_; 
v_val_1165_ = lean_ctor_get(v___x_1164_, 0);
lean_inc(v_val_1165_);
lean_dec_ref_known(v___x_1164_, 1);
if (lean_obj_tag(v_val_1165_) == 3)
{
lean_object* v_v_1166_; 
v_v_1166_ = lean_ctor_get(v_val_1165_, 0);
lean_inc(v_v_1166_);
lean_dec_ref_known(v_val_1165_, 1);
return v_v_1166_;
}
else
{
lean_dec(v_val_1165_);
lean_inc(v_defValue_1162_);
return v_defValue_1162_;
}
}
else
{
lean_inc(v_defValue_1162_);
return v_defValue_1162_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_Tactic_evalImpossible_spec__4___boxed(lean_object* v_opts_1167_, lean_object* v_opt_1168_){
_start:
{
lean_object* v_res_1169_; 
v_res_1169_ = l_Lean_Option_get___at___00Lean_Elab_Tactic_evalImpossible_spec__4(v_opts_1167_, v_opt_1168_);
lean_dec_ref(v_opt_1168_);
lean_dec_ref(v_opts_1167_);
return v_res_1169_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalImpossible___lam__0(lean_object* v_a_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_){
_start:
{
lean_object* v___y_1180_; uint8_t v___y_1181_; 
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_a_1170_, v___y_1175_, v___y_1176_, v___y_1177_, v___y_1178_);
v___y_1180_ = _res.v0;
v___y_1181_ = _res.v1;
}
if (v___y_1181_ == 0)
{
return l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_evalImpossible_spec__0___redArg(v___y_1180_, v___y_1176_);
}
else
{
struct lean_results_1 _res = {v___y_1180_, v___y_1181_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalImpossible___lam__0___boxed(lean_object* v_a_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_){
_start:
{
lean_object* v_res_1194_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalImpossible___lam__0(v_a_1184_, v___y_1185_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_, v___y_1190_, v___y_1191_, v___y_1192_);
v_res_1194_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1194_, 0, _res.v0);
}
lean_dec(v___y_1192_);
lean_dec_ref(v___y_1191_);
lean_dec(v___y_1190_);
lean_dec_ref(v___y_1189_);
lean_dec(v___y_1188_);
lean_dec_ref(v___y_1187_);
lean_dec(v___y_1186_);
lean_dec_ref(v___y_1185_);
return v_res_1194_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalImpossible___lam__1(lean_object* v_a_1195_, lean_object* v_trees_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_){
_start:
{
lean_object* v___x_1206_; 
lean_inc(v___y_1204_);
lean_inc_ref(v___y_1203_);
lean_inc(v___y_1202_);
lean_inc_ref(v___y_1201_);
lean_inc(v___y_1200_);
lean_inc_ref(v___y_1199_);
lean_inc(v___y_1198_);
lean_inc_ref(v___y_1197_);
v___x_1206_ = lean_apply_9(v_a_1195_, v___y_1197_, v___y_1198_, v___y_1199_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_, lean_box(0));
if (lean_ptr_tag(v___x_1206_) == 0)
{
lean_object* v_a_1207_; lean_object* v___x_1208_; uint8_t v_tag_1209_; 
v_a_1207_ = lean_ctor_get(v___x_1206_, 0);
lean_inc(v_a_1207_);
lean_dec_ref_known(v___x_1206_, 1);
v___x_1208_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1208_, 0, v_a_1207_);
lean_ctor_set(v___x_1208_, 1, v_trees_1196_);
v_tag_1209_ = 0;
struct lean_results_1 _res = {v___x_1208_, v_tag_1209_};
return _res;
}
else
{
lean_object* v_a_1210_; uint8_t v_tag_1211_; 
lean_dec_ref(v_trees_1196_);
v_a_1210_ = lean_ctor_get(v___x_1206_, 0);
lean_inc(v_a_1210_);
lean_dec_ref_known(v___x_1206_, 1);
v_tag_1211_ = 1;
struct lean_results_1 _res = {v_a_1210_, v_tag_1211_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalImpossible___lam__1___boxed(lean_object* v_a_1212_, lean_object* v_trees_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_){
_start:
{
lean_object* v_res_1223_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalImpossible___lam__1(v_a_1212_, v_trees_1213_, v___y_1214_, v___y_1215_, v___y_1216_, v___y_1217_, v___y_1218_, v___y_1219_, v___y_1220_, v___y_1221_);
v_res_1223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1223_, 0, _res.v0);
}
lean_dec(v___y_1221_);
lean_dec_ref(v___y_1220_);
lean_dec(v___y_1219_);
lean_dec_ref(v___y_1218_);
lean_dec(v___y_1217_);
lean_dec_ref(v___y_1216_);
lean_dec(v___y_1215_);
lean_dec_ref(v___y_1214_);
return v_res_1223_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Tactic_evalImpossible_spec__5_spec__6(lean_object* v_o_1227_, lean_object* v_k_1228_, uint8_t v_v_1229_){
_start:
{
lean_object* v_map_1230_; uint8_t v_hasTrace_1231_; lean_object* v___x_1233_; uint8_t v_isShared_1234_; uint8_t v_isSharedCheck_1245_; 
v_map_1230_ = lean_ctor_get(v_o_1227_, 0);
v_hasTrace_1231_ = lean_ctor_get_uint8(v_o_1227_, sizeof(void*)*1);
v_isSharedCheck_1245_ = !lean_is_exclusive(v_o_1227_);
if (v_isSharedCheck_1245_ == 0)
{
v___x_1233_ = v_o_1227_;
v_isShared_1234_ = v_isSharedCheck_1245_;
goto v_resetjp_1232_;
}
else
{
lean_inc(v_map_1230_);
lean_dec(v_o_1227_);
v___x_1233_ = lean_box(0);
v_isShared_1234_ = v_isSharedCheck_1245_;
goto v_resetjp_1232_;
}
v_resetjp_1232_:
{
lean_object* v___x_1235_; lean_object* v___x_1236_; 
v___x_1235_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1235_, 0, v_v_1229_);
lean_inc(v_k_1228_);
v___x_1236_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_1228_, v___x_1235_, v_map_1230_);
if (v_hasTrace_1231_ == 0)
{
lean_object* v___x_1237_; uint8_t v___x_1238_; lean_object* v___x_1240_; 
v___x_1237_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Tactic_evalImpossible_spec__5_spec__6___closed__1));
v___x_1238_ = l_Lean_Name_isPrefixOf(v___x_1237_, v_k_1228_);
lean_dec(v_k_1228_);
if (v_isShared_1234_ == 0)
{
lean_ctor_set(v___x_1233_, 0, v___x_1236_);
v___x_1240_ = v___x_1233_;
goto v_reusejp_1239_;
}
else
{
lean_object* v_reuseFailAlloc_1241_; 
v_reuseFailAlloc_1241_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1241_, 0, v___x_1236_);
v___x_1240_ = v_reuseFailAlloc_1241_;
goto v_reusejp_1239_;
}
v_reusejp_1239_:
{
lean_ctor_set_uint8(v___x_1240_, sizeof(void*)*1, v___x_1238_);
return v___x_1240_;
}
}
else
{
lean_object* v___x_1243_; 
lean_dec(v_k_1228_);
if (v_isShared_1234_ == 0)
{
lean_ctor_set(v___x_1233_, 0, v___x_1236_);
v___x_1243_ = v___x_1233_;
goto v_reusejp_1242_;
}
else
{
lean_object* v_reuseFailAlloc_1244_; 
v_reuseFailAlloc_1244_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1244_, 0, v___x_1236_);
lean_ctor_set_uint8(v_reuseFailAlloc_1244_, sizeof(void*)*1, v_hasTrace_1231_);
v___x_1243_ = v_reuseFailAlloc_1244_;
goto v_reusejp_1242_;
}
v_reusejp_1242_:
{
return v___x_1243_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Tactic_evalImpossible_spec__5_spec__6___boxed(lean_object* v_o_1246_, lean_object* v_k_1247_, lean_object* v_v_1248_){
_start:
{
uint8_t v_v_boxed_1249_; lean_object* v_res_1250_; 
v_v_boxed_1249_ = lean_unbox(v_v_1248_);
v_res_1250_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Tactic_evalImpossible_spec__5_spec__6(v_o_1246_, v_k_1247_, v_v_boxed_1249_);
return v_res_1250_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Elab_Tactic_evalImpossible_spec__5(lean_object* v_opts_1251_, lean_object* v_opt_1252_, uint8_t v_val_1253_){
_start:
{
lean_object* v_name_1254_; lean_object* v___x_1255_; 
v_name_1254_ = lean_ctor_get(v_opt_1252_, 0);
lean_inc(v_name_1254_);
lean_dec_ref(v_opt_1252_);
v___x_1255_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Tactic_evalImpossible_spec__5_spec__6(v_opts_1251_, v_name_1254_, v_val_1253_);
return v___x_1255_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Elab_Tactic_evalImpossible_spec__5___boxed(lean_object* v_opts_1256_, lean_object* v_opt_1257_, lean_object* v_val_1258_){
_start:
{
uint8_t v_val_boxed_1259_; lean_object* v_res_1260_; 
v_val_boxed_1259_ = lean_unbox(v_val_1258_);
v_res_1260_ = l_Lean_Option_set___at___00Lean_Elab_Tactic_evalImpossible_spec__5(v_opts_1256_, v_opt_1257_, v_val_boxed_1259_);
return v_res_1260_;
}
}
static lean_object* _init_l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; 
v___x_1261_ = lean_unsigned_to_nat(32u);
v___x_1262_ = lean_mk_empty_array_with_capacity(v___x_1261_);
v___x_1263_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1263_, 0, v___x_1262_);
return v___x_1263_;
}
}
static lean_object* _init_l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2_spec__2___redArg___closed__1(void){
_start:
{
size_t v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; 
v___x_1264_ = ((size_t)5ULL);
v___x_1265_ = lean_unsigned_to_nat(0u);
v___x_1266_ = lean_unsigned_to_nat(32u);
v___x_1267_ = lean_mk_empty_array_with_capacity(v___x_1266_);
v___x_1268_ = lean_obj_once(&l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2_spec__2___redArg___closed__0, &l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2_spec__2___redArg___closed__0_once, _init_l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2_spec__2___redArg___closed__0);
v___x_1269_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1269_, 0, v___x_1268_);
lean_ctor_set(v___x_1269_, 1, v___x_1267_);
lean_ctor_set(v___x_1269_, 2, v___x_1265_);
lean_ctor_set(v___x_1269_, 3, v___x_1265_);
lean_ctor_set_usize(v___x_1269_, 4, v___x_1264_);
return v___x_1269_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2_spec__2___redArg(lean_object* v___y_1270_){
_start:
{
lean_object* v___x_1272_; lean_object* v_infoState_1273_; lean_object* v_trees_1274_; lean_object* v___x_1275_; lean_object* v_infoState_1276_; lean_object* v_env_1277_; lean_object* v_nextMacroScope_1278_; lean_object* v_ngen_1279_; lean_object* v_auxDeclNGen_1280_; lean_object* v_traceState_1281_; lean_object* v_cache_1282_; lean_object* v_recordedDeps_1283_; lean_object* v_messages_1284_; lean_object* v_snapshotTasks_1285_; lean_object* v___x_1287_; uint8_t v_isShared_1288_; uint8_t v_isSharedCheck_1306_; 
v___x_1272_ = lean_st_ref_get(v___y_1270_);
v_infoState_1273_ = lean_ctor_get(v___x_1272_, 8);
lean_inc_ref(v_infoState_1273_);
lean_dec(v___x_1272_);
v_trees_1274_ = lean_ctor_get(v_infoState_1273_, 2);
lean_inc_ref(v_trees_1274_);
lean_dec_ref(v_infoState_1273_);
v___x_1275_ = lean_st_ref_take(v___y_1270_);
v_infoState_1276_ = lean_ctor_get(v___x_1275_, 8);
v_env_1277_ = lean_ctor_get(v___x_1275_, 0);
v_nextMacroScope_1278_ = lean_ctor_get(v___x_1275_, 1);
v_ngen_1279_ = lean_ctor_get(v___x_1275_, 2);
v_auxDeclNGen_1280_ = lean_ctor_get(v___x_1275_, 3);
v_traceState_1281_ = lean_ctor_get(v___x_1275_, 4);
v_cache_1282_ = lean_ctor_get(v___x_1275_, 5);
v_recordedDeps_1283_ = lean_ctor_get(v___x_1275_, 6);
v_messages_1284_ = lean_ctor_get(v___x_1275_, 7);
v_snapshotTasks_1285_ = lean_ctor_get(v___x_1275_, 9);
v_isSharedCheck_1306_ = !lean_is_exclusive(v___x_1275_);
if (v_isSharedCheck_1306_ == 0)
{
v___x_1287_ = v___x_1275_;
v_isShared_1288_ = v_isSharedCheck_1306_;
goto v_resetjp_1286_;
}
else
{
lean_inc(v_snapshotTasks_1285_);
lean_inc(v_infoState_1276_);
lean_inc(v_messages_1284_);
lean_inc(v_recordedDeps_1283_);
lean_inc(v_cache_1282_);
lean_inc(v_traceState_1281_);
lean_inc(v_auxDeclNGen_1280_);
lean_inc(v_ngen_1279_);
lean_inc(v_nextMacroScope_1278_);
lean_inc(v_env_1277_);
lean_dec(v___x_1275_);
v___x_1287_ = lean_box(0);
v_isShared_1288_ = v_isSharedCheck_1306_;
goto v_resetjp_1286_;
}
v_resetjp_1286_:
{
uint8_t v_enabled_1289_; lean_object* v_assignment_1290_; lean_object* v_lazyAssignment_1291_; lean_object* v___x_1293_; uint8_t v_isShared_1294_; uint8_t v_isSharedCheck_1304_; 
v_enabled_1289_ = lean_ctor_get_uint8(v_infoState_1276_, sizeof(void*)*3);
v_assignment_1290_ = lean_ctor_get(v_infoState_1276_, 0);
v_lazyAssignment_1291_ = lean_ctor_get(v_infoState_1276_, 1);
v_isSharedCheck_1304_ = !lean_is_exclusive(v_infoState_1276_);
if (v_isSharedCheck_1304_ == 0)
{
lean_object* v_unused_1305_; 
v_unused_1305_ = lean_ctor_get(v_infoState_1276_, 2);
lean_dec(v_unused_1305_);
v___x_1293_ = v_infoState_1276_;
v_isShared_1294_ = v_isSharedCheck_1304_;
goto v_resetjp_1292_;
}
else
{
lean_inc(v_lazyAssignment_1291_);
lean_inc(v_assignment_1290_);
lean_dec(v_infoState_1276_);
v___x_1293_ = lean_box(0);
v_isShared_1294_ = v_isSharedCheck_1304_;
goto v_resetjp_1292_;
}
v_resetjp_1292_:
{
lean_object* v___x_1295_; lean_object* v___x_1297_; 
v___x_1295_ = lean_obj_once(&l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2_spec__2___redArg___closed__1, &l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2_spec__2___redArg___closed__1_once, _init_l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2_spec__2___redArg___closed__1);
if (v_isShared_1294_ == 0)
{
lean_ctor_set(v___x_1293_, 2, v___x_1295_);
v___x_1297_ = v___x_1293_;
goto v_reusejp_1296_;
}
else
{
lean_object* v_reuseFailAlloc_1303_; 
v_reuseFailAlloc_1303_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1303_, 0, v_assignment_1290_);
lean_ctor_set(v_reuseFailAlloc_1303_, 1, v_lazyAssignment_1291_);
lean_ctor_set(v_reuseFailAlloc_1303_, 2, v___x_1295_);
lean_ctor_set_uint8(v_reuseFailAlloc_1303_, sizeof(void*)*3, v_enabled_1289_);
v___x_1297_ = v_reuseFailAlloc_1303_;
goto v_reusejp_1296_;
}
v_reusejp_1296_:
{
lean_object* v___x_1299_; 
if (v_isShared_1288_ == 0)
{
lean_ctor_set(v___x_1287_, 8, v___x_1297_);
v___x_1299_ = v___x_1287_;
goto v_reusejp_1298_;
}
else
{
lean_object* v_reuseFailAlloc_1302_; 
v_reuseFailAlloc_1302_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1302_, 0, v_env_1277_);
lean_ctor_set(v_reuseFailAlloc_1302_, 1, v_nextMacroScope_1278_);
lean_ctor_set(v_reuseFailAlloc_1302_, 2, v_ngen_1279_);
lean_ctor_set(v_reuseFailAlloc_1302_, 3, v_auxDeclNGen_1280_);
lean_ctor_set(v_reuseFailAlloc_1302_, 4, v_traceState_1281_);
lean_ctor_set(v_reuseFailAlloc_1302_, 5, v_cache_1282_);
lean_ctor_set(v_reuseFailAlloc_1302_, 6, v_recordedDeps_1283_);
lean_ctor_set(v_reuseFailAlloc_1302_, 7, v_messages_1284_);
lean_ctor_set(v_reuseFailAlloc_1302_, 8, v___x_1297_);
lean_ctor_set(v_reuseFailAlloc_1302_, 9, v_snapshotTasks_1285_);
v___x_1299_ = v_reuseFailAlloc_1302_;
goto v_reusejp_1298_;
}
v_reusejp_1298_:
{
lean_object* v___x_1300_; uint8_t v_tag_1301_; 
v___x_1300_ = lean_st_ref_put(v___y_1270_, v___x_1299_);
v_tag_1301_ = 0;
struct lean_results_1 _res = {v_trees_1274_, v_tag_1301_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2_spec__2___redArg___boxed(lean_object* v___y_1307_, lean_object* v___y_1308_){
_start:
{
lean_object* v_res_1309_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2_spec__2___redArg(v___y_1307_);
v_res_1309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1309_, 0, _res.v0);
}
lean_dec(v___y_1307_);
return v_res_1309_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2___redArg___lam__0(lean_object* v___y_1310_, lean_object* v_mkInfoTree_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v_a_1319_, lean_object* v_a_x3f_1320_){
_start:
{
lean_object* v___x_1322_; lean_object* v_infoState_1323_; lean_object* v_trees_1324_; lean_object* v___x_1325_; 
v___x_1322_ = lean_st_ref_get(v___y_1310_);
v_infoState_1323_ = lean_ctor_get(v___x_1322_, 8);
lean_inc_ref(v_infoState_1323_);
lean_dec(v___x_1322_);
v_trees_1324_ = lean_ctor_get(v_infoState_1323_, 2);
lean_inc_ref(v_trees_1324_);
lean_dec_ref(v_infoState_1323_);
lean_inc(v___y_1310_);
lean_inc_ref(v___y_1318_);
lean_inc(v___y_1317_);
lean_inc_ref(v___y_1316_);
lean_inc(v___y_1315_);
lean_inc_ref(v___y_1314_);
lean_inc(v___y_1313_);
lean_inc_ref(v___y_1312_);
v___x_1325_ = lean_apply_10(v_mkInfoTree_1311_, v_trees_1324_, v___y_1312_, v___y_1313_, v___y_1314_, v___y_1315_, v___y_1316_, v___y_1317_, v___y_1318_, v___y_1310_, lean_box(0));
if (lean_ptr_tag(v___x_1325_) == 0)
{
lean_object* v_a_1326_; lean_object* v___x_1327_; lean_object* v_infoState_1328_; lean_object* v_env_1329_; lean_object* v_nextMacroScope_1330_; lean_object* v_ngen_1331_; lean_object* v_auxDeclNGen_1332_; lean_object* v_traceState_1333_; lean_object* v_cache_1334_; lean_object* v_recordedDeps_1335_; lean_object* v_messages_1336_; lean_object* v_snapshotTasks_1337_; lean_object* v___x_1339_; uint8_t v_isShared_1340_; uint8_t v_isSharedCheck_1359_; 
v_a_1326_ = lean_ctor_get(v___x_1325_, 0);
lean_inc(v_a_1326_);
lean_dec_ref_known(v___x_1325_, 1);
v___x_1327_ = lean_st_ref_take(v___y_1310_);
v_infoState_1328_ = lean_ctor_get(v___x_1327_, 8);
v_env_1329_ = lean_ctor_get(v___x_1327_, 0);
v_nextMacroScope_1330_ = lean_ctor_get(v___x_1327_, 1);
v_ngen_1331_ = lean_ctor_get(v___x_1327_, 2);
v_auxDeclNGen_1332_ = lean_ctor_get(v___x_1327_, 3);
v_traceState_1333_ = lean_ctor_get(v___x_1327_, 4);
v_cache_1334_ = lean_ctor_get(v___x_1327_, 5);
v_recordedDeps_1335_ = lean_ctor_get(v___x_1327_, 6);
v_messages_1336_ = lean_ctor_get(v___x_1327_, 7);
v_snapshotTasks_1337_ = lean_ctor_get(v___x_1327_, 9);
v_isSharedCheck_1359_ = !lean_is_exclusive(v___x_1327_);
if (v_isSharedCheck_1359_ == 0)
{
v___x_1339_ = v___x_1327_;
v_isShared_1340_ = v_isSharedCheck_1359_;
goto v_resetjp_1338_;
}
else
{
lean_inc(v_snapshotTasks_1337_);
lean_inc(v_infoState_1328_);
lean_inc(v_messages_1336_);
lean_inc(v_recordedDeps_1335_);
lean_inc(v_cache_1334_);
lean_inc(v_traceState_1333_);
lean_inc(v_auxDeclNGen_1332_);
lean_inc(v_ngen_1331_);
lean_inc(v_nextMacroScope_1330_);
lean_inc(v_env_1329_);
lean_dec(v___x_1327_);
v___x_1339_ = lean_box(0);
v_isShared_1340_ = v_isSharedCheck_1359_;
goto v_resetjp_1338_;
}
v_resetjp_1338_:
{
uint8_t v_enabled_1341_; lean_object* v_assignment_1342_; lean_object* v_lazyAssignment_1343_; lean_object* v___x_1345_; uint8_t v_isShared_1346_; uint8_t v_isSharedCheck_1357_; 
v_enabled_1341_ = lean_ctor_get_uint8(v_infoState_1328_, sizeof(void*)*3);
v_assignment_1342_ = lean_ctor_get(v_infoState_1328_, 0);
v_lazyAssignment_1343_ = lean_ctor_get(v_infoState_1328_, 1);
v_isSharedCheck_1357_ = !lean_is_exclusive(v_infoState_1328_);
if (v_isSharedCheck_1357_ == 0)
{
lean_object* v_unused_1358_; 
v_unused_1358_ = lean_ctor_get(v_infoState_1328_, 2);
lean_dec(v_unused_1358_);
v___x_1345_ = v_infoState_1328_;
v_isShared_1346_ = v_isSharedCheck_1357_;
goto v_resetjp_1344_;
}
else
{
lean_inc(v_lazyAssignment_1343_);
lean_inc(v_assignment_1342_);
lean_dec(v_infoState_1328_);
v___x_1345_ = lean_box(0);
v_isShared_1346_ = v_isSharedCheck_1357_;
goto v_resetjp_1344_;
}
v_resetjp_1344_:
{
lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1350_; 
v___x_1347_ = lean_box(0);
v___x_1348_ = l_Lean_PersistentArray_push___redArg(v_a_1319_, v_a_1326_);
if (v_isShared_1346_ == 0)
{
lean_ctor_set(v___x_1345_, 2, v___x_1348_);
v___x_1350_ = v___x_1345_;
goto v_reusejp_1349_;
}
else
{
lean_object* v_reuseFailAlloc_1356_; 
v_reuseFailAlloc_1356_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1356_, 0, v_assignment_1342_);
lean_ctor_set(v_reuseFailAlloc_1356_, 1, v_lazyAssignment_1343_);
lean_ctor_set(v_reuseFailAlloc_1356_, 2, v___x_1348_);
lean_ctor_set_uint8(v_reuseFailAlloc_1356_, sizeof(void*)*3, v_enabled_1341_);
v___x_1350_ = v_reuseFailAlloc_1356_;
goto v_reusejp_1349_;
}
v_reusejp_1349_:
{
lean_object* v___x_1352_; 
if (v_isShared_1340_ == 0)
{
lean_ctor_set(v___x_1339_, 8, v___x_1350_);
v___x_1352_ = v___x_1339_;
goto v_reusejp_1351_;
}
else
{
lean_object* v_reuseFailAlloc_1355_; 
v_reuseFailAlloc_1355_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1355_, 0, v_env_1329_);
lean_ctor_set(v_reuseFailAlloc_1355_, 1, v_nextMacroScope_1330_);
lean_ctor_set(v_reuseFailAlloc_1355_, 2, v_ngen_1331_);
lean_ctor_set(v_reuseFailAlloc_1355_, 3, v_auxDeclNGen_1332_);
lean_ctor_set(v_reuseFailAlloc_1355_, 4, v_traceState_1333_);
lean_ctor_set(v_reuseFailAlloc_1355_, 5, v_cache_1334_);
lean_ctor_set(v_reuseFailAlloc_1355_, 6, v_recordedDeps_1335_);
lean_ctor_set(v_reuseFailAlloc_1355_, 7, v_messages_1336_);
lean_ctor_set(v_reuseFailAlloc_1355_, 8, v___x_1350_);
lean_ctor_set(v_reuseFailAlloc_1355_, 9, v_snapshotTasks_1337_);
v___x_1352_ = v_reuseFailAlloc_1355_;
goto v_reusejp_1351_;
}
v_reusejp_1351_:
{
lean_object* v___x_1353_; uint8_t v_tag_1354_; 
v___x_1353_ = lean_st_ref_put(v___y_1310_, v___x_1352_);
v_tag_1354_ = 0;
struct lean_results_1 _res = {v___x_1347_, v_tag_1354_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_1360_; uint8_t v_tag_1361_; 
lean_dec_ref(v_a_1319_);
v_a_1360_ = lean_ctor_get(v___x_1325_, 0);
lean_inc(v_a_1360_);
lean_dec_ref_known(v___x_1325_, 1);
v_tag_1361_ = 1;
struct lean_results_1 _res = {v_a_1360_, v_tag_1361_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2___redArg___lam__0___boxed(lean_object* v___y_1362_, lean_object* v_mkInfoTree_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_, lean_object* v_a_1371_, lean_object* v_a_x3f_1372_, lean_object* v___y_1373_){
_start:
{
lean_object* v_res_1374_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2___redArg___lam__0(v___y_1362_, v_mkInfoTree_1363_, v___y_1364_, v___y_1365_, v___y_1366_, v___y_1367_, v___y_1368_, v___y_1369_, v___y_1370_, v_a_1371_, v_a_x3f_1372_);
v_res_1374_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1374_, 0, _res.v0);
}
lean_dec(v_a_x3f_1372_);
lean_dec_ref(v___y_1370_);
lean_dec(v___y_1369_);
lean_dec_ref(v___y_1368_);
lean_dec(v___y_1367_);
lean_dec_ref(v___y_1366_);
lean_dec(v___y_1365_);
lean_dec_ref(v___y_1364_);
lean_dec(v___y_1362_);
return v_res_1374_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2___redArg(lean_object* v_x_1375_, lean_object* v_mkInfoTree_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_){
_start:
{
lean_object* v___x_1386_; lean_object* v_infoState_1387_; uint8_t v_enabled_1388_; 
v___x_1386_ = lean_st_ref_get(v___y_1384_);
v_infoState_1387_ = lean_ctor_get(v___x_1386_, 8);
lean_inc_ref(v_infoState_1387_);
lean_dec(v___x_1386_);
v_enabled_1388_ = lean_ctor_get_uint8(v_infoState_1387_, sizeof(void*)*3);
lean_dec_ref(v_infoState_1387_);
if (v_enabled_1388_ == 0)
{
lean_object* v___x_1389_; 
lean_dec_ref(v_mkInfoTree_1376_);
lean_inc(v___y_1384_);
lean_inc_ref(v___y_1383_);
lean_inc(v___y_1382_);
lean_inc_ref(v___y_1381_);
lean_inc(v___y_1380_);
lean_inc_ref(v___y_1379_);
lean_inc(v___y_1378_);
lean_inc_ref(v___y_1377_);
v___x_1389_ = lean_apply_9(v_x_1375_, v___y_1377_, v___y_1378_, v___y_1379_, v___y_1380_, v___y_1381_, v___y_1382_, v___y_1383_, v___y_1384_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1389_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1389_);
lean_dec_ref(v___x_1389_);
return _res;
}
else
{
lean_object* v___y_1390_; uint8_t v___y_1391_; lean_object* v_r_1392_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2_spec__2___redArg(v___y_1384_);
v___y_1390_ = _res.v0;
v___y_1391_ = _res.v1;
}
lean_inc(v___y_1384_);
lean_inc_ref(v___y_1383_);
lean_inc(v___y_1382_);
lean_inc_ref(v___y_1381_);
lean_inc(v___y_1380_);
lean_inc_ref(v___y_1379_);
lean_inc(v___y_1378_);
lean_inc_ref(v___y_1377_);
v_r_1392_ = lean_apply_9(v_x_1375_, v___y_1377_, v___y_1378_, v___y_1379_, v___y_1380_, v___y_1381_, v___y_1382_, v___y_1383_, v___y_1384_, lean_box(0));
if (lean_ptr_tag(v_r_1392_) == 0)
{
lean_object* v_a_1393_; lean_object* v___x_1395_; uint8_t v_isShared_1396_; uint8_t v_isSharedCheck_1404_; 
v_a_1393_ = lean_ctor_get(v_r_1392_, 0);
v_isSharedCheck_1404_ = !lean_is_exclusive(v_r_1392_);
if (v_isSharedCheck_1404_ == 0)
{
v___x_1395_ = v_r_1392_;
v_isShared_1396_ = v_isSharedCheck_1404_;
goto v_resetjp_1394_;
}
else
{
lean_inc(v_a_1393_);
lean_dec(v_r_1392_);
v___x_1395_ = lean_box(0);
v_isShared_1396_ = v_isSharedCheck_1404_;
goto v_resetjp_1394_;
}
v_resetjp_1394_:
{
lean_object* v___x_1398_; 
lean_inc(v_a_1393_);
if (v_isShared_1396_ == 0)
{
lean_ctor_set_tag(v___x_1395_, 1);
v___x_1398_ = v___x_1395_;
goto v_reusejp_1397_;
}
else
{
lean_object* v_reuseFailAlloc_1403_; 
v_reuseFailAlloc_1403_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1403_, 0, v_a_1393_);
v___x_1398_ = v_reuseFailAlloc_1403_;
goto v_reusejp_1397_;
}
v_reusejp_1397_:
{
lean_object* v___y_1399_; uint8_t v___y_1400_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2___redArg___lam__0(v___y_1384_, v_mkInfoTree_1376_, v___y_1377_, v___y_1378_, v___y_1379_, v___y_1380_, v___y_1381_, v___y_1382_, v___y_1383_, v___y_1390_, v___x_1398_);
v___y_1399_ = _res.v0;
v___y_1400_ = _res.v1;
}
lean_dec_ref(v___x_1398_);
if (v___y_1400_ == 0)
{
uint8_t v_tag_1401_; 
lean_dec(v___y_1399_);
v_tag_1401_ = 0;
struct lean_results_1 _res = {v_a_1393_, v_tag_1401_};
return _res;
}
else
{
uint8_t v_tag_1402_; 
lean_dec(v_a_1393_);
v_tag_1402_ = 1;
struct lean_results_1 _res = {v___y_1399_, v_tag_1402_};
return _res;
}
}
}
}
else
{
lean_object* v_a_1405_; lean_object* v___x_1406_; lean_object* v___y_1407_; uint8_t v___y_1408_; 
v_a_1405_ = lean_ctor_get(v_r_1392_, 0);
lean_inc(v_a_1405_);
lean_dec_ref_known(v_r_1392_, 1);
v___x_1406_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2___redArg___lam__0(v___y_1384_, v_mkInfoTree_1376_, v___y_1377_, v___y_1378_, v___y_1379_, v___y_1380_, v___y_1381_, v___y_1382_, v___y_1383_, v___y_1390_, v___x_1406_);
v___y_1407_ = _res.v0;
v___y_1408_ = _res.v1;
}
if (v___y_1408_ == 0)
{
uint8_t v_tag_1409_; 
lean_dec(v___y_1407_);
v_tag_1409_ = 1;
struct lean_results_1 _res = {v_a_1405_, v_tag_1409_};
return _res;
}
else
{
uint8_t v_tag_1410_; 
lean_dec(v_a_1405_);
v_tag_1410_ = 1;
struct lean_results_1 _res = {v___y_1407_, v_tag_1410_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2___redArg___boxed(lean_object* v_x_1411_, lean_object* v_mkInfoTree_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_){
_start:
{
lean_object* v_res_1422_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2___redArg(v_x_1411_, v_mkInfoTree_1412_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_, v___y_1417_, v___y_1418_, v___y_1419_, v___y_1420_);
v_res_1422_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1422_, 0, _res.v0);
}
lean_dec(v___y_1420_);
lean_dec_ref(v___y_1419_);
lean_dec(v___y_1418_);
lean_dec_ref(v___y_1417_);
lean_dec(v___y_1416_);
lean_dec_ref(v___y_1415_);
lean_dec(v___y_1414_);
lean_dec_ref(v___y_1413_);
return v_res_1422_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_evalImpossible_spec__6_spec__8___redArg(lean_object* v_msg_1423_, lean_object* v___y_1424_, lean_object* v___y_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_){
_start:
{
lean_object* v_ref_1429_; lean_object* v___y_1430_; uint8_t v___y_1431_; lean_object* v___x_1432_; uint8_t v_tag_1433_; 
v_ref_1429_ = lean_ctor_get(v___y_1426_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr_spec__1_spec__1(v_msg_1423_, v___y_1424_, v___y_1425_, v___y_1426_, v___y_1427_);
v___y_1430_ = _res.v0;
v___y_1431_ = _res.v1;
}
lean_inc(v_ref_1429_);
v___x_1432_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1432_, 0, v_ref_1429_);
lean_ctor_set(v___x_1432_, 1, v___y_1430_);
v_tag_1433_ = 1;
struct lean_results_1 _res = {v___x_1432_, v_tag_1433_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_evalImpossible_spec__6_spec__8___redArg___boxed(lean_object* v_msg_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_, lean_object* v___y_1438_, lean_object* v___y_1439_){
_start:
{
lean_object* v_res_1440_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_evalImpossible_spec__6_spec__8___redArg(v_msg_1434_, v___y_1435_, v___y_1436_, v___y_1437_, v___y_1438_);
v_res_1440_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1440_, 0, _res.v0);
}
lean_dec(v___y_1438_);
lean_dec_ref(v___y_1437_);
lean_dec(v___y_1436_);
lean_dec_ref(v___y_1435_);
return v_res_1440_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_evalImpossible_spec__6___redArg(lean_object* v_ref_1441_, lean_object* v_msg_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_){
_start:
{
lean_object* v_toCold_1452_; lean_object* v_currRecDepth_1453_; lean_object* v_ref_1454_; uint16_t v_optionFlags_1455_; uint8_t v_suppressElabErrors_1456_; uint8_t v_checkDeprecated_1457_; uint8_t v_isRecordingDeps_1458_; lean_object* v_ref_1459_; lean_object* v___x_1460_; lean_object* v___y_1461_; uint8_t v___y_1462_; 
v_toCold_1452_ = lean_ctor_get(v___y_1449_, 0);
v_currRecDepth_1453_ = lean_ctor_get(v___y_1449_, 1);
v_ref_1454_ = lean_ctor_get(v___y_1449_, 2);
v_optionFlags_1455_ = lean_ctor_get_uint16(v___y_1449_, sizeof(void*)*3);
v_suppressElabErrors_1456_ = lean_ctor_get_uint8(v___y_1449_, sizeof(void*)*3 + 2);
v_checkDeprecated_1457_ = lean_ctor_get_uint8(v___y_1449_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1458_ = lean_ctor_get_uint8(v___y_1449_, sizeof(void*)*3 + 4);
v_ref_1459_ = l_Lean_replaceRef(v_ref_1441_, v_ref_1454_);
lean_inc(v_currRecDepth_1453_);
lean_inc_ref(v_toCold_1452_);
v___x_1460_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1460_, 0, v_toCold_1452_);
lean_ctor_set(v___x_1460_, 1, v_currRecDepth_1453_);
lean_ctor_set(v___x_1460_, 2, v_ref_1459_);
lean_ctor_set_uint16(v___x_1460_, sizeof(void*)*3, v_optionFlags_1455_);
lean_ctor_set_uint8(v___x_1460_, sizeof(void*)*3 + 2, v_suppressElabErrors_1456_);
lean_ctor_set_uint8(v___x_1460_, sizeof(void*)*3 + 3, v_checkDeprecated_1457_);
lean_ctor_set_uint8(v___x_1460_, sizeof(void*)*3 + 4, v_isRecordingDeps_1458_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_evalImpossible_spec__6_spec__8___redArg(v_msg_1442_, v___y_1447_, v___y_1448_, v___x_1460_, v___y_1450_);
v___y_1461_ = _res.v0;
v___y_1462_ = _res.v1;
}
lean_dec_ref_known(v___x_1460_, 3);
struct lean_results_1 _res = {v___y_1461_, v___y_1462_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_evalImpossible_spec__6___redArg___boxed(lean_object* v_ref_1463_, lean_object* v_msg_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_){
_start:
{
lean_object* v_res_1474_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_evalImpossible_spec__6___redArg(v_ref_1463_, v_msg_1464_, v___y_1465_, v___y_1466_, v___y_1467_, v___y_1468_, v___y_1469_, v___y_1470_, v___y_1471_, v___y_1472_);
v_res_1474_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1474_, 0, _res.v0);
}
lean_dec(v___y_1472_);
lean_dec_ref(v___y_1471_);
lean_dec(v___y_1470_);
lean_dec_ref(v___y_1469_);
lean_dec(v___y_1468_);
lean_dec_ref(v___y_1467_);
lean_dec(v___y_1466_);
lean_dec_ref(v___y_1465_);
lean_dec(v_ref_1463_);
return v_res_1474_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_evalImpossible___closed__0(void){
_start:
{
lean_object* v___x_1475_; 
v___x_1475_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1475_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_evalImpossible___closed__1(void){
_start:
{
lean_object* v___x_1476_; lean_object* v___x_1477_; 
v___x_1476_ = lean_obj_once(&l_Lean_Elab_Tactic_evalImpossible___closed__0, &l_Lean_Elab_Tactic_evalImpossible___closed__0_once, _init_l_Lean_Elab_Tactic_evalImpossible___closed__0);
v___x_1477_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1477_, 0, v___x_1476_);
return v___x_1477_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_evalImpossible___closed__2(void){
_start:
{
lean_object* v___x_1478_; lean_object* v___x_1479_; 
v___x_1478_ = lean_obj_once(&l_Lean_Elab_Tactic_evalImpossible___closed__1, &l_Lean_Elab_Tactic_evalImpossible___closed__1_once, _init_l_Lean_Elab_Tactic_evalImpossible___closed__1);
v___x_1479_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1479_, 0, v___x_1478_);
lean_ctor_set(v___x_1479_, 1, v___x_1478_);
return v___x_1479_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_evalImpossible___closed__3(void){
_start:
{
lean_object* v___x_1480_; lean_object* v___x_1481_; 
v___x_1480_ = lean_obj_once(&l_Lean_Elab_Tactic_evalImpossible___closed__0, &l_Lean_Elab_Tactic_evalImpossible___closed__0_once, _init_l_Lean_Elab_Tactic_evalImpossible___closed__0);
v___x_1481_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1481_, 0, v___x_1480_);
return v___x_1481_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_evalImpossible___closed__4(void){
_start:
{
lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; 
v___x_1482_ = lean_unsigned_to_nat(32u);
v___x_1483_ = lean_mk_empty_array_with_capacity(v___x_1482_);
v___x_1484_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1484_, 0, v___x_1483_);
return v___x_1484_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_evalImpossible___closed__5(void){
_start:
{
size_t v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; 
v___x_1485_ = ((size_t)5ULL);
v___x_1486_ = lean_unsigned_to_nat(0u);
v___x_1487_ = lean_unsigned_to_nat(32u);
v___x_1488_ = lean_mk_empty_array_with_capacity(v___x_1487_);
v___x_1489_ = lean_obj_once(&l_Lean_Elab_Tactic_evalImpossible___closed__4, &l_Lean_Elab_Tactic_evalImpossible___closed__4_once, _init_l_Lean_Elab_Tactic_evalImpossible___closed__4);
v___x_1490_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1490_, 0, v___x_1489_);
lean_ctor_set(v___x_1490_, 1, v___x_1488_);
lean_ctor_set(v___x_1490_, 2, v___x_1486_);
lean_ctor_set(v___x_1490_, 3, v___x_1486_);
lean_ctor_set_usize(v___x_1490_, 4, v___x_1485_);
return v___x_1490_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_evalImpossible___closed__6(void){
_start:
{
lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; 
v___x_1491_ = lean_box(1);
v___x_1492_ = lean_obj_once(&l_Lean_Elab_Tactic_evalImpossible___closed__5, &l_Lean_Elab_Tactic_evalImpossible___closed__5_once, _init_l_Lean_Elab_Tactic_evalImpossible___closed__5);
v___x_1493_ = lean_obj_once(&l_Lean_Elab_Tactic_evalImpossible___closed__3, &l_Lean_Elab_Tactic_evalImpossible___closed__3_once, _init_l_Lean_Elab_Tactic_evalImpossible___closed__3);
v___x_1494_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1494_, 0, v___x_1493_);
lean_ctor_set(v___x_1494_, 1, v___x_1492_);
lean_ctor_set(v___x_1494_, 2, v___x_1491_);
return v___x_1494_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_evalImpossible___closed__11(void){
_start:
{
lean_object* v___x_1501_; lean_object* v___x_1502_; 
v___x_1501_ = ((lean_object*)(l_Lean_Elab_Tactic_evalImpossible___closed__10));
v___x_1502_ = l_Lean_stringToMessageData(v___x_1501_);
return v___x_1502_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalImpossible(lean_object* v_stx_1503_, lean_object* v_a_1504_, lean_object* v_a_1505_, lean_object* v_a_1506_, lean_object* v_a_1507_, lean_object* v_a_1508_, lean_object* v_a_1509_, lean_object* v_a_1510_, lean_object* v_a_1511_){
_start:
{
lean_object* v___y_1514_; lean_object* v___y_1515_; lean_object* v_a_1516_; lean_object* v___x_1520_; lean_object* v_kw_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; uint8_t v___x_1524_; lean_object* v___y_1526_; lean_object* v___y_1527_; lean_object* v___y_1528_; lean_object* v___y_1529_; uint16_t v___y_1530_; lean_object* v___y_1531_; lean_object* v___y_1532_; uint8_t v___y_1559_; lean_object* v___y_1560_; lean_object* v___y_1561_; lean_object* v___y_1562_; lean_object* v___y_1563_; lean_object* v___y_1564_; uint16_t v___y_1565_; lean_object* v___y_1566_; uint8_t v___x_1588_; lean_object* v___y_1590_; lean_object* v___y_1591_; lean_object* v___y_1592_; lean_object* v___y_1593_; lean_object* v___y_1594_; lean_object* v___y_1595_; lean_object* v___y_1604_; uint8_t v___y_1605_; 
v___x_1520_ = lean_unsigned_to_nat(0u);
v_kw_1521_ = l_Lean_Syntax_getArg(v_stx_1503_, v___x_1520_);
v___x_1522_ = lean_unsigned_to_nat(1u);
v___x_1523_ = l_Lean_Syntax_getArg(v_stx_1503_, v___x_1522_);
v___x_1524_ = 0;
v___x_1588_ = 1;
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabImpossibleConfig___redArg(v___x_1523_, v___x_1524_, v___x_1588_, v_a_1504_, v_a_1510_, v_a_1511_);
v___y_1604_ = _res.v0;
v___y_1605_ = _res.v1;
}
if (v___y_1605_ == 0)
{
lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v___y_1610_; uint8_t v___y_1611_; 
v___x_1606_ = lean_unsigned_to_nat(2u);
v___x_1607_ = l_Lean_Syntax_getArg(v_stx_1503_, v___x_1606_);
v___x_1608_ = lean_unsigned_to_nat(3u);
v___x_1609_ = l_Lean_Syntax_getArg(v_stx_1503_, v___x_1608_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v_a_1505_, v_a_1508_, v_a_1509_, v_a_1510_, v_a_1511_);
v___y_1610_ = _res.v0;
v___y_1611_ = _res.v1;
}
if (v___y_1611_ == 0)
{
lean_object* v___f_1612_; lean_object* v___y_1613_; uint8_t v___y_1614_; 
lean_inc_n(v___y_1610_, 2);
v___f_1612_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalImpossible___lam__0___boxed), 10, 1);
lean_closure_set(v___f_1612_, 0, v___y_1610_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_evalImpossible_spec__1___redArg(v___y_1610_, v___f_1612_, v_a_1504_, v_a_1505_, v_a_1506_, v_a_1507_, v_a_1508_, v_a_1509_, v_a_1510_, v_a_1511_);
v___y_1613_ = _res.v0;
v___y_1614_ = _res.v1;
}
if (v___y_1614_ == 0)
{
lean_object* v___y_1616_; lean_object* v___y_1617_; lean_object* v___y_1618_; lean_object* v___y_1619_; lean_object* v___y_1620_; lean_object* v___y_1621_; lean_object* v___y_1622_; lean_object* v___y_1623_; uint8_t v___x_1698_; 
v___x_1698_ = l_Lean_Expr_hasLevelMVar(v___y_1613_);
if (v___x_1698_ == 0)
{
lean_dec(v_kw_1521_);
v___y_1616_ = v_a_1504_;
v___y_1617_ = v_a_1505_;
v___y_1618_ = v_a_1506_;
v___y_1619_ = v_a_1507_;
v___y_1620_ = v_a_1508_;
v___y_1621_ = v_a_1509_;
v___y_1622_ = v_a_1510_;
v___y_1623_ = v_a_1511_;
goto v___jp_1615_;
}
else
{
lean_object* v___x_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___y_1702_; uint8_t v___y_1703_; 
lean_dec(v___y_1610_);
lean_dec(v___x_1609_);
lean_dec(v___x_1607_);
lean_dec(v___y_1604_);
v___x_1699_ = lean_obj_once(&l_Lean_Elab_Tactic_evalImpossible___closed__11, &l_Lean_Elab_Tactic_evalImpossible___closed__11_once, _init_l_Lean_Elab_Tactic_evalImpossible___closed__11);
v___x_1700_ = l_Lean_indentExpr(v___y_1613_);
v___x_1701_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1701_, 0, v___x_1699_);
lean_ctor_set(v___x_1701_, 1, v___x_1700_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_evalImpossible_spec__6___redArg(v_kw_1521_, v___x_1701_, v_a_1504_, v_a_1505_, v_a_1506_, v_a_1507_, v_a_1508_, v_a_1509_, v_a_1510_, v_a_1511_);
v___y_1702_ = _res.v0;
v___y_1703_ = _res.v1;
}
lean_dec(v_kw_1521_);
struct lean_results_1 _res = {v___y_1702_, v___y_1703_};
return _res;
}
v___jp_1615_:
{
uint8_t v___x_1624_; lean_object* v___y_1625_; uint8_t v___y_1626_; 
v___x_1624_ = lean_unbox(v___y_1604_);
lean_dec(v___y_1604_);
lean_inc(v___y_1610_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_mkImpossibleNegType(v___y_1610_, v___y_1613_, v___x_1624_, v___y_1620_, v___y_1621_, v___y_1622_, v___y_1623_);
v___y_1625_ = _res.v0;
v___y_1626_ = _res.v1;
}
if (v___y_1626_ == 0)
{
lean_object* v_fst_1627_; lean_object* v_snd_1628_; lean_object* v___x_1630_; uint8_t v_isShared_1631_; uint8_t v_isSharedCheck_1696_; 
v_fst_1627_ = lean_ctor_get(v___y_1625_, 0);
v_snd_1628_ = lean_ctor_get(v___y_1625_, 1);
v_isSharedCheck_1696_ = !lean_is_exclusive(v___y_1625_);
if (v_isSharedCheck_1696_ == 0)
{
v___x_1630_ = v___y_1625_;
v_isShared_1631_ = v_isSharedCheck_1696_;
goto v_resetjp_1629_;
}
else
{
lean_inc(v_snd_1628_);
lean_inc(v_fst_1627_);
lean_dec(v___y_1625_);
v___x_1630_ = lean_box(0);
v_isShared_1631_ = v_isSharedCheck_1696_;
goto v_resetjp_1629_;
}
v_resetjp_1629_:
{
lean_object* v___y_1632_; uint8_t v___y_1633_; 
{
struct lean_results_1 _res = l_Lean_Elab_admitGoal(v___y_1610_, v___x_1588_, v___y_1620_, v___y_1621_, v___y_1622_, v___y_1623_);
v___y_1632_ = _res.v0;
v___y_1633_ = _res.v1;
}
if (v___y_1633_ == 0)
{
lean_object* v___y_1634_; uint8_t v___y_1635_; 
lean_dec(v___y_1632_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getUnsolvedGoals(v___y_1616_, v___y_1617_, v___y_1618_, v___y_1619_, v___y_1620_, v___y_1621_, v___y_1622_, v___y_1623_);
v___y_1634_ = _res.v0;
v___y_1635_ = _res.v1;
}
if (v___y_1635_ == 0)
{
lean_object* v___x_1636_; lean_object* v___x_1637_; uint8_t v___x_1638_; lean_object* v___x_1639_; lean_object* v___y_1640_; uint8_t v___y_1641_; 
v___x_1636_ = lean_obj_once(&l_Lean_Elab_Tactic_evalImpossible___closed__6, &l_Lean_Elab_Tactic_evalImpossible___closed__6_once, _init_l_Lean_Elab_Tactic_evalImpossible___closed__6);
v___x_1637_ = ((lean_object*)(l_Lean_Elab_Tactic_evalImpossible___closed__7));
v___x_1638_ = 2;
v___x_1639_ = lean_box(0);
lean_inc(v_fst_1627_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVarAt(v___x_1636_, v___x_1637_, v_fst_1627_, v___x_1638_, v___x_1639_, v___x_1520_, v___y_1620_, v___y_1621_, v___y_1622_, v___y_1623_);
v___y_1640_ = _res.v0;
v___y_1641_ = _res.v1;
}
if (v___y_1641_ == 0)
{
lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v___y_1645_; uint8_t v___y_1646_; 
v___x_1642_ = l_Lean_Expr_mvarId_x21(v___y_1640_);
lean_dec(v___y_1640_);
v___x_1643_ = lean_array_get_size(v_snd_1628_);
v___x_1644_ = lean_array_to_list(v_snd_1628_);
lean_inc(v___x_1642_);
{
struct lean_results_1 _res = l_Lean_Meta_introNCore(v___x_1642_, v___x_1643_, v___x_1644_, v___x_1524_, v___x_1524_, v___y_1620_, v___y_1621_, v___y_1622_, v___y_1623_);
v___y_1645_ = _res.v0;
v___y_1646_ = _res.v1;
}
if (v___y_1646_ == 0)
{
lean_object* v_snd_1647_; lean_object* v___x_1649_; uint8_t v_isShared_1650_; uint8_t v_isSharedCheck_1691_; 
v_snd_1647_ = lean_ctor_get(v___y_1645_, 1);
v_isSharedCheck_1691_ = !lean_is_exclusive(v___y_1645_);
if (v_isSharedCheck_1691_ == 0)
{
lean_object* v_unused_1692_; 
v_unused_1692_ = lean_ctor_get(v___y_1645_, 0);
lean_dec(v_unused_1692_);
v___x_1649_ = v___y_1645_;
v_isShared_1650_ = v_isSharedCheck_1691_;
goto v_resetjp_1648_;
}
else
{
lean_inc(v_snd_1647_);
lean_dec(v___y_1645_);
v___x_1649_ = lean_box(0);
v_isShared_1650_ = v_isSharedCheck_1691_;
goto v_resetjp_1648_;
}
v_resetjp_1648_:
{
lean_object* v___x_1651_; lean_object* v___x_1653_; 
v___x_1651_ = lean_box(0);
if (v_isShared_1650_ == 0)
{
lean_ctor_set_tag(v___x_1649_, 1);
lean_ctor_set(v___x_1649_, 1, v___x_1651_);
lean_ctor_set(v___x_1649_, 0, v_snd_1647_);
v___x_1653_ = v___x_1649_;
goto v_reusejp_1652_;
}
else
{
lean_object* v_reuseFailAlloc_1690_; 
v_reuseFailAlloc_1690_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1690_, 0, v_snd_1647_);
lean_ctor_set(v_reuseFailAlloc_1690_, 1, v___x_1651_);
v___x_1653_ = v_reuseFailAlloc_1690_;
goto v_reusejp_1652_;
}
v_reusejp_1652_:
{
lean_object* v___y_1654_; uint8_t v___y_1655_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_setGoals___redArg(v___x_1653_, v___y_1617_);
v___y_1654_ = _res.v0;
v___y_1655_ = _res.v1;
}
if (v___y_1655_ == 0)
{
lean_object* v___x_1656_; lean_object* v___y_1657_; uint8_t v___y_1658_; 
lean_dec(v___y_1654_);
v___x_1656_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalTactic___boxed), 10, 1);
lean_closure_set(v___x_1656_, 0, v___x_1609_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_mkInitialTacticInfo(v___x_1607_, v___y_1616_, v___y_1617_, v___y_1618_, v___y_1619_, v___y_1620_, v___y_1621_, v___y_1622_, v___y_1623_);
v___y_1657_ = _res.v0;
v___y_1658_ = _res.v1;
}
if (v___y_1658_ == 0)
{
lean_object* v___f_1659_; lean_object* v___y_1660_; uint8_t v___y_1661_; 
v___f_1659_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalImpossible___lam__1___boxed), 11, 1);
lean_closure_set(v___f_1659_, 0, v___y_1657_);
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2___redArg(v___x_1656_, v___f_1659_, v___y_1616_, v___y_1617_, v___y_1618_, v___y_1619_, v___y_1620_, v___y_1621_, v___y_1622_, v___y_1623_);
v___y_1660_ = _res.v0;
v___y_1661_ = _res.v1;
}
if (v___y_1661_ == 0)
{
lean_object* v___y_1662_; uint8_t v___y_1663_; 
lean_dec(v___y_1660_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_done(v___y_1616_, v___y_1617_, v___y_1618_, v___y_1619_, v___y_1620_, v___y_1621_, v___y_1622_, v___y_1623_);
v___y_1662_ = _res.v0;
v___y_1663_ = _res.v1;
}
if (v___y_1663_ == 0)
{
lean_object* v___x_1664_; lean_object* v___y_1665_; uint8_t v___y_1666_; lean_object* v___y_1667_; uint8_t v___y_1668_; lean_object* v___y_1669_; uint8_t v___y_1670_; 
lean_dec(v___y_1662_);
v___x_1664_ = l_Lean_mkMVar(v___x_1642_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_evalImpossible_spec__0___redArg(v___x_1664_, v___y_1621_);
v___y_1665_ = _res.v0;
v___y_1666_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_evalImpossible_spec__0___redArg(v_fst_1627_, v___y_1621_);
v___y_1667_ = _res.v0;
v___y_1668_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_Meta_Closure_mkValueTypeClosure(v___y_1667_, v___y_1665_, v___x_1524_, v___y_1620_, v___y_1621_, v___y_1622_, v___y_1623_);
v___y_1669_ = _res.v0;
v___y_1670_ = _res.v1;
}
if (v___y_1670_ == 0)
{
lean_object* v___x_1671_; lean_object* v___y_1672_; uint8_t v___y_1673_; lean_object* v_toCold_1674_; lean_object* v_levelParams_1675_; lean_object* v_type_1676_; lean_object* v_value_1677_; uint8_t v_isRecordingDeps_1678_; lean_object* v_options_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___x_1683_; 
v___x_1671_ = ((lean_object*)(l_Lean_Elab_Tactic_evalImpossible___closed__9));
{
struct lean_results_1 _res = l_Lean_mkAuxDeclName___at___00Lean_Elab_Tactic_evalImpossible_spec__3___redArg(v___x_1671_, v___y_1623_);
v___y_1672_ = _res.v0;
v___y_1673_ = _res.v1;
}
v_toCold_1674_ = lean_ctor_get(v___y_1622_, 0);
v_levelParams_1675_ = lean_ctor_get(v___y_1669_, 0);
lean_inc_ref(v_levelParams_1675_);
v_type_1676_ = lean_ctor_get(v___y_1669_, 1);
lean_inc_ref(v_type_1676_);
v_value_1677_ = lean_ctor_get(v___y_1669_, 2);
lean_inc_ref(v_value_1677_);
lean_dec(v___y_1669_);
v_isRecordingDeps_1678_ = lean_ctor_get_uint8(v___y_1622_, sizeof(void*)*3 + 4);
v_options_1679_ = lean_ctor_get(v_toCold_1674_, 2);
v___x_1680_ = lean_array_to_list(v_levelParams_1675_);
lean_inc(v___y_1672_);
v___x_1681_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1681_, 0, v___y_1672_);
lean_ctor_set(v___x_1681_, 1, v___x_1680_);
lean_ctor_set(v___x_1681_, 2, v_type_1676_);
if (v_isShared_1631_ == 0)
{
lean_ctor_set_tag(v___x_1630_, 1);
lean_ctor_set(v___x_1630_, 1, v___x_1651_);
lean_ctor_set(v___x_1630_, 0, v___y_1672_);
v___x_1683_ = v___x_1630_;
goto v_reusejp_1682_;
}
else
{
lean_object* v_reuseFailAlloc_1689_; 
v_reuseFailAlloc_1689_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1689_, 0, v___y_1672_);
lean_ctor_set(v_reuseFailAlloc_1689_, 1, v___x_1651_);
v___x_1683_ = v_reuseFailAlloc_1689_;
goto v_reusejp_1682_;
}
v_reusejp_1682_:
{
lean_object* v___x_1684_; lean_object* v___x_1685_; 
v___x_1684_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1684_, 0, v___x_1681_);
lean_ctor_set(v___x_1684_, 1, v_value_1677_);
lean_ctor_set(v___x_1684_, 2, v___x_1683_);
v___x_1685_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1685_, 0, v___x_1684_);
if (v_isRecordingDeps_1678_ == 0)
{
lean_object* v___x_1686_; lean_object* v___x_1687_; 
v___x_1686_ = l_Lean_Elab_async;
lean_inc_ref(v_options_1679_);
v___x_1687_ = l_Lean_Option_set___at___00Lean_Elab_Tactic_evalImpossible_spec__5(v_options_1679_, v___x_1686_, v___x_1524_);
v___y_1590_ = v___y_1634_;
v___y_1591_ = v___x_1685_;
v___y_1592_ = v___y_1623_;
v___y_1593_ = v___y_1617_;
v___y_1594_ = v___y_1622_;
v___y_1595_ = v___x_1687_;
goto v___jp_1589_;
}
else
{
lean_object* v___x_1688_; 
lean_inc_ref(v_options_1679_);
v___x_1688_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_1679_);
v___y_1590_ = v___y_1634_;
v___y_1591_ = v___x_1685_;
v___y_1592_ = v___y_1623_;
v___y_1593_ = v___y_1617_;
v___y_1594_ = v___y_1622_;
v___y_1595_ = v___x_1688_;
goto v___jp_1589_;
}
}
}
else
{
lean_del_object(v___x_1630_);
v___y_1514_ = v___y_1634_;
v___y_1515_ = v___y_1617_;
v_a_1516_ = v___y_1669_;
goto v___jp_1513_;
}
}
else
{
lean_dec(v___x_1642_);
lean_del_object(v___x_1630_);
lean_dec(v_fst_1627_);
v___y_1514_ = v___y_1634_;
v___y_1515_ = v___y_1617_;
v_a_1516_ = v___y_1662_;
goto v___jp_1513_;
}
}
else
{
lean_dec(v___x_1642_);
lean_del_object(v___x_1630_);
lean_dec(v_fst_1627_);
v___y_1514_ = v___y_1634_;
v___y_1515_ = v___y_1617_;
v_a_1516_ = v___y_1660_;
goto v___jp_1513_;
}
}
else
{
lean_dec_ref(v___x_1656_);
lean_dec(v___x_1642_);
lean_del_object(v___x_1630_);
lean_dec(v_fst_1627_);
v___y_1514_ = v___y_1634_;
v___y_1515_ = v___y_1617_;
v_a_1516_ = v___y_1657_;
goto v___jp_1513_;
}
}
else
{
lean_dec(v___x_1642_);
lean_del_object(v___x_1630_);
lean_dec(v_fst_1627_);
lean_dec(v___x_1609_);
lean_dec(v___x_1607_);
v___y_1514_ = v___y_1634_;
v___y_1515_ = v___y_1617_;
v_a_1516_ = v___y_1654_;
goto v___jp_1513_;
}
}
}
}
else
{
uint8_t v_tag_1693_; 
lean_dec(v___x_1642_);
lean_dec(v___y_1634_);
lean_del_object(v___x_1630_);
lean_dec(v_fst_1627_);
lean_dec(v___x_1609_);
lean_dec(v___x_1607_);
v_tag_1693_ = 1;
struct lean_results_1 _res = {v___y_1645_, v_tag_1693_};
return _res;
}
}
else
{
uint8_t v_tag_1694_; 
lean_dec(v___y_1634_);
lean_del_object(v___x_1630_);
lean_dec(v_snd_1628_);
lean_dec(v_fst_1627_);
lean_dec(v___x_1609_);
lean_dec(v___x_1607_);
v_tag_1694_ = 1;
struct lean_results_1 _res = {v___y_1640_, v_tag_1694_};
return _res;
}
}
else
{
uint8_t v_tag_1695_; 
lean_del_object(v___x_1630_);
lean_dec(v_snd_1628_);
lean_dec(v_fst_1627_);
lean_dec(v___x_1609_);
lean_dec(v___x_1607_);
v_tag_1695_ = 1;
struct lean_results_1 _res = {v___y_1634_, v_tag_1695_};
return _res;
}
}
else
{
lean_del_object(v___x_1630_);
lean_dec(v_snd_1628_);
lean_dec(v_fst_1627_);
lean_dec(v___x_1609_);
lean_dec(v___x_1607_);
struct lean_results_1 _res = {v___y_1632_, v___y_1633_};
return _res;
}
}
}
else
{
uint8_t v_tag_1697_; 
lean_dec(v___y_1610_);
lean_dec(v___x_1609_);
lean_dec(v___x_1607_);
v_tag_1697_ = 1;
struct lean_results_1 _res = {v___y_1625_, v_tag_1697_};
return _res;
}
}
}
else
{
uint8_t v_tag_1704_; 
lean_dec(v___y_1610_);
lean_dec(v___x_1609_);
lean_dec(v___x_1607_);
lean_dec(v___y_1604_);
lean_dec(v_kw_1521_);
v_tag_1704_ = 1;
struct lean_results_1 _res = {v___y_1613_, v_tag_1704_};
return _res;
}
}
else
{
uint8_t v_tag_1705_; 
lean_dec(v___x_1609_);
lean_dec(v___x_1607_);
lean_dec(v___y_1604_);
lean_dec(v_kw_1521_);
v_tag_1705_ = 1;
struct lean_results_1 _res = {v___y_1610_, v_tag_1705_};
return _res;
}
}
else
{
uint8_t v_tag_1706_; 
lean_dec(v_kw_1521_);
v_tag_1706_ = 1;
struct lean_results_1 _res = {v___y_1604_, v_tag_1706_};
return _res;
}
v___jp_1513_:
{
lean_object* v___y_1517_; uint8_t v___y_1518_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_setGoals___redArg(v___y_1514_, v___y_1515_);
v___y_1517_ = _res.v0;
v___y_1518_ = _res.v1;
}
if (v___y_1518_ == 0)
{
uint8_t v_tag_1519_; 
lean_dec(v___y_1517_);
v_tag_1519_ = 1;
struct lean_results_1 _res = {v_a_1516_, v_tag_1519_};
return _res;
}
else
{
lean_dec_ref(v_a_1516_);
struct lean_results_1 _res = {v___y_1517_, v___y_1518_};
return _res;
}
}
v___jp_1525_:
{
lean_object* v_toCold_1533_; lean_object* v_currRecDepth_1534_; lean_object* v_ref_1535_; uint8_t v_suppressElabErrors_1536_; uint8_t v_checkDeprecated_1537_; uint8_t v_isRecordingDeps_1538_; lean_object* v_fileName_1539_; lean_object* v_fileMap_1540_; lean_object* v_currNamespace_1541_; lean_object* v_openDecls_1542_; lean_object* v_initHeartbeats_1543_; lean_object* v_maxHeartbeats_1544_; lean_object* v_quotContext_1545_; lean_object* v_currMacroScope_1546_; lean_object* v_cancelTk_x3f_1547_; lean_object* v_inheritedTraceOptions_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___y_1553_; uint8_t v___y_1554_; 
v_toCold_1533_ = lean_ctor_get(v___y_1531_, 0);
v_currRecDepth_1534_ = lean_ctor_get(v___y_1531_, 1);
v_ref_1535_ = lean_ctor_get(v___y_1531_, 2);
v_suppressElabErrors_1536_ = lean_ctor_get_uint8(v___y_1531_, sizeof(void*)*3 + 2);
v_checkDeprecated_1537_ = lean_ctor_get_uint8(v___y_1531_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1538_ = lean_ctor_get_uint8(v___y_1531_, sizeof(void*)*3 + 4);
v_fileName_1539_ = lean_ctor_get(v_toCold_1533_, 0);
v_fileMap_1540_ = lean_ctor_get(v_toCold_1533_, 1);
v_currNamespace_1541_ = lean_ctor_get(v_toCold_1533_, 4);
v_openDecls_1542_ = lean_ctor_get(v_toCold_1533_, 5);
v_initHeartbeats_1543_ = lean_ctor_get(v_toCold_1533_, 6);
v_maxHeartbeats_1544_ = lean_ctor_get(v_toCold_1533_, 7);
v_quotContext_1545_ = lean_ctor_get(v_toCold_1533_, 8);
v_currMacroScope_1546_ = lean_ctor_get(v_toCold_1533_, 9);
v_cancelTk_x3f_1547_ = lean_ctor_get(v_toCold_1533_, 10);
v_inheritedTraceOptions_1548_ = lean_ctor_get(v_toCold_1533_, 11);
v___x_1549_ = l_Lean_maxRecDepth;
v___x_1550_ = l_Lean_Option_get___at___00Lean_Elab_Tactic_evalImpossible_spec__4(v___y_1528_, v___x_1549_);
lean_inc_ref(v_inheritedTraceOptions_1548_);
lean_inc(v_cancelTk_x3f_1547_);
lean_inc(v_currMacroScope_1546_);
lean_inc(v_quotContext_1545_);
lean_inc(v_maxHeartbeats_1544_);
lean_inc(v_initHeartbeats_1543_);
lean_inc(v_openDecls_1542_);
lean_inc(v_currNamespace_1541_);
lean_inc_ref(v_fileMap_1540_);
lean_inc_ref(v_fileName_1539_);
v___x_1551_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_1551_, 0, v_fileName_1539_);
lean_ctor_set(v___x_1551_, 1, v_fileMap_1540_);
lean_ctor_set(v___x_1551_, 2, v___y_1528_);
lean_ctor_set(v___x_1551_, 3, v___x_1550_);
lean_ctor_set(v___x_1551_, 4, v_currNamespace_1541_);
lean_ctor_set(v___x_1551_, 5, v_openDecls_1542_);
lean_ctor_set(v___x_1551_, 6, v_initHeartbeats_1543_);
lean_ctor_set(v___x_1551_, 7, v_maxHeartbeats_1544_);
lean_ctor_set(v___x_1551_, 8, v_quotContext_1545_);
lean_ctor_set(v___x_1551_, 9, v_currMacroScope_1546_);
lean_ctor_set(v___x_1551_, 10, v_cancelTk_x3f_1547_);
lean_ctor_set(v___x_1551_, 11, v_inheritedTraceOptions_1548_);
lean_inc(v_ref_1535_);
lean_inc(v_currRecDepth_1534_);
v___x_1552_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1552_, 0, v___x_1551_);
lean_ctor_set(v___x_1552_, 1, v_currRecDepth_1534_);
lean_ctor_set(v___x_1552_, 2, v_ref_1535_);
lean_ctor_set_uint16(v___x_1552_, sizeof(void*)*3, v___y_1530_);
lean_ctor_set_uint8(v___x_1552_, sizeof(void*)*3 + 2, v_suppressElabErrors_1536_);
lean_ctor_set_uint8(v___x_1552_, sizeof(void*)*3 + 3, v_checkDeprecated_1537_);
lean_ctor_set_uint8(v___x_1552_, sizeof(void*)*3 + 4, v_isRecordingDeps_1538_);
{
struct lean_results_1 _res = l_Lean_addDecl(v___y_1527_, v___x_1524_, v___x_1552_, v___y_1532_);
v___y_1553_ = _res.v0;
v___y_1554_ = _res.v1;
}
lean_dec_ref_known(v___x_1552_, 3);
if (v___y_1554_ == 0)
{
lean_object* v___y_1555_; uint8_t v___y_1556_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_setGoals___redArg(v___y_1526_, v___y_1529_);
v___y_1555_ = _res.v0;
v___y_1556_ = _res.v1;
}
if (v___y_1556_ == 0)
{
uint8_t v_tag_1557_; 
lean_dec(v___y_1555_);
v_tag_1557_ = 0;
struct lean_results_1 _res = {v___y_1553_, v_tag_1557_};
return _res;
}
else
{
lean_dec(v___y_1553_);
struct lean_results_1 _res = {v___y_1555_, v___y_1556_};
return _res;
}
}
else
{
v___y_1514_ = v___y_1526_;
v___y_1515_ = v___y_1529_;
v_a_1516_ = v___y_1553_;
goto v___jp_1513_;
}
}
v___jp_1558_:
{
lean_object* v___x_1567_; lean_object* v_env_1568_; lean_object* v_nextMacroScope_1569_; lean_object* v_ngen_1570_; lean_object* v_auxDeclNGen_1571_; lean_object* v_traceState_1572_; lean_object* v_recordedDeps_1573_; lean_object* v_messages_1574_; lean_object* v_infoState_1575_; lean_object* v_snapshotTasks_1576_; lean_object* v___x_1578_; uint8_t v_isShared_1579_; uint8_t v_isSharedCheck_1586_; 
v___x_1567_ = lean_st_ref_take(v___y_1563_);
v_env_1568_ = lean_ctor_get(v___x_1567_, 0);
v_nextMacroScope_1569_ = lean_ctor_get(v___x_1567_, 1);
v_ngen_1570_ = lean_ctor_get(v___x_1567_, 2);
v_auxDeclNGen_1571_ = lean_ctor_get(v___x_1567_, 3);
v_traceState_1572_ = lean_ctor_get(v___x_1567_, 4);
v_recordedDeps_1573_ = lean_ctor_get(v___x_1567_, 6);
v_messages_1574_ = lean_ctor_get(v___x_1567_, 7);
v_infoState_1575_ = lean_ctor_get(v___x_1567_, 8);
v_snapshotTasks_1576_ = lean_ctor_get(v___x_1567_, 9);
v_isSharedCheck_1586_ = !lean_is_exclusive(v___x_1567_);
if (v_isSharedCheck_1586_ == 0)
{
lean_object* v_unused_1587_; 
v_unused_1587_ = lean_ctor_get(v___x_1567_, 5);
lean_dec(v_unused_1587_);
v___x_1578_ = v___x_1567_;
v_isShared_1579_ = v_isSharedCheck_1586_;
goto v_resetjp_1577_;
}
else
{
lean_inc(v_snapshotTasks_1576_);
lean_inc(v_infoState_1575_);
lean_inc(v_messages_1574_);
lean_inc(v_recordedDeps_1573_);
lean_inc(v_traceState_1572_);
lean_inc(v_auxDeclNGen_1571_);
lean_inc(v_ngen_1570_);
lean_inc(v_nextMacroScope_1569_);
lean_inc(v_env_1568_);
lean_dec(v___x_1567_);
v___x_1578_ = lean_box(0);
v_isShared_1579_ = v_isSharedCheck_1586_;
goto v_resetjp_1577_;
}
v_resetjp_1577_:
{
lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___x_1583_; 
v___x_1580_ = l_Lean_Kernel_enableDiag(v_env_1568_, v___y_1559_);
v___x_1581_ = lean_obj_once(&l_Lean_Elab_Tactic_evalImpossible___closed__2, &l_Lean_Elab_Tactic_evalImpossible___closed__2_once, _init_l_Lean_Elab_Tactic_evalImpossible___closed__2);
if (v_isShared_1579_ == 0)
{
lean_ctor_set(v___x_1578_, 5, v___x_1581_);
lean_ctor_set(v___x_1578_, 0, v___x_1580_);
v___x_1583_ = v___x_1578_;
goto v_reusejp_1582_;
}
else
{
lean_object* v_reuseFailAlloc_1585_; 
v_reuseFailAlloc_1585_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1585_, 0, v___x_1580_);
lean_ctor_set(v_reuseFailAlloc_1585_, 1, v_nextMacroScope_1569_);
lean_ctor_set(v_reuseFailAlloc_1585_, 2, v_ngen_1570_);
lean_ctor_set(v_reuseFailAlloc_1585_, 3, v_auxDeclNGen_1571_);
lean_ctor_set(v_reuseFailAlloc_1585_, 4, v_traceState_1572_);
lean_ctor_set(v_reuseFailAlloc_1585_, 5, v___x_1581_);
lean_ctor_set(v_reuseFailAlloc_1585_, 6, v_recordedDeps_1573_);
lean_ctor_set(v_reuseFailAlloc_1585_, 7, v_messages_1574_);
lean_ctor_set(v_reuseFailAlloc_1585_, 8, v_infoState_1575_);
lean_ctor_set(v_reuseFailAlloc_1585_, 9, v_snapshotTasks_1576_);
v___x_1583_ = v_reuseFailAlloc_1585_;
goto v_reusejp_1582_;
}
v_reusejp_1582_:
{
lean_object* v___x_1584_; 
v___x_1584_ = lean_st_ref_put(v___y_1563_, v___x_1583_);
v___y_1526_ = v___y_1560_;
v___y_1527_ = v___y_1561_;
v___y_1528_ = v___y_1562_;
v___y_1529_ = v___y_1564_;
v___y_1530_ = v___y_1565_;
v___y_1531_ = v___y_1566_;
v___y_1532_ = v___y_1563_;
goto v___jp_1525_;
}
}
}
v___jp_1589_:
{
uint16_t v___x_1596_; lean_object* v___x_1597_; lean_object* v_env_1598_; uint8_t v___x_1599_; uint16_t v___x_1600_; uint16_t v___x_1601_; uint16_t v___x_1602_; uint8_t v___x_1603_; 
v___x_1596_ = l_Lean_OptionFlags_ofOptions(v___y_1595_);
v___x_1597_ = lean_st_ref_get(v___y_1592_);
v_env_1598_ = lean_ctor_get(v___x_1597_, 0);
lean_inc_ref(v_env_1598_);
lean_dec(v___x_1597_);
v___x_1599_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_1598_);
lean_dec_ref(v_env_1598_);
v___x_1600_ = 512;
v___x_1601_ = lean_uint16_land(v___x_1596_, v___x_1600_);
v___x_1602_ = 0;
v___x_1603_ = lean_uint16_dec_eq(v___x_1601_, v___x_1602_);
if (v___x_1603_ == 0)
{
if (v___x_1599_ == 0)
{
v___y_1559_ = v___x_1588_;
v___y_1560_ = v___y_1590_;
v___y_1561_ = v___y_1591_;
v___y_1562_ = v___y_1595_;
v___y_1563_ = v___y_1592_;
v___y_1564_ = v___y_1593_;
v___y_1565_ = v___x_1596_;
v___y_1566_ = v___y_1594_;
goto v___jp_1558_;
}
else
{
v___y_1526_ = v___y_1590_;
v___y_1527_ = v___y_1591_;
v___y_1528_ = v___y_1595_;
v___y_1529_ = v___y_1593_;
v___y_1530_ = v___x_1596_;
v___y_1531_ = v___y_1594_;
v___y_1532_ = v___y_1592_;
goto v___jp_1525_;
}
}
else
{
if (v___x_1599_ == 0)
{
v___y_1526_ = v___y_1590_;
v___y_1527_ = v___y_1591_;
v___y_1528_ = v___y_1595_;
v___y_1529_ = v___y_1593_;
v___y_1530_ = v___x_1596_;
v___y_1531_ = v___y_1594_;
v___y_1532_ = v___y_1592_;
goto v___jp_1525_;
}
else
{
v___y_1559_ = v___x_1524_;
v___y_1560_ = v___y_1590_;
v___y_1561_ = v___y_1591_;
v___y_1562_ = v___y_1595_;
v___y_1563_ = v___y_1592_;
v___y_1564_ = v___y_1593_;
v___y_1565_ = v___x_1596_;
v___y_1566_ = v___y_1594_;
goto v___jp_1558_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalImpossible___boxed(lean_object* v_stx_1707_, lean_object* v_a_1708_, lean_object* v_a_1709_, lean_object* v_a_1710_, lean_object* v_a_1711_, lean_object* v_a_1712_, lean_object* v_a_1713_, lean_object* v_a_1714_, lean_object* v_a_1715_, lean_object* v_a_1716_){
_start:
{
lean_object* v_res_1717_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalImpossible(v_stx_1707_, v_a_1708_, v_a_1709_, v_a_1710_, v_a_1711_, v_a_1712_, v_a_1713_, v_a_1714_, v_a_1715_);
v_res_1717_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1717_, 0, _res.v0);
}
lean_dec(v_a_1715_);
lean_dec_ref(v_a_1714_);
lean_dec(v_a_1713_);
lean_dec_ref(v_a_1712_);
lean_dec(v_a_1711_);
lean_dec_ref(v_a_1710_);
lean_dec(v_a_1709_);
lean_dec_ref(v_a_1708_);
lean_dec(v_stx_1707_);
return v_res_1717_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2_spec__2(lean_object* v___y_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_, lean_object* v___y_1721_, lean_object* v___y_1722_, lean_object* v___y_1723_, lean_object* v___y_1724_, lean_object* v___y_1725_){
_start:
{
return l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2_spec__2___redArg(v___y_1725_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2_spec__2___boxed(lean_object* v___y_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_){
_start:
{
lean_object* v_res_1738_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2_spec__2(v___y_1729_, v___y_1730_, v___y_1731_, v___y_1732_, v___y_1733_, v___y_1734_, v___y_1735_, v___y_1736_);
v_res_1738_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1738_, 0, _res.v0);
}
lean_dec(v___y_1736_);
lean_dec_ref(v___y_1735_);
lean_dec(v___y_1734_);
lean_dec_ref(v___y_1733_);
lean_dec(v___y_1732_);
lean_dec_ref(v___y_1731_);
lean_dec(v___y_1730_);
lean_dec_ref(v___y_1729_);
return v_res_1738_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2(lean_object* v_00_u03b1_1739_, lean_object* v_x_1740_, lean_object* v_mkInfoTree_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_){
_start:
{
return l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2___redArg(v_x_1740_, v_mkInfoTree_1741_, v___y_1742_, v___y_1743_, v___y_1744_, v___y_1745_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2___boxed(lean_object* v_00_u03b1_1753_, lean_object* v_x_1754_, lean_object* v_mkInfoTree_1755_, lean_object* v___y_1756_, lean_object* v___y_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_, lean_object* v___y_1763_, lean_object* v___y_1764_){
_start:
{
lean_object* v_res_1765_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalImpossible_spec__2(v_00_u03b1_1753_, v_x_1754_, v_mkInfoTree_1755_, v___y_1756_, v___y_1757_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_, v___y_1763_);
v_res_1765_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1765_, 0, _res.v0);
}
lean_dec(v___y_1763_);
lean_dec_ref(v___y_1762_);
lean_dec(v___y_1761_);
lean_dec_ref(v___y_1760_);
lean_dec(v___y_1759_);
lean_dec_ref(v___y_1758_);
lean_dec(v___y_1757_);
lean_dec_ref(v___y_1756_);
return v_res_1765_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_evalImpossible_spec__6(lean_object* v_00_u03b1_1766_, lean_object* v_ref_1767_, lean_object* v_msg_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_, lean_object* v___y_1771_, lean_object* v___y_1772_, lean_object* v___y_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_evalImpossible_spec__6___redArg(v_ref_1767_, v_msg_1768_, v___y_1769_, v___y_1770_, v___y_1771_, v___y_1772_, v___y_1773_, v___y_1774_, v___y_1775_, v___y_1776_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_evalImpossible_spec__6___boxed(lean_object* v_00_u03b1_1780_, lean_object* v_ref_1781_, lean_object* v_msg_1782_, lean_object* v___y_1783_, lean_object* v___y_1784_, lean_object* v___y_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_, lean_object* v___y_1790_, lean_object* v___y_1791_){
_start:
{
lean_object* v_res_1792_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_evalImpossible_spec__6(v_00_u03b1_1780_, v_ref_1781_, v_msg_1782_, v___y_1783_, v___y_1784_, v___y_1785_, v___y_1786_, v___y_1787_, v___y_1788_, v___y_1789_, v___y_1790_);
v_res_1792_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1792_, 0, _res.v0);
}
lean_dec(v___y_1790_);
lean_dec_ref(v___y_1789_);
lean_dec(v___y_1788_);
lean_dec_ref(v___y_1787_);
lean_dec(v___y_1786_);
lean_dec_ref(v___y_1785_);
lean_dec(v___y_1784_);
lean_dec_ref(v___y_1783_);
lean_dec(v_ref_1781_);
return v_res_1792_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_evalImpossible_spec__6_spec__8(lean_object* v_00_u03b1_1793_, lean_object* v_msg_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_, lean_object* v___y_1799_, lean_object* v___y_1800_, lean_object* v___y_1801_, lean_object* v___y_1802_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_evalImpossible_spec__6_spec__8___redArg(v_msg_1794_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_evalImpossible_spec__6_spec__8___boxed(lean_object* v_00_u03b1_1806_, lean_object* v_msg_1807_, lean_object* v___y_1808_, lean_object* v___y_1809_, lean_object* v___y_1810_, lean_object* v___y_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_){
_start:
{
lean_object* v_res_1817_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Tactic_evalImpossible_spec__6_spec__8(v_00_u03b1_1806_, v_msg_1807_, v___y_1808_, v___y_1809_, v___y_1810_, v___y_1811_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_);
v_res_1817_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1817_, 0, _res.v0);
}
lean_dec(v___y_1815_);
lean_dec_ref(v___y_1814_);
lean_dec(v___y_1813_);
lean_dec_ref(v___y_1812_);
lean_dec(v___y_1811_);
lean_dec_ref(v___y_1810_);
lean_dec(v___y_1809_);
lean_dec_ref(v___y_1808_);
return v_res_1817_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1(){
_start:
{
lean_object* v___x_1832_; lean_object* v___x_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; 
v___x_1832_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_1833_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__1));
v___x_1834_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___closed__4));
v___x_1835_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalImpossible___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1832_, v___x_1833_, v___x_1834_, v___x_1835_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___boxed(lean_object* v_a_1838_){
_start:
{
lean_object* v_res_1839_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1();
v_res_1839_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1839_, 0, _res.v0);
}
return v_res_1839_;
}
}
lean_object* runtime_initialize_Lean_Elab_Tactic_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_ConfigEval(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Cleanup(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Revert(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Intro(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Closure(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_Impossible(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Tactic_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_ConfigEval(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Cleanup(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Revert(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Intro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Closure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig = _init_l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig();
lean_mark_persistent(l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig);
res = l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_evalImpossible___regBuiltin_Lean_Elab_Tactic_evalImpossible__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_Impossible(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Tactic_Basic(uint8_t builtin);
lean_object* initialize_Lean_Elab_ConfigEval(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Cleanup(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Revert(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Intro(uint8_t builtin);
lean_object* initialize_Lean_Meta_Closure(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_Impossible(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Tactic_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_ConfigEval(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Cleanup(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Revert(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Intro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Closure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Impossible(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_Impossible(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_Impossible(builtin);
}
#ifdef __cplusplus
}
#endif
