// Lean compiler output
// Module: Lean.Elab.Tactic.Lets
// Imports: public import Lean.Meta.Tactic.Lets public import Lean.Elab.Tactic.Location import Lean.Elab.Binders import Lean.Linter.Init import Lean.Elab.ConfigEval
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
struct lean_results_1 l_Lean_MVarId_liftLetsLocalDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_replaceMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_withMainContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_warningAsError;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_ConfigEval_unsupportedExprExceptionId;
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
extern lean_object* l_Lean_Linter_linterMessageTag;
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(lean_object*);
lean_object* l_Lean_Elab_ConfigEval_ConfigItem_getRootStr(lean_object*);
lean_object* l_Lean_Elab_ConfigEval_ConfigItem_shift(lean_object*);
uint8_t lean_string_dec_lt(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_evalBoolItem(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Term_elabTermEnsuringType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
extern lean_object* l_Lean_instInhabitedExpr;
struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_withSimpleEvalExpr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
uint8_t l_Lean_instBEqInternalExceptionId_beq(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_pp_macroStack;
struct lean_results_1 l_Lean_Meta_getMVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_logUnassignedUsingErrorInfos(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_abortTermExceptionId;
uint8_t l_Lean_Expr_hasSorry(lean_object*);
uint8_t l_Lean_Expr_hasSyntheticSorry(lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_letToHave(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_letToHaveLocalDecl(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkOptionalNode(lean_object*);
lean_object* l_Lean_Elab_Tactic_expandOptLocation(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_withLocation(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
extern lean_object* l_Lean_Linter_linterSetsExt;
extern lean_object* l_Lean_Linter_instInhabitedLinterSetsState_default;
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Linter_getLinterValue(lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
struct lean_results_1 l_Lean_Elab_Term_addLocalVarInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_extractLetsLocalDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_liftLets(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Elab_Tactic_getNameOfIdent_x27(lean_object*);
size_t lean_usize_add(size_t, size_t);
struct lean_results_1 l_Lean_MVarId_extractLets(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Tactic_tacticElabAttribute;
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_to_list(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__0_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "linter"};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__0_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__0_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__1_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "tactic"};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__1_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__1_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__2_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "unusedName"};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__2_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__2_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__3_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__0_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(186, 218, 113, 226, 101, 176, 32, 79)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__3_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__3_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__1_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(206, 206, 61, 199, 208, 244, 88, 253)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__3_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__3_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__2_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(251, 220, 201, 55, 250, 95, 85, 187)}};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__3_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__3_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__4_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "enable the 'unused name' tactic linter"};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__4_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__4_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__5_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__4_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__5_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__5_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__6_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__6_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__6_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__7_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__7_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__7_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__8_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__8_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__8_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__9_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__6_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__9_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__9_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__7_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__9_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__9_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__8_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__9_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__9_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__0_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(232, 218, 239, 141, 209, 224, 98, 123)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__9_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__9_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__1_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(148, 199, 243, 68, 217, 216, 62, 142)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__9_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__9_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value_aux_4),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__2_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(57, 222, 21, 214, 118, 132, 172, 125)}};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__9_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__9_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_linter_tactic_unusedName;
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5_spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5_spec__7___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___lam__0___closed__5_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "This linter can be disabled with `set_option "};
static const lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1___closed__0 = (const lean_object*)&l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1___closed__0_value;
static lean_once_cell_t l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1___closed__1;
static const lean_string_object l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = " false`"};
static const lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1___closed__2 = (const lean_object*)&l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1___closed__2_value;
static lean_once_cell_t l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__0_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__0_spec__1___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_getLinterOptions___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "unused name"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__1___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__1___redArg___closed__0_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__1___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_extractLetsAddVarInfo___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_extractLetsAddVarInfo___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_extractLetsAddVarInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_extractLetsAddVarInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mk"};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "failed"};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___lam__0___closed__1_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___lam__0___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__0;
static const lean_string_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "ExtractLetsConfig"};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__6_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(146, 95, 47, 57, 208, 157, 66, 165)}};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig___closed__1;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig___closed__2;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig;
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__4___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__4___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__4___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__4___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__4___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__4___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__4___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__4___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__4___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__4___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__4___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__4(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__2___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__2___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__2___redArg___boxed(lean_object*);
static const lean_string_object l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "\nof type `"};
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__0_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__1;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__2;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__3;
static const lean_string_object l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__4 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__4_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__5;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__6;
static const lean_string_object l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Could not evaluate the expression"};
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__7 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__7_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__8;
static const lean_string_object l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Expression contains `sorry`:"};
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__9 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__9_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__10;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__3_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "preserveBinderNames"};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "underBinder"};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "useContext"};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__3_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "usedOnly"};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__6_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(146, 95, 47, 57, 208, 157, 66, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__5_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(16, 226, 140, 93, 201, 161, 84, 201)}};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__6_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__6_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(146, 95, 47, 57, 208, 157, 66, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__6_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(211, 63, 87, 213, 28, 56, 122, 175)}};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__6_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__6_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__7_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(146, 95, 47, 57, 208, 157, 66, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__7_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(104, 222, 109, 10, 158, 231, 13, 6)}};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__7 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__7_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "proofs"};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__8 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__8_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "types"};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__9 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__9_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__6_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__10_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__10_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__10_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(146, 95, 47, 57, 208, 157, 66, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__10_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__9_value),LEAN_SCALAR_PTR_LITERAL(43, 83, 70, 124, 33, 60, 74, 155)}};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__10 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__10_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__6_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__11_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__11_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(146, 95, 47, 57, 208, 157, 66, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__11_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__8_value),LEAN_SCALAR_PTR_LITERAL(215, 88, 172, 225, 56, 154, 23, 10)}};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__11 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__11_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__6_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__12_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__12_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__12_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(146, 95, 47, 57, 208, 157, 66, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__12_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(144, 75, 207, 223, 242, 101, 87, 169)}};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__12 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__12_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lift"};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__13 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__13_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "merge"};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__14 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__14_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "onlyGivenNames"};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__15 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__15_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__6_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__16_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__16_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__16_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__16_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(146, 95, 47, 57, 208, 157, 66, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__16_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__15_value),LEAN_SCALAR_PTR_LITERAL(11, 107, 77, 86, 119, 150, 185, 32)}};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__16 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__16_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__6_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__17_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__17_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__17_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__17_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(146, 95, 47, 57, 208, 157, 66, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__17_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__14_value),LEAN_SCALAR_PTR_LITERAL(58, 70, 65, 203, 53, 185, 57, 56)}};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__17 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__17_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__6_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__18_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__18_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__18_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__18_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(146, 95, 47, 57, 208, 157, 66, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__18_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__13_value),LEAN_SCALAR_PTR_LITERAL(222, 214, 80, 45, 206, 182, 252, 196)}};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__18 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__18_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "config"};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__19 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__19_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "descend"};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__20 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__20_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "implicits"};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__21 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__21_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__22_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__6_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__22_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__22_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__22_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__22_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(146, 95, 47, 57, 208, 157, 66, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__22_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__21_value),LEAN_SCALAR_PTR_LITERAL(106, 15, 76, 87, 16, 201, 16, 146)}};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__22 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__22_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__23_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__6_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__23_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__23_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__23_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__23_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(146, 95, 47, 57, 208, 157, 66, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__23_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__20_value),LEAN_SCALAR_PTR_LITERAL(69, 112, 9, 105, 11, 83, 6, 15)}};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__23 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__23_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_Tactic_elabExtractLetsConfig___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_elabExtractLetsConfig___redArg___lam__0___closed__0;
static lean_once_cell_t l_Lean_Elab_Tactic_elabExtractLetsConfig___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_elabExtractLetsConfig___redArg___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabExtractLetsConfig___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabExtractLetsConfig___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_elabExtractLetsConfig___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_elabExtractLetsConfig___redArg___lam__0___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_elabExtractLetsConfig___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_elabExtractLetsConfig___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabExtractLetsConfig___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabExtractLetsConfig___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabExtractLetsConfig(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabExtractLetsConfig___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalExtractLets_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalExtractLets_spec__1___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalExtractLets_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalExtractLets_spec__1___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalExtractLets_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalExtractLets_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_evalExtractLets_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_evalExtractLets_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_evalExtractLets___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "`extract_lets` tactic failed"};
static const lean_object* l_Lean_Elab_Tactic_evalExtractLets___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_evalExtractLets___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_evalExtractLets___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_evalExtractLets___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalExtractLets___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalExtractLets___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalExtractLets___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalExtractLets___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalExtractLets___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalExtractLets___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalExtractLets___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalExtractLets___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalExtractLets___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalExtractLets___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_evalExtractLets_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_evalExtractLets_spec__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_evalExtractLets___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Elab_Tactic_evalExtractLets___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_evalExtractLets___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_evalExtractLets___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "extractLets"};
static const lean_object* l_Lean_Elab_Tactic_evalExtractLets___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_evalExtractLets___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Tactic_evalExtractLets___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__6_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalExtractLets___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalExtractLets___closed__2_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_evalExtractLets___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalExtractLets___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalExtractLets___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__8_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalExtractLets___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalExtractLets___closed__2_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_evalExtractLets___closed__1_value),LEAN_SCALAR_PTR_LITERAL(101, 52, 152, 152, 121, 17, 54, 202)}};
static const lean_object* l_Lean_Elab_Tactic_evalExtractLets___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_evalExtractLets___closed__2_value;
static const lean_string_object l_Lean_Elab_Tactic_evalExtractLets___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l_Lean_Elab_Tactic_evalExtractLets___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_evalExtractLets___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Tactic_evalExtractLets___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__6_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalExtractLets___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalExtractLets___closed__4_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_evalExtractLets___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalExtractLets___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalExtractLets___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__8_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalExtractLets___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalExtractLets___closed__4_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_evalExtractLets___closed__3_value),LEAN_SCALAR_PTR_LITERAL(137, 208, 10, 74, 108, 50, 106, 48)}};
static const lean_object* l_Lean_Elab_Tactic_evalExtractLets___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_evalExtractLets___closed__4_value;
static const lean_closure_object l_Lean_Elab_Tactic_evalExtractLets___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_evalExtractLets___lam__0___boxed, .m_arity = 10, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_evalExtractLets___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_evalExtractLets___closed__5_value;
static const lean_string_object l_Lean_Elab_Tactic_evalExtractLets___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "location"};
static const lean_object* l_Lean_Elab_Tactic_evalExtractLets___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_evalExtractLets___closed__6_value;
static const lean_ctor_object l_Lean_Elab_Tactic_evalExtractLets___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__6_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalExtractLets___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalExtractLets___closed__7_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_evalExtractLets___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalExtractLets___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalExtractLets___closed__7_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__8_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalExtractLets___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalExtractLets___closed__7_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_evalExtractLets___closed__6_value),LEAN_SCALAR_PTR_LITERAL(124, 82, 43, 228, 241, 102, 135, 24)}};
static const lean_object* l_Lean_Elab_Tactic_evalExtractLets___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_evalExtractLets___closed__7_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalExtractLets(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalExtractLets___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_evalExtractLets_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_evalExtractLets_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalExtractLets___regBuiltin_Lean_Elab_Tactic_evalExtractLets__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "evalExtractLets"};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalExtractLets___regBuiltin_Lean_Elab_Tactic_evalExtractLets__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalExtractLets___regBuiltin_Lean_Elab_Tactic_evalExtractLets__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalExtractLets___regBuiltin_Lean_Elab_Tactic_evalExtractLets__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__6_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalExtractLets___regBuiltin_Lean_Elab_Tactic_evalExtractLets__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalExtractLets___regBuiltin_Lean_Elab_Tactic_evalExtractLets__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__7_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalExtractLets___regBuiltin_Lean_Elab_Tactic_evalExtractLets__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalExtractLets___regBuiltin_Lean_Elab_Tactic_evalExtractLets__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__8_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalExtractLets___regBuiltin_Lean_Elab_Tactic_evalExtractLets__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalExtractLets___regBuiltin_Lean_Elab_Tactic_evalExtractLets__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalExtractLets___regBuiltin_Lean_Elab_Tactic_evalExtractLets__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(144, 187, 108, 174, 23, 225, 147, 32)}};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalExtractLets___regBuiltin_Lean_Elab_Tactic_evalExtractLets__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalExtractLets___regBuiltin_Lean_Elab_Tactic_evalExtractLets__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalExtractLets___regBuiltin_Lean_Elab_Tactic_evalExtractLets__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalExtractLets___regBuiltin_Lean_Elab_Tactic_evalExtractLets__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___closed__0;
static const lean_string_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "LiftLetsConfig"};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__6_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(15, 138, 90, 221, 135, 228, 98, 245)}};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig___closed__1;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig___closed__2;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem_spec__0___closed__0;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem_spec__0___closed__1;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem_spec__0___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___closed__2_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem___lam__0___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_elabLiftLetsConfig___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_elabLiftLetsConfig___redArg___lam__0___closed__0;
static lean_once_cell_t l_Lean_Elab_Tactic_elabLiftLetsConfig___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_elabLiftLetsConfig___redArg___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabLiftLetsConfig___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabLiftLetsConfig___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_elabLiftLetsConfig___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_elabLiftLetsConfig___redArg___lam__0___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_elabLiftLetsConfig___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_elabLiftLetsConfig___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabLiftLetsConfig___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabLiftLetsConfig___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabLiftLetsConfig(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabLiftLetsConfig___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_evalLiftLets___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "`lift_lets` tactic failed"};
static const lean_object* l_Lean_Elab_Tactic_evalLiftLets___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_evalLiftLets___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_evalLiftLets___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_evalLiftLets___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalLiftLets___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalLiftLets___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalLiftLets___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalLiftLets___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalLiftLets___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalLiftLets___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalLiftLets___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalLiftLets___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalLiftLets___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalLiftLets___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_evalLiftLets___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "liftLets"};
static const lean_object* l_Lean_Elab_Tactic_evalLiftLets___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_evalLiftLets___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_evalLiftLets___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__6_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalLiftLets___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalLiftLets___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_evalExtractLets___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalLiftLets___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalLiftLets___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__8_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalLiftLets___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalLiftLets___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_evalLiftLets___closed__0_value),LEAN_SCALAR_PTR_LITERAL(160, 154, 84, 113, 122, 200, 54, 62)}};
static const lean_object* l_Lean_Elab_Tactic_evalLiftLets___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_evalLiftLets___closed__1_value;
static const lean_closure_object l_Lean_Elab_Tactic_evalLiftLets___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_evalLiftLets___lam__0___boxed, .m_arity = 10, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_evalLiftLets___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_evalLiftLets___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalLiftLets(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalLiftLets___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLiftLets___regBuiltin_Lean_Elab_Tactic_evalLiftLets__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "evalLiftLets"};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLiftLets___regBuiltin_Lean_Elab_Tactic_evalLiftLets__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLiftLets___regBuiltin_Lean_Elab_Tactic_evalLiftLets__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLiftLets___regBuiltin_Lean_Elab_Tactic_evalLiftLets__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__6_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLiftLets___regBuiltin_Lean_Elab_Tactic_evalLiftLets__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLiftLets___regBuiltin_Lean_Elab_Tactic_evalLiftLets__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__7_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLiftLets___regBuiltin_Lean_Elab_Tactic_evalLiftLets__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLiftLets___regBuiltin_Lean_Elab_Tactic_evalLiftLets__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__8_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLiftLets___regBuiltin_Lean_Elab_Tactic_evalLiftLets__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLiftLets___regBuiltin_Lean_Elab_Tactic_evalLiftLets__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLiftLets___regBuiltin_Lean_Elab_Tactic_evalLiftLets__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(102, 204, 119, 233, 20, 201, 134, 20)}};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLiftLets___regBuiltin_Lean_Elab_Tactic_evalLiftLets__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLiftLets___regBuiltin_Lean_Elab_Tactic_evalLiftLets__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLiftLets___regBuiltin_Lean_Elab_Tactic_evalLiftLets__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLiftLets___regBuiltin_Lean_Elab_Tactic_evalLiftLets__1___boxed(lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_evalLetToHave___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "`let_to_have` tactic failed"};
static const lean_object* l_Lean_Elab_Tactic_evalLetToHave___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_evalLetToHave___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_evalLetToHave___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_evalLetToHave___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalLetToHave___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalLetToHave___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalLetToHave___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalLetToHave___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalLetToHave___lam__3(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalLetToHave___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalLetToHave___lam__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalLetToHave___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_evalLetToHave___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "letToHave"};
static const lean_object* l_Lean_Elab_Tactic_evalLetToHave___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_evalLetToHave___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_evalLetToHave___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__6_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalLetToHave___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalLetToHave___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_evalExtractLets___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalLetToHave___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalLetToHave___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__8_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalLetToHave___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalLetToHave___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_evalLetToHave___closed__0_value),LEAN_SCALAR_PTR_LITERAL(28, 208, 147, 22, 140, 102, 111, 183)}};
static const lean_object* l_Lean_Elab_Tactic_evalLetToHave___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_evalLetToHave___closed__1_value;
static const lean_closure_object l_Lean_Elab_Tactic_evalLetToHave___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_evalLetToHave___lam__0___boxed, .m_arity = 10, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_evalLetToHave___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_evalLetToHave___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalLetToHave(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalLetToHave___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLetToHave___regBuiltin_Lean_Elab_Tactic_evalLetToHave__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "evalLetToHave"};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLetToHave___regBuiltin_Lean_Elab_Tactic_evalLetToHave__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLetToHave___regBuiltin_Lean_Elab_Tactic_evalLetToHave__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLetToHave___regBuiltin_Lean_Elab_Tactic_evalLetToHave__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__6_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLetToHave___regBuiltin_Lean_Elab_Tactic_evalLetToHave__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLetToHave___regBuiltin_Lean_Elab_Tactic_evalLetToHave__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__7_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLetToHave___regBuiltin_Lean_Elab_Tactic_evalLetToHave__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLetToHave___regBuiltin_Lean_Elab_Tactic_evalLetToHave__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__8_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLetToHave___regBuiltin_Lean_Elab_Tactic_evalLetToHave__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLetToHave___regBuiltin_Lean_Elab_Tactic_evalLetToHave__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLetToHave___regBuiltin_Lean_Elab_Tactic_evalLetToHave__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(67, 67, 243, 172, 71, 255, 176, 225)}};
static const lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLetToHave___regBuiltin_Lean_Elab_Tactic_evalLetToHave__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLetToHave___regBuiltin_Lean_Elab_Tactic_evalLetToHave__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLetToHave___regBuiltin_Lean_Elab_Tactic_evalLetToHave__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLetToHave___regBuiltin_Lean_Elab_Tactic_evalLetToHave__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
_start:
{
lean_object* v_defValue_5_; lean_object* v_descr_6_; lean_object* v_deprecation_x3f_7_; lean_object* v___x_8_; uint8_t v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v_defValue_5_ = lean_ctor_get(v_decl_2_, 0);
v_descr_6_ = lean_ctor_get(v_decl_2_, 1);
v_deprecation_x3f_7_ = lean_ctor_get(v_decl_2_, 2);
v___x_8_ = lean_alloc_ctor(1, 0, 1);
v___x_9_ = lean_unbox(v_defValue_5_);
lean_ctor_set_uint8(v___x_8_, 0, v___x_9_);
lean_inc(v_deprecation_x3f_7_);
lean_inc_ref(v_descr_6_);
lean_inc_n(v_name_1_, 2);
v___x_10_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_10_, 0, v_name_1_);
lean_ctor_set(v___x_10_, 1, v_ref_3_);
lean_ctor_set(v___x_10_, 2, v___x_8_);
lean_ctor_set(v___x_10_, 3, v_descr_6_);
lean_ctor_set(v___x_10_, 4, v_deprecation_x3f_7_);
v___x_11_ = lean_register_option(v_name_1_, v___x_10_);
if (lean_ptr_tag(v___x_11_) == 0)
{
lean_object* v___x_12_; uint8_t v_tag_13_; 
lean_dec_ref_known(v___x_11_, 1);
lean_inc(v_defValue_5_);
v___x_12_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_12_, 0, v_name_1_);
lean_ctor_set(v___x_12_, 1, v_defValue_5_);
v_tag_13_ = 0;
struct lean_results_1 _res = {v___x_12_, v_tag_13_};
return _res;
}
else
{
lean_object* v_a_14_; uint8_t v_tag_15_; 
lean_dec(v_name_1_);
v_a_14_ = lean_ctor_get(v___x_11_, 0);
lean_inc(v_a_14_);
lean_dec_ref_known(v___x_11_, 1);
v_tag_15_ = 1;
struct lean_results_1 _res = {v_a_14_, v_tag_15_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_16_, lean_object* v_decl_17_, lean_object* v_ref_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__spec__0(v_name_16_, v_decl_17_, v_ref_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec_ref(v_decl_17_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; 
v___x_45_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__3_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4_));
v___x_46_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__5_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4_));
v___x_47_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__9_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4__spec__0(v___x_45_, v___x_46_, v___x_47_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4____boxed(lean_object* v_a_50_){
_start:
{
lean_object* v_res_51_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4_();
v_res_51_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_51_, 0, _res.v0);
}
return v_res_51_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5_spec__7(lean_object* v_opts_52_, lean_object* v_opt_53_){
_start:
{
lean_object* v_name_54_; lean_object* v_defValue_55_; lean_object* v_map_56_; lean_object* v___x_57_; 
v_name_54_ = lean_ctor_get(v_opt_53_, 0);
v_defValue_55_ = lean_ctor_get(v_opt_53_, 1);
v_map_56_ = lean_ctor_get(v_opts_52_, 0);
v___x_57_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_56_, v_name_54_);
if (!lean_is_scalar(v___x_57_))
{
lean_object* v_val_59_; 
v_val_59_ = lean_ctor_get(v___x_57_, 0);
lean_inc(v_val_59_);
lean_dec_ref_known(v___x_57_, 1);
if (lean_obj_tag(v_val_59_) == 1)
{
uint8_t v_v_60_; 
v_v_60_ = lean_ctor_get_uint8(v_val_59_, 0);
lean_dec_ref_known(v_val_59_, 0);
return v_v_60_;
}
else
{
uint8_t v___x_61_; 
lean_dec(v_val_59_);
v___x_61_ = lean_unbox(v_defValue_55_);
return v___x_61_;
}
}
else
{
uint8_t v___x_58_; 
v___x_58_ = lean_unbox(v_defValue_55_);
return v___x_58_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5_spec__7___boxed(lean_object* v_opts_62_, lean_object* v_opt_63_){
_start:
{
uint8_t v_res_64_; lean_object* v_r_65_; 
v_res_64_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5_spec__7(v_opts_62_, v_opt_63_);
lean_dec_ref(v_opt_63_);
lean_dec_ref(v_opts_62_);
v_r_65_ = lean_box(v_res_64_);
return v_r_65_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5_spec__6(lean_object* v_msgData_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_){
_start:
{
lean_object* v___x_72_; lean_object* v_env_73_; uint8_t v___x_74_; lean_object* v_env_75_; lean_object* v___x_76_; lean_object* v_toCold_77_; lean_object* v_mctx_78_; lean_object* v_lctx_79_; lean_object* v_options_80_; lean_object* v___x_81_; lean_object* v___x_82_; uint8_t v_tag_83_; 
v___x_72_ = lean_st_ref_get(v___y_70_);
v_env_73_ = lean_ctor_get(v___x_72_, 0);
lean_inc_ref(v_env_73_);
lean_dec(v___x_72_);
v___x_74_ = 0;
v_env_75_ = l_Lean_Environment_setRecordingDeps(v_env_73_, v___x_74_);
v___x_76_ = lean_st_ref_get(v___y_68_);
v_toCold_77_ = lean_ctor_get(v___y_69_, 0);
v_mctx_78_ = lean_ctor_get(v___x_76_, 0);
lean_inc_ref(v_mctx_78_);
lean_dec(v___x_76_);
v_lctx_79_ = lean_ctor_get(v___y_67_, 2);
v_options_80_ = lean_ctor_get(v_toCold_77_, 2);
lean_inc_ref(v_options_80_);
lean_inc_ref(v_lctx_79_);
v___x_81_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_81_, 0, v_env_75_);
lean_ctor_set(v___x_81_, 1, v_mctx_78_);
lean_ctor_set(v___x_81_, 2, v_lctx_79_);
lean_ctor_set(v___x_81_, 3, v_options_80_);
v___x_82_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_82_, 0, v___x_81_);
lean_ctor_set(v___x_82_, 1, v_msgData_66_);
v_tag_83_ = 0;
struct lean_results_1 _res = {v___x_82_, v_tag_83_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5_spec__6___boxed(lean_object* v_msgData_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_){
_start:
{
lean_object* v_res_90_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5_spec__6(v_msgData_84_, v___y_85_, v___y_86_, v___y_87_, v___y_88_);
v_res_90_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_90_, 0, _res.v0);
}
lean_dec(v___y_88_);
lean_dec_ref(v___y_87_);
lean_dec(v___y_86_);
lean_dec_ref(v___y_85_);
return v_res_90_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___lam__0(uint8_t v_suppressElabErrors_97_, lean_object* v_x_98_){
_start:
{
if (lean_obj_tag(v_x_98_) == 1)
{
lean_object* v_pre_99_; 
v_pre_99_ = lean_ctor_get(v_x_98_, 0);
switch(lean_obj_tag(v_pre_99_))
{
case 1:
{
lean_object* v_pre_100_; 
v_pre_100_ = lean_ctor_get(v_pre_99_, 0);
switch(lean_obj_tag(v_pre_100_))
{
case 0:
{
lean_object* v_str_101_; lean_object* v_str_102_; lean_object* v___x_103_; uint8_t v___x_104_; 
v_str_101_ = lean_ctor_get(v_x_98_, 1);
v_str_102_ = lean_ctor_get(v_pre_99_, 1);
v___x_103_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__7_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4_));
v___x_104_ = lean_string_dec_eq(v_str_102_, v___x_103_);
if (v___x_104_ == 0)
{
lean_object* v___x_105_; uint8_t v___x_106_; 
v___x_105_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn___closed__8_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4_));
v___x_106_ = lean_string_dec_eq(v_str_102_, v___x_105_);
if (v___x_106_ == 0)
{
return v___x_106_;
}
else
{
lean_object* v___x_107_; uint8_t v___x_108_; 
v___x_107_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___lam__0___closed__0));
v___x_108_ = lean_string_dec_eq(v_str_101_, v___x_107_);
if (v___x_108_ == 0)
{
return v___x_108_;
}
else
{
return v_suppressElabErrors_97_;
}
}
}
else
{
lean_object* v___x_109_; uint8_t v___x_110_; 
v___x_109_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___lam__0___closed__1));
v___x_110_ = lean_string_dec_eq(v_str_101_, v___x_109_);
if (v___x_110_ == 0)
{
return v___x_110_;
}
else
{
return v_suppressElabErrors_97_;
}
}
}
case 1:
{
lean_object* v_pre_111_; 
v_pre_111_ = lean_ctor_get(v_pre_100_, 0);
if (lean_obj_tag(v_pre_111_) == 0)
{
lean_object* v_str_112_; lean_object* v_str_113_; lean_object* v_str_114_; lean_object* v___x_115_; uint8_t v___x_116_; 
v_str_112_ = lean_ctor_get(v_x_98_, 1);
v_str_113_ = lean_ctor_get(v_pre_99_, 1);
v_str_114_ = lean_ctor_get(v_pre_100_, 1);
v___x_115_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___lam__0___closed__2));
v___x_116_ = lean_string_dec_eq(v_str_114_, v___x_115_);
if (v___x_116_ == 0)
{
return v___x_116_;
}
else
{
lean_object* v___x_117_; uint8_t v___x_118_; 
v___x_117_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___lam__0___closed__3));
v___x_118_ = lean_string_dec_eq(v_str_113_, v___x_117_);
if (v___x_118_ == 0)
{
return v___x_118_;
}
else
{
lean_object* v___x_119_; uint8_t v___x_120_; 
v___x_119_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___lam__0___closed__4));
v___x_120_ = lean_string_dec_eq(v_str_112_, v___x_119_);
if (v___x_120_ == 0)
{
return v___x_120_;
}
else
{
return v_suppressElabErrors_97_;
}
}
}
}
else
{
uint8_t v___x_121_; 
v___x_121_ = 0;
return v___x_121_;
}
}
default: 
{
uint8_t v___x_122_; 
v___x_122_ = 0;
return v___x_122_;
}
}
}
case 0:
{
lean_object* v_str_123_; lean_object* v___x_124_; uint8_t v___x_125_; 
v_str_123_ = lean_ctor_get(v_x_98_, 1);
v___x_124_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___lam__0___closed__5));
v___x_125_ = lean_string_dec_eq(v_str_123_, v___x_124_);
if (v___x_125_ == 0)
{
return v___x_125_;
}
else
{
return v_suppressElabErrors_97_;
}
}
default: 
{
uint8_t v___x_126_; 
v___x_126_ = 0;
return v___x_126_;
}
}
}
else
{
uint8_t v___x_127_; 
v___x_127_ = 0;
return v___x_127_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___lam__0___boxed(lean_object* v_suppressElabErrors_128_, lean_object* v_x_129_){
_start:
{
uint8_t v_suppressElabErrors_boxed_130_; uint8_t v_res_131_; lean_object* v_r_132_; 
v_suppressElabErrors_boxed_130_ = lean_unbox(v_suppressElabErrors_128_);
v_res_131_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___lam__0(v_suppressElabErrors_boxed_130_, v_x_129_);
lean_dec(v_x_129_);
v_r_132_ = lean_box(v_res_131_);
return v_r_132_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg(lean_object* v_ref_134_, lean_object* v_msgData_135_, uint8_t v_severity_136_, uint8_t v_isSilent_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_){
_start:
{
lean_object* v___y_144_; lean_object* v___y_145_; lean_object* v___y_146_; uint8_t v___y_147_; lean_object* v___y_148_; uint8_t v___y_149_; lean_object* v___y_150_; lean_object* v_toCold_151_; lean_object* v___y_152_; lean_object* v___y_181_; lean_object* v___y_182_; lean_object* v___y_183_; uint8_t v___y_184_; uint8_t v___y_185_; uint8_t v___y_186_; lean_object* v___y_187_; lean_object* v___y_188_; lean_object* v___y_202_; uint8_t v___y_203_; lean_object* v___y_204_; uint8_t v___y_205_; uint8_t v___y_206_; lean_object* v___y_207_; lean_object* v___y_208_; uint8_t v___y_212_; uint8_t v___y_213_; uint8_t v___x_223_; uint8_t v___y_225_; uint8_t v___x_231_; 
v___x_223_ = 2;
v___x_231_ = l_Lean_instBEqMessageSeverity_beq(v_severity_136_, v___x_223_);
if (v___x_231_ == 0)
{
v___y_225_ = v___x_231_;
goto v___jp_224_;
}
else
{
uint8_t v___x_232_; 
lean_inc_ref(v_msgData_135_);
v___x_232_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_135_);
if (v___x_232_ == 0)
{
v___y_225_ = v___x_232_;
goto v___jp_224_;
}
else
{
lean_object* v___x_233_; uint8_t v_tag_234_; 
lean_dec_ref(v_msgData_135_);
v___x_233_ = lean_box(0);
v_tag_234_ = 0;
struct lean_results_1 _res = {v___x_233_, v_tag_234_};
return _res;
}
}
v___jp_143_:
{
lean_object* v_currNamespace_153_; lean_object* v_openDecls_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v_env_159_; lean_object* v_nextMacroScope_160_; lean_object* v_ngen_161_; lean_object* v_auxDeclNGen_162_; lean_object* v_traceState_163_; lean_object* v_cache_164_; lean_object* v_recordedDeps_165_; lean_object* v_messages_166_; lean_object* v_infoState_167_; lean_object* v_snapshotTasks_168_; lean_object* v___x_170_; uint8_t v_isShared_171_; uint8_t v_isSharedCheck_179_; 
v_currNamespace_153_ = lean_ctor_get(v_toCold_151_, 4);
v_openDecls_154_ = lean_ctor_get(v_toCold_151_, 5);
lean_inc(v_openDecls_154_);
lean_inc(v_currNamespace_153_);
v___x_155_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_155_, 0, v_currNamespace_153_);
lean_ctor_set(v___x_155_, 1, v_openDecls_154_);
v___x_156_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_156_, 0, v___x_155_);
lean_ctor_set(v___x_156_, 1, v___y_150_);
lean_inc_ref(v___y_148_);
lean_inc_ref(v___y_145_);
v___x_157_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_157_, 0, v___y_145_);
lean_ctor_set(v___x_157_, 1, v___y_144_);
lean_ctor_set(v___x_157_, 2, v___y_146_);
lean_ctor_set(v___x_157_, 3, v___y_148_);
lean_ctor_set(v___x_157_, 4, v___x_156_);
lean_ctor_set_uint8(v___x_157_, sizeof(void*)*5, v___y_147_);
lean_ctor_set_uint8(v___x_157_, sizeof(void*)*5 + 1, v___y_149_);
lean_ctor_set_uint8(v___x_157_, sizeof(void*)*5 + 2, v_isSilent_137_);
v___x_158_ = lean_st_ref_take(v___y_152_);
v_env_159_ = lean_ctor_get(v___x_158_, 0);
v_nextMacroScope_160_ = lean_ctor_get(v___x_158_, 1);
v_ngen_161_ = lean_ctor_get(v___x_158_, 2);
v_auxDeclNGen_162_ = lean_ctor_get(v___x_158_, 3);
v_traceState_163_ = lean_ctor_get(v___x_158_, 4);
v_cache_164_ = lean_ctor_get(v___x_158_, 5);
v_recordedDeps_165_ = lean_ctor_get(v___x_158_, 6);
v_messages_166_ = lean_ctor_get(v___x_158_, 7);
v_infoState_167_ = lean_ctor_get(v___x_158_, 8);
v_snapshotTasks_168_ = lean_ctor_get(v___x_158_, 9);
v_isSharedCheck_179_ = !lean_is_exclusive(v___x_158_);
if (v_isSharedCheck_179_ == 0)
{
v___x_170_ = v___x_158_;
v_isShared_171_ = v_isSharedCheck_179_;
goto v_resetjp_169_;
}
else
{
lean_inc(v_snapshotTasks_168_);
lean_inc(v_infoState_167_);
lean_inc(v_messages_166_);
lean_inc(v_recordedDeps_165_);
lean_inc(v_cache_164_);
lean_inc(v_traceState_163_);
lean_inc(v_auxDeclNGen_162_);
lean_inc(v_ngen_161_);
lean_inc(v_nextMacroScope_160_);
lean_inc(v_env_159_);
lean_dec(v___x_158_);
v___x_170_ = lean_box(0);
v_isShared_171_ = v_isSharedCheck_179_;
goto v_resetjp_169_;
}
v_resetjp_169_:
{
lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_175_; 
v___x_172_ = lean_box(0);
v___x_173_ = l_Lean_MessageLog_add(v___x_157_, v_messages_166_);
if (v_isShared_171_ == 0)
{
lean_ctor_set(v___x_170_, 7, v___x_173_);
v___x_175_ = v___x_170_;
goto v_reusejp_174_;
}
else
{
lean_object* v_reuseFailAlloc_178_; 
v_reuseFailAlloc_178_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_178_, 0, v_env_159_);
lean_ctor_set(v_reuseFailAlloc_178_, 1, v_nextMacroScope_160_);
lean_ctor_set(v_reuseFailAlloc_178_, 2, v_ngen_161_);
lean_ctor_set(v_reuseFailAlloc_178_, 3, v_auxDeclNGen_162_);
lean_ctor_set(v_reuseFailAlloc_178_, 4, v_traceState_163_);
lean_ctor_set(v_reuseFailAlloc_178_, 5, v_cache_164_);
lean_ctor_set(v_reuseFailAlloc_178_, 6, v_recordedDeps_165_);
lean_ctor_set(v_reuseFailAlloc_178_, 7, v___x_173_);
lean_ctor_set(v_reuseFailAlloc_178_, 8, v_infoState_167_);
lean_ctor_set(v_reuseFailAlloc_178_, 9, v_snapshotTasks_168_);
v___x_175_ = v_reuseFailAlloc_178_;
goto v_reusejp_174_;
}
v_reusejp_174_:
{
lean_object* v___x_176_; uint8_t v_tag_177_; 
v___x_176_ = lean_st_ref_put(v___y_152_, v___x_175_);
v_tag_177_ = 0;
struct lean_results_1 _res = {v___x_172_, v_tag_177_};
return _res;
}
}
}
v___jp_180_:
{
lean_object* v_fileName_189_; lean_object* v_fileMap_190_; lean_object* v___x_191_; lean_object* v___y_192_; uint8_t v___y_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; 
v_fileName_189_ = lean_ctor_get(v___y_187_, 0);
v_fileMap_190_ = lean_ctor_get(v___y_187_, 1);
v___x_191_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_135_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5_spec__6(v___x_191_, v___y_138_, v___y_139_, v___y_140_, v___y_141_);
v___y_192_ = _res.v0;
v___y_193_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_190_, 2);
v___x_194_ = l_Lean_FileMap_toPosition(v_fileMap_190_, v___y_183_);
lean_dec(v___y_183_);
v___x_195_ = l_Lean_FileMap_toPosition(v_fileMap_190_, v___y_188_);
lean_dec(v___y_188_);
v___x_196_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_196_, 0, v___x_195_);
v___x_197_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___closed__0));
if (v___y_184_ == 0)
{
lean_dec_ref(v___y_181_);
v___y_144_ = v___x_194_;
v___y_145_ = v_fileName_189_;
v___y_146_ = v___x_196_;
v___y_147_ = v___y_185_;
v___y_148_ = v___x_197_;
v___y_149_ = v___y_186_;
v___y_150_ = v___y_192_;
v_toCold_151_ = v___y_182_;
v___y_152_ = v___y_141_;
goto v___jp_143_;
}
else
{
uint8_t v___x_198_; 
lean_inc(v___y_192_);
v___x_198_ = l_Lean_MessageData_hasTag(v___y_181_, v___y_192_);
if (v___x_198_ == 0)
{
lean_object* v___x_199_; uint8_t v_tag_200_; 
lean_dec_ref_known(v___x_196_, 1);
lean_dec_ref(v___x_194_);
lean_dec(v___y_192_);
v___x_199_ = lean_box(0);
v_tag_200_ = 0;
struct lean_results_1 _res = {v___x_199_, v_tag_200_};
return _res;
}
else
{
v___y_144_ = v___x_194_;
v___y_145_ = v_fileName_189_;
v___y_146_ = v___x_196_;
v___y_147_ = v___y_185_;
v___y_148_ = v___x_197_;
v___y_149_ = v___y_186_;
v___y_150_ = v___y_192_;
v_toCold_151_ = v___y_182_;
v___y_152_ = v___y_141_;
goto v___jp_143_;
}
}
}
v___jp_201_:
{
lean_object* v___x_209_; 
v___x_209_ = l_Lean_Syntax_getTailPos_x3f(v___y_207_, v___y_205_);
lean_dec(v___y_207_);
if (!lean_is_scalar(v___x_209_))
{
lean_object* v_val_210_; 
v_val_210_ = lean_ctor_get(v___x_209_, 0);
lean_inc(v_val_210_);
lean_dec_ref_known(v___x_209_, 1);
v___y_181_ = v___y_202_;
v___y_182_ = v___y_204_;
v___y_183_ = v___y_208_;
v___y_184_ = v___y_203_;
v___y_185_ = v___y_205_;
v___y_186_ = v___y_206_;
v___y_187_ = v___y_204_;
v___y_188_ = v_val_210_;
goto v___jp_180_;
}
else
{
lean_inc(v___y_208_);
v___y_181_ = v___y_202_;
v___y_182_ = v___y_204_;
v___y_183_ = v___y_208_;
v___y_184_ = v___y_203_;
v___y_185_ = v___y_205_;
v___y_186_ = v___y_206_;
v___y_187_ = v___y_204_;
v___y_188_ = v___y_208_;
goto v___jp_180_;
}
}
v___jp_211_:
{
lean_object* v_toCold_214_; lean_object* v_ref_215_; uint8_t v_suppressElabErrors_216_; lean_object* v___x_217_; lean_object* v___f_218_; lean_object* v_ref_219_; lean_object* v___x_220_; 
v_toCold_214_ = lean_ctor_get(v___y_140_, 0);
v_ref_215_ = lean_ctor_get(v___y_140_, 2);
v_suppressElabErrors_216_ = lean_ctor_get_uint8(v___y_140_, sizeof(void*)*3 + 2);
v___x_217_ = lean_box(v_suppressElabErrors_216_);
v___f_218_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_218_, 0, v___x_217_);
v_ref_219_ = l_Lean_replaceRef(v_ref_134_, v_ref_215_);
v___x_220_ = l_Lean_Syntax_getPos_x3f(v_ref_219_, v___y_212_);
if (!lean_is_scalar(v___x_220_))
{
lean_object* v_val_222_; 
v_val_222_ = lean_ctor_get(v___x_220_, 0);
lean_inc(v_val_222_);
lean_dec_ref_known(v___x_220_, 1);
v___y_202_ = v___f_218_;
v___y_203_ = v_suppressElabErrors_216_;
v___y_204_ = v_toCold_214_;
v___y_205_ = v___y_212_;
v___y_206_ = v___y_213_;
v___y_207_ = v_ref_219_;
v___y_208_ = v_val_222_;
goto v___jp_201_;
}
else
{
lean_object* v___x_221_; 
v___x_221_ = lean_unsigned_to_nat(0u);
v___y_202_ = v___f_218_;
v___y_203_ = v_suppressElabErrors_216_;
v___y_204_ = v_toCold_214_;
v___y_205_ = v___y_212_;
v___y_206_ = v___y_213_;
v___y_207_ = v_ref_219_;
v___y_208_ = v___x_221_;
goto v___jp_201_;
}
}
v___jp_224_:
{
uint8_t v___x_226_; uint8_t v___x_227_; 
v___x_226_ = 1;
v___x_227_ = l_Lean_instBEqMessageSeverity_beq(v_severity_136_, v___x_226_);
if (v___x_227_ == 0)
{
v___y_212_ = v___y_225_;
v___y_213_ = v_severity_136_;
goto v___jp_211_;
}
else
{
lean_object* v___x_228_; lean_object* v___x_229_; uint8_t v___x_230_; 
v___x_228_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_140_);
v___x_229_ = l_Lean_warningAsError;
v___x_230_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5_spec__7(v___x_228_, v___x_229_);
lean_dec_ref(v___x_228_);
if (v___x_230_ == 0)
{
v___y_212_ = v___y_225_;
v___y_213_ = v_severity_136_;
goto v___jp_211_;
}
else
{
v___y_212_ = v___y_225_;
v___y_213_ = v___x_223_;
goto v___jp_211_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg___boxed(lean_object* v_ref_235_, lean_object* v_msgData_236_, lean_object* v_severity_237_, lean_object* v_isSilent_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_){
_start:
{
uint8_t v_severity_boxed_244_; uint8_t v_isSilent_boxed_245_; lean_object* v_res_246_; 
v_severity_boxed_244_ = lean_unbox(v_severity_237_);
v_isSilent_boxed_245_ = lean_unbox(v_isSilent_238_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg(v_ref_235_, v_msgData_236_, v_severity_boxed_244_, v_isSilent_boxed_245_, v___y_239_, v___y_240_, v___y_241_, v___y_242_);
v_res_246_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_246_, 0, _res.v0);
}
lean_dec(v___y_242_);
lean_dec_ref(v___y_241_);
lean_dec(v___y_240_);
lean_dec_ref(v___y_239_);
lean_dec(v_ref_235_);
return v_res_246_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3(lean_object* v_ref_247_, lean_object* v_msgData_248_, lean_object* v___y_249_, lean_object* v___y_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_){
_start:
{
uint8_t v___x_258_; uint8_t v___x_259_; 
v___x_258_ = 1;
v___x_259_ = 0;
return l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg(v_ref_247_, v_msgData_248_, v___x_258_, v___x_259_, v___y_253_, v___y_254_, v___y_255_, v___y_256_);
}
}
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3___boxed(lean_object* v_ref_262_, lean_object* v_msgData_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_, lean_object* v___y_267_, lean_object* v___y_268_, lean_object* v___y_269_, lean_object* v___y_270_, lean_object* v___y_271_, lean_object* v___y_272_){
_start:
{
lean_object* v_res_273_; 
{
struct lean_results_1 _res = l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3(v_ref_262_, v_msgData_263_, v___y_264_, v___y_265_, v___y_266_, v___y_267_, v___y_268_, v___y_269_, v___y_270_, v___y_271_);
v_res_273_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_273_, 0, _res.v0);
}
lean_dec(v___y_271_);
lean_dec_ref(v___y_270_);
lean_dec(v___y_269_);
lean_dec_ref(v___y_268_);
lean_dec(v___y_267_);
lean_dec_ref(v___y_266_);
lean_dec(v___y_265_);
lean_dec_ref(v___y_264_);
lean_dec(v_ref_262_);
return v_res_273_;
}
}
static lean_object* _init_l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1___closed__1(void){
_start:
{
lean_object* v___x_275_; lean_object* v___x_276_; 
v___x_275_ = ((lean_object*)(l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1___closed__0));
v___x_276_ = l_Lean_stringToMessageData(v___x_275_);
return v___x_276_;
}
}
static lean_object* _init_l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1___closed__3(void){
_start:
{
lean_object* v___x_278_; lean_object* v___x_279_; 
v___x_278_ = ((lean_object*)(l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1___closed__2));
v___x_279_ = l_Lean_stringToMessageData(v___x_278_);
return v___x_279_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1(lean_object* v_linterOption_280_, lean_object* v_stx_281_, lean_object* v_msg_282_, lean_object* v___y_283_, lean_object* v___y_284_, lean_object* v___y_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_){
_start:
{
lean_object* v_name_292_; lean_object* v___x_294_; uint8_t v_isShared_295_; uint8_t v_isSharedCheck_311_; 
v_name_292_ = lean_ctor_get(v_linterOption_280_, 0);
v_isSharedCheck_311_ = !lean_is_exclusive(v_linterOption_280_);
if (v_isSharedCheck_311_ == 0)
{
lean_object* v_unused_312_; 
v_unused_312_ = lean_ctor_get(v_linterOption_280_, 1);
lean_dec(v_unused_312_);
v___x_294_ = v_linterOption_280_;
v_isShared_295_ = v_isSharedCheck_311_;
goto v_resetjp_293_;
}
else
{
lean_inc(v_name_292_);
lean_dec(v_linterOption_280_);
v___x_294_ = lean_box(0);
v_isShared_295_ = v_isSharedCheck_311_;
goto v_resetjp_293_;
}
v_resetjp_293_:
{
lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_299_; 
v___x_296_ = lean_obj_once(&l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1___closed__1, &l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1___closed__1_once, _init_l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1___closed__1);
lean_inc(v_name_292_);
v___x_297_ = l_Lean_MessageData_ofName(v_name_292_);
if (v_isShared_295_ == 0)
{
lean_ctor_set_tag(v___x_294_, 8);
lean_ctor_set(v___x_294_, 1, v___x_297_);
lean_ctor_set(v___x_294_, 0, v___x_296_);
v___x_299_ = v___x_294_;
goto v_reusejp_298_;
}
else
{
lean_object* v_reuseFailAlloc_310_; 
v_reuseFailAlloc_310_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_310_, 0, v___x_296_);
lean_ctor_set(v_reuseFailAlloc_310_, 1, v___x_297_);
v___x_299_ = v_reuseFailAlloc_310_;
goto v_reusejp_298_;
}
v_reusejp_298_:
{
lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v_disable_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___y_308_; uint8_t v___y_309_; 
v___x_300_ = lean_obj_once(&l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1___closed__3, &l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1___closed__3_once, _init_l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1___closed__3);
v___x_301_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_301_, 0, v___x_299_);
lean_ctor_set(v___x_301_, 1, v___x_300_);
v_disable_302_ = l_Lean_MessageData_note(v___x_301_);
v___x_303_ = l_Lean_Linter_linterMessageTag;
v___x_304_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_304_, 0, v_msg_282_);
lean_ctor_set(v___x_304_, 1, v_disable_302_);
v___x_305_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_305_, 0, v___x_303_);
lean_ctor_set(v___x_305_, 1, v___x_304_);
v___x_306_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_306_, 0, v_name_292_);
lean_ctor_set(v___x_306_, 1, v___x_305_);
lean_inc(v_stx_281_);
v___x_307_ = lean_alloc_ctor(12, 2, 0);
lean_ctor_set(v___x_307_, 0, v_stx_281_);
lean_ctor_set(v___x_307_, 1, v___x_306_);
{
struct lean_results_1 _res = l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3(v_stx_281_, v___x_307_, v___y_283_, v___y_284_, v___y_285_, v___y_286_, v___y_287_, v___y_288_, v___y_289_, v___y_290_);
v___y_308_ = _res.v0;
v___y_309_ = _res.v1;
}
lean_dec(v_stx_281_);
struct lean_results_1 _res = {v___y_308_, v___y_309_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1___boxed(lean_object* v_linterOption_313_, lean_object* v_stx_314_, lean_object* v_msg_315_, lean_object* v___y_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_){
_start:
{
lean_object* v_res_325_; 
{
struct lean_results_1 _res = l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1(v_linterOption_313_, v_stx_314_, v_msg_315_, v___y_316_, v___y_317_, v___y_318_, v___y_319_, v___y_320_, v___y_321_, v___y_322_, v___y_323_);
v_res_325_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_325_, 0, _res.v0);
}
lean_dec(v___y_323_);
lean_dec_ref(v___y_322_);
lean_dec(v___y_321_);
lean_dec_ref(v___y_320_);
lean_dec(v___y_319_);
lean_dec_ref(v___y_318_);
lean_dec(v___y_317_);
lean_dec_ref(v___y_316_);
return v_res_325_;
}
}
static lean_object* _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__0_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_326_; lean_object* v___x_327_; 
v___x_326_ = l_Lean_Linter_instInhabitedLinterSetsState_default;
v___x_327_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_326_);
return v___x_327_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__0_spec__1___redArg(lean_object* v_o_328_, lean_object* v___y_329_){
_start:
{
lean_object* v___x_331_; lean_object* v_env_332_; lean_object* v___x_333_; lean_object* v_toEnvExtension_334_; lean_object* v_asyncMode_335_; lean_object* v___x_336_; uint8_t v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v_state_340_; lean_object* v_merged_341_; lean_object* v___x_343_; uint8_t v_isShared_344_; uint8_t v_isSharedCheck_349_; 
v___x_331_ = lean_st_ref_get(v___y_329_);
v_env_332_ = lean_ctor_get(v___x_331_, 0);
lean_inc_ref(v_env_332_);
lean_dec(v___x_331_);
v___x_333_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_334_ = lean_ctor_get(v___x_333_, 0);
v_asyncMode_335_ = lean_ctor_get(v_toEnvExtension_334_, 2);
v___x_336_ = lean_box(0);
v___x_337_ = 0;
v___x_338_ = lean_obj_once(&l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__0_spec__1___redArg___closed__0, &l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__0_spec__1___redArg___closed__0_once, _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__0_spec__1___redArg___closed__0);
v___x_339_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_338_, v_toEnvExtension_334_, v_env_332_, v_asyncMode_335_, v___x_336_, v___x_337_);
lean_dec_ref(v_env_332_);
v_state_340_ = lean_ctor_get(v___x_339_, 1);
lean_inc(v_state_340_);
lean_dec(v___x_339_);
v_merged_341_ = lean_ctor_get(v_state_340_, 0);
v_isSharedCheck_349_ = !lean_is_exclusive(v_state_340_);
if (v_isSharedCheck_349_ == 0)
{
lean_object* v_unused_350_; 
v_unused_350_ = lean_ctor_get(v_state_340_, 1);
lean_dec(v_unused_350_);
v___x_343_ = v_state_340_;
v_isShared_344_ = v_isSharedCheck_349_;
goto v_resetjp_342_;
}
else
{
lean_inc(v_merged_341_);
lean_dec(v_state_340_);
v___x_343_ = lean_box(0);
v_isShared_344_ = v_isSharedCheck_349_;
goto v_resetjp_342_;
}
v_resetjp_342_:
{
lean_object* v___x_346_; 
if (v_isShared_344_ == 0)
{
lean_ctor_set(v___x_343_, 1, v_merged_341_);
lean_ctor_set(v___x_343_, 0, v_o_328_);
v___x_346_ = v___x_343_;
goto v_reusejp_345_;
}
else
{
lean_object* v_reuseFailAlloc_348_; 
v_reuseFailAlloc_348_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_348_, 0, v_o_328_);
lean_ctor_set(v_reuseFailAlloc_348_, 1, v_merged_341_);
v___x_346_ = v_reuseFailAlloc_348_;
goto v_reusejp_345_;
}
v_reusejp_345_:
{
uint8_t v_tag_347_; 
v_tag_347_ = 0;
struct lean_results_1 _res = {v___x_346_, v_tag_347_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_o_351_, lean_object* v___y_352_, lean_object* v___y_353_){
_start:
{
lean_object* v_res_354_; 
{
struct lean_results_1 _res = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__0_spec__1___redArg(v_o_351_, v___y_352_);
v_res_354_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_354_, 0, _res.v0);
}
lean_dec(v___y_352_);
return v_res_354_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_getLinterOptions___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__0(lean_object* v___y_355_, lean_object* v___y_356_, lean_object* v___y_357_, lean_object* v___y_358_, lean_object* v___y_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_){
_start:
{
lean_object* v___x_364_; 
v___x_364_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_361_);
return l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__0_spec__1___redArg(v___x_364_, v___y_362_);
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__0___boxed(lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_, lean_object* v___y_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_){
_start:
{
lean_object* v_res_376_; 
{
struct lean_results_1 _res = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__0(v___y_367_, v___y_368_, v___y_369_, v___y_370_, v___y_371_, v___y_372_, v___y_373_, v___y_374_);
v_res_376_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_376_, 0, _res.v0);
}
lean_dec(v___y_374_);
lean_dec_ref(v___y_373_);
lean_dec(v___y_372_);
lean_dec_ref(v___y_371_);
lean_dec(v___y_370_);
lean_dec_ref(v___y_369_);
lean_dec(v___y_368_);
lean_dec_ref(v___y_367_);
return v_res_376_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0(lean_object* v_linterOption_377_, lean_object* v_stx_378_, lean_object* v_msg_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_){
_start:
{
lean_object* v___y_389_; uint8_t v___y_390_; uint8_t v___x_391_; 
{
struct lean_results_1 _res = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__0(v___y_380_, v___y_381_, v___y_382_, v___y_383_, v___y_384_, v___y_385_, v___y_386_, v___y_387_);
v___y_389_ = _res.v0;
v___y_390_ = _res.v1;
}
v___x_391_ = l_Lean_Linter_getLinterValue(v_linterOption_377_, v___y_389_);
lean_dec(v___y_389_);
if (v___x_391_ == 0)
{
lean_object* v___x_392_; uint8_t v_tag_393_; 
lean_dec_ref(v_msg_379_);
lean_dec(v_stx_378_);
lean_dec_ref(v_linterOption_377_);
v___x_392_ = lean_box(0);
v_tag_393_ = 0;
struct lean_results_1 _res = {v___x_392_, v_tag_393_};
return _res;
}
else
{
return l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1(v_linterOption_377_, v_stx_378_, v_msg_379_, v___y_380_, v___y_381_, v___y_382_, v___y_383_, v___y_384_, v___y_385_, v___y_386_, v___y_387_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0___boxed(lean_object* v_linterOption_396_, lean_object* v_stx_397_, lean_object* v_msg_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_){
_start:
{
lean_object* v_res_408_; 
{
struct lean_results_1 _res = l_Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0(v_linterOption_396_, v_stx_397_, v_msg_398_, v___y_399_, v___y_400_, v___y_401_, v___y_402_, v___y_403_, v___y_404_, v___y_405_, v___y_406_);
v_res_408_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_408_, 0, _res.v0);
}
lean_dec(v___y_406_);
lean_dec_ref(v___y_405_);
lean_dec(v___y_404_);
lean_dec_ref(v___y_403_);
lean_dec(v___y_402_);
lean_dec_ref(v___y_401_);
lean_dec(v___y_400_);
lean_dec_ref(v___y_399_);
return v_res_408_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_410_; lean_object* v___x_411_; 
v___x_410_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__1___redArg___closed__0));
v___x_411_ = l_Lean_stringToMessageData(v___x_410_);
return v___x_411_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__1___redArg(lean_object* v_upperBound_412_, lean_object* v_fvars_413_, lean_object* v_ids_414_, lean_object* v_a_415_, lean_object* v_b_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_, lean_object* v___y_421_, lean_object* v___y_422_, lean_object* v___y_423_, lean_object* v___y_424_){
_start:
{
lean_object* v_a_427_; uint8_t v___x_432_; 
v___x_432_ = lean_nat_dec_lt(v_a_415_, v_upperBound_412_);
if (v___x_432_ == 0)
{
uint8_t v_tag_433_; 
lean_dec(v_a_415_);
v_tag_433_ = 0;
struct lean_results_1 _res = {v_b_416_, v_tag_433_};
return _res;
}
else
{
lean_object* v___x_434_; lean_object* v___x_435_; uint8_t v___x_436_; 
v___x_434_ = lean_box(0);
v___x_435_ = lean_array_get_size(v_fvars_413_);
v___x_436_ = lean_nat_dec_lt(v_a_415_, v___x_435_);
if (v___x_436_ == 0)
{
lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___y_440_; uint8_t v___y_441_; 
v___x_437_ = l_Lean_Elab_Tactic_linter_tactic_unusedName;
v___x_438_ = lean_array_fget_borrowed(v_ids_414_, v_a_415_);
v___x_439_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__1___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__1___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__1___redArg___closed__1);
lean_inc(v___x_438_);
{
struct lean_results_1 _res = l_Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0(v___x_437_, v___x_438_, v___x_439_, v___y_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_, v___y_423_, v___y_424_);
v___y_440_ = _res.v0;
v___y_441_ = _res.v1;
}
if (v___y_441_ == 0)
{
lean_dec(v___y_440_);
v_a_427_ = v___x_434_;
goto v___jp_426_;
}
else
{
lean_dec(v_a_415_);
struct lean_results_1 _res = {v___y_440_, v___y_441_};
return _res;
}
}
else
{
lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___y_445_; uint8_t v___y_446_; 
v___x_442_ = lean_array_fget_borrowed(v_ids_414_, v_a_415_);
v___x_443_ = lean_array_fget_borrowed(v_fvars_413_, v_a_415_);
lean_inc(v___x_443_);
v___x_444_ = l_Lean_mkFVar(v___x_443_);
lean_inc(v___x_442_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_addLocalVarInfo(v___x_442_, v___x_444_, v___y_419_, v___y_420_, v___y_421_, v___y_422_, v___y_423_, v___y_424_);
v___y_445_ = _res.v0;
v___y_446_ = _res.v1;
}
if (v___y_446_ == 0)
{
lean_dec(v___y_445_);
v_a_427_ = v___x_434_;
goto v___jp_426_;
}
else
{
lean_dec(v_a_415_);
struct lean_results_1 _res = {v___y_445_, v___y_446_};
return _res;
}
}
}
v___jp_426_:
{
lean_object* v___x_428_; lean_object* v___x_429_; 
v___x_428_ = lean_unsigned_to_nat(1u);
v___x_429_ = lean_nat_add(v_a_415_, v___x_428_);
lean_dec(v_a_415_);
v_a_415_ = v___x_429_;
v_b_416_ = v_a_427_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__1___redArg___boxed(lean_object* v_upperBound_447_, lean_object* v_fvars_448_, lean_object* v_ids_449_, lean_object* v_a_450_, lean_object* v_b_451_, lean_object* v___y_452_, lean_object* v___y_453_, lean_object* v___y_454_, lean_object* v___y_455_, lean_object* v___y_456_, lean_object* v___y_457_, lean_object* v___y_458_, lean_object* v___y_459_, lean_object* v___y_460_){
_start:
{
lean_object* v_res_461_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__1___redArg(v_upperBound_447_, v_fvars_448_, v_ids_449_, v_a_450_, v_b_451_, v___y_452_, v___y_453_, v___y_454_, v___y_455_, v___y_456_, v___y_457_, v___y_458_, v___y_459_);
v_res_461_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_461_, 0, _res.v0);
}
lean_dec(v___y_459_);
lean_dec_ref(v___y_458_);
lean_dec(v___y_457_);
lean_dec_ref(v___y_456_);
lean_dec(v___y_455_);
lean_dec_ref(v___y_454_);
lean_dec(v___y_453_);
lean_dec_ref(v___y_452_);
lean_dec_ref(v_ids_449_);
lean_dec_ref(v_fvars_448_);
lean_dec(v_upperBound_447_);
return v_res_461_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_extractLetsAddVarInfo___lam__0(lean_object* v___x_462_, lean_object* v_fvars_463_, lean_object* v_ids_464_, lean_object* v___x_465_, lean_object* v___y_466_, lean_object* v___y_467_, lean_object* v___y_468_, lean_object* v___y_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_){
_start:
{
lean_object* v___x_475_; lean_object* v___y_476_; uint8_t v___y_477_; 
v___x_475_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__1___redArg(v___x_462_, v_fvars_463_, v_ids_464_, v___x_475_, v___x_465_, v___y_466_, v___y_467_, v___y_468_, v___y_469_, v___y_470_, v___y_471_, v___y_472_, v___y_473_);
v___y_476_ = _res.v0;
v___y_477_ = _res.v1;
}
if (v___y_477_ == 0)
{
uint8_t v_tag_478_; 
lean_dec(v___y_476_);
v_tag_478_ = 0;
struct lean_results_1 _res = {v___x_465_, v_tag_478_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_476_, v___y_477_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_extractLetsAddVarInfo___lam__0___boxed(lean_object* v___x_479_, lean_object* v_fvars_480_, lean_object* v_ids_481_, lean_object* v___x_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_, lean_object* v___y_491_){
_start:
{
lean_object* v_res_492_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_extractLetsAddVarInfo___lam__0(v___x_479_, v_fvars_480_, v_ids_481_, v___x_482_, v___y_483_, v___y_484_, v___y_485_, v___y_486_, v___y_487_, v___y_488_, v___y_489_, v___y_490_);
v_res_492_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_492_, 0, _res.v0);
}
lean_dec(v___y_490_);
lean_dec_ref(v___y_489_);
lean_dec(v___y_488_);
lean_dec_ref(v___y_487_);
lean_dec(v___y_486_);
lean_dec_ref(v___y_485_);
lean_dec(v___y_484_);
lean_dec_ref(v___y_483_);
lean_dec_ref(v_ids_481_);
lean_dec_ref(v_fvars_480_);
lean_dec(v___x_479_);
return v_res_492_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_extractLetsAddVarInfo(lean_object* v_ids_493_, lean_object* v_fvars_494_, lean_object* v_a_495_, lean_object* v_a_496_, lean_object* v_a_497_, lean_object* v_a_498_, lean_object* v_a_499_, lean_object* v_a_500_, lean_object* v_a_501_, lean_object* v_a_502_){
_start:
{
lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___f_506_; 
v___x_504_ = lean_array_get_size(v_ids_493_);
v___x_505_ = lean_box(0);
v___f_506_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_extractLetsAddVarInfo___lam__0___boxed), 13, 4);
lean_closure_set(v___f_506_, 0, v___x_504_);
lean_closure_set(v___f_506_, 1, v_fvars_494_);
lean_closure_set(v___f_506_, 2, v_ids_493_);
lean_closure_set(v___f_506_, 3, v___x_505_);
return l_Lean_Elab_Tactic_withMainContext___redArg(v___f_506_, v_a_495_, v_a_496_, v_a_497_, v_a_498_, v_a_499_, v_a_500_, v_a_501_, v_a_502_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_extractLetsAddVarInfo___boxed(lean_object* v_ids_509_, lean_object* v_fvars_510_, lean_object* v_a_511_, lean_object* v_a_512_, lean_object* v_a_513_, lean_object* v_a_514_, lean_object* v_a_515_, lean_object* v_a_516_, lean_object* v_a_517_, lean_object* v_a_518_, lean_object* v_a_519_){
_start:
{
lean_object* v_res_520_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_extractLetsAddVarInfo(v_ids_509_, v_fvars_510_, v_a_511_, v_a_512_, v_a_513_, v_a_514_, v_a_515_, v_a_516_, v_a_517_, v_a_518_);
v_res_520_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_520_, 0, _res.v0);
}
lean_dec(v_a_518_);
lean_dec_ref(v_a_517_);
lean_dec(v_a_516_);
lean_dec_ref(v_a_515_);
lean_dec(v_a_514_);
lean_dec_ref(v_a_513_);
lean_dec(v_a_512_);
lean_dec_ref(v_a_511_);
return v_res_520_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__1(lean_object* v_upperBound_521_, lean_object* v_fvars_522_, lean_object* v_ids_523_, lean_object* v_inst_524_, lean_object* v_R_525_, lean_object* v_a_526_, lean_object* v_b_527_, lean_object* v_c_528_, lean_object* v___y_529_, lean_object* v___y_530_, lean_object* v___y_531_, lean_object* v___y_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__1___redArg(v_upperBound_521_, v_fvars_522_, v_ids_523_, v_a_526_, v_b_527_, v___y_529_, v___y_530_, v___y_531_, v___y_532_, v___y_533_, v___y_534_, v___y_535_, v___y_536_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__1___boxed(lean_object** _args){
lean_object* v_upperBound_540_ = _args[0];
lean_object* v_fvars_541_ = _args[1];
lean_object* v_ids_542_ = _args[2];
lean_object* v_inst_543_ = _args[3];
lean_object* v_R_544_ = _args[4];
lean_object* v_a_545_ = _args[5];
lean_object* v_b_546_ = _args[6];
lean_object* v_c_547_ = _args[7];
lean_object* v___y_548_ = _args[8];
lean_object* v___y_549_ = _args[9];
lean_object* v___y_550_ = _args[10];
lean_object* v___y_551_ = _args[11];
lean_object* v___y_552_ = _args[12];
lean_object* v___y_553_ = _args[13];
lean_object* v___y_554_ = _args[14];
lean_object* v___y_555_ = _args[15];
lean_object* v___y_556_ = _args[16];
_start:
{
lean_object* v_res_557_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__1(v_upperBound_540_, v_fvars_541_, v_ids_542_, v_inst_543_, v_R_544_, v_a_545_, v_b_546_, v_c_547_, v___y_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_, v___y_553_, v___y_554_, v___y_555_);
v_res_557_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_557_, 0, _res.v0);
}
lean_dec(v___y_555_);
lean_dec_ref(v___y_554_);
lean_dec(v___y_553_);
lean_dec_ref(v___y_552_);
lean_dec(v___y_551_);
lean_dec_ref(v___y_550_);
lean_dec(v___y_549_);
lean_dec_ref(v___y_548_);
lean_dec_ref(v_ids_542_);
lean_dec_ref(v_fvars_541_);
lean_dec(v_upperBound_540_);
return v_res_557_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__0_spec__1(lean_object* v_o_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_, lean_object* v___y_562_, lean_object* v___y_563_, lean_object* v___y_564_, lean_object* v___y_565_, lean_object* v___y_566_){
_start:
{
return l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__0_spec__1___redArg(v_o_558_, v___y_566_);
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__0_spec__1___boxed(lean_object* v_o_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_, lean_object* v___y_577_, lean_object* v___y_578_, lean_object* v___y_579_){
_start:
{
lean_object* v_res_580_; 
{
struct lean_results_1 _res = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__0_spec__1(v_o_570_, v___y_571_, v___y_572_, v___y_573_, v___y_574_, v___y_575_, v___y_576_, v___y_577_, v___y_578_);
v_res_580_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_580_, 0, _res.v0);
}
lean_dec(v___y_578_);
lean_dec_ref(v___y_577_);
lean_dec(v___y_576_);
lean_dec_ref(v___y_575_);
lean_dec(v___y_574_);
lean_dec_ref(v___y_573_);
lean_dec(v___y_572_);
lean_dec_ref(v___y_571_);
return v_res_580_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5(lean_object* v_ref_581_, lean_object* v_msgData_582_, uint8_t v_severity_583_, uint8_t v_isSilent_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_, lean_object* v___y_591_, lean_object* v___y_592_){
_start:
{
return l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___redArg(v_ref_581_, v_msgData_582_, v_severity_583_, v_isSilent_584_, v___y_589_, v___y_590_, v___y_591_, v___y_592_);
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5___boxed(lean_object* v_ref_596_, lean_object* v_msgData_597_, lean_object* v_severity_598_, lean_object* v_isSilent_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_){
_start:
{
uint8_t v_severity_boxed_609_; uint8_t v_isSilent_boxed_610_; lean_object* v_res_611_; 
v_severity_boxed_609_ = lean_unbox(v_severity_598_);
v_isSilent_boxed_610_ = lean_unbox(v_isSilent_599_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5(v_ref_596_, v_msgData_597_, v_severity_boxed_609_, v_isSilent_boxed_610_, v___y_600_, v___y_601_, v___y_602_, v___y_603_, v___y_604_, v___y_605_, v___y_606_, v___y_607_);
v_res_611_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_611_, 0, _res.v0);
}
lean_dec(v___y_607_);
lean_dec_ref(v___y_606_);
lean_dec(v___y_605_);
lean_dec_ref(v___y_604_);
lean_dec(v___y_603_);
lean_dec_ref(v___y_602_);
lean_dec(v___y_601_);
lean_dec_ref(v___y_600_);
lean_dec(v_ref_596_);
return v_res_611_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; 
v___x_612_ = lean_box(0);
v___x_613_ = l_Lean_Elab_ConfigEval_unsupportedExprExceptionId;
v___x_614_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_614_, 0, v___x_613_);
lean_ctor_set(v___x_614_, 1, v___x_612_);
return v___x_614_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__0___redArg(){
_start:
{
lean_object* v___x_616_; uint8_t v_tag_617_; 
v___x_616_ = lean_obj_once(&l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__0___redArg___closed__0, &l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__0___redArg___closed__0);
v_tag_617_ = 1;
struct lean_results_1 _res = {v___x_616_, v_tag_617_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__0___redArg___boxed(lean_object* v___y_618_){
_start:
{
lean_object* v_res_619_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__0___redArg();
v_res_619_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_619_, 0, _res.v0);
}
return v_res_619_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__0(lean_object* v_00_u03b1_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_){
_start:
{
return l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__0___boxed(lean_object* v_00_u03b1_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_, lean_object* v___y_632_, lean_object* v___y_633_){
_start:
{
lean_object* v_res_634_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__0(v_00_u03b1_628_, v___y_629_, v___y_630_, v___y_631_, v___y_632_);
v_res_634_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_634_, 0, _res.v0);
}
lean_dec(v___y_632_);
lean_dec_ref(v___y_631_);
lean_dec(v___y_630_);
lean_dec_ref(v___y_629_);
return v_res_634_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__1___redArg(lean_object* v_msg_635_, lean_object* v___y_636_, lean_object* v___y_637_, lean_object* v___y_638_, lean_object* v___y_639_){
_start:
{
lean_object* v_ref_641_; lean_object* v___y_642_; uint8_t v___y_643_; lean_object* v___x_644_; uint8_t v_tag_645_; 
v_ref_641_ = lean_ctor_get(v___y_638_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5_spec__6(v_msg_635_, v___y_636_, v___y_637_, v___y_638_, v___y_639_);
v___y_642_ = _res.v0;
v___y_643_ = _res.v1;
}
lean_inc(v_ref_641_);
v___x_644_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_644_, 0, v_ref_641_);
lean_ctor_set(v___x_644_, 1, v___y_642_);
v_tag_645_ = 1;
struct lean_results_1 _res = {v___x_644_, v_tag_645_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__1___redArg___boxed(lean_object* v_msg_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_){
_start:
{
lean_object* v_res_652_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__1___redArg(v_msg_646_, v___y_647_, v___y_648_, v___y_649_, v___y_650_);
v_res_652_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_652_, 0, _res.v0);
}
lean_dec(v___y_650_);
lean_dec_ref(v___y_649_);
lean_dec(v___y_648_);
lean_dec_ref(v___y_647_);
return v_res_652_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___lam__0___closed__2(void){
_start:
{
lean_object* v___x_655_; lean_object* v___x_656_; 
v___x_655_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___lam__0___closed__1));
v___x_656_ = l_Lean_stringToMessageData(v___x_655_);
return v___x_656_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___lam__0(lean_object* v___x_657_, lean_object* v_ctor_658_, lean_object* v_args_659_, lean_object* v___y_660_, lean_object* v___y_661_, lean_object* v___y_662_, lean_object* v___y_663_){
_start:
{
lean_object* v___x_734_; uint8_t v___x_735_; 
v___x_734_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___lam__0___closed__0));
v___x_735_ = lean_string_dec_eq(v_ctor_658_, v___x_734_);
if (v___x_735_ == 0)
{
return l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__0___redArg();
}
else
{
lean_object* v___x_738_; lean_object* v___x_739_; uint8_t v___x_740_; 
v___x_738_ = lean_array_get_size(v_args_659_);
v___x_739_ = lean_unsigned_to_nat(11u);
v___x_740_ = lean_nat_dec_eq(v___x_738_, v___x_739_);
if (v___x_740_ == 0)
{
lean_object* v___x_741_; lean_object* v___y_742_; uint8_t v___y_743_; uint8_t v_tag_744_; 
v___x_741_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___lam__0___closed__2, &l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___lam__0___closed__2_once, _init_l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___lam__0___closed__2);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__1___redArg(v___x_741_, v___y_660_, v___y_661_, v___y_662_, v___y_663_);
v___y_742_ = _res.v0;
v___y_743_ = _res.v1;
}
v_tag_744_ = 1;
struct lean_results_1 _res = {v___y_742_, v_tag_744_};
return _res;
}
else
{
goto v___jp_665_;
}
}
v___jp_665_:
{
lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___y_668_; uint8_t v___y_669_; 
v___x_666_ = lean_unsigned_to_nat(0u);
v___x_667_ = lean_array_get_borrowed(v___x_657_, v_args_659_, v___x_666_);
lean_inc(v___x_667_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(v___x_667_, v___y_660_, v___y_661_, v___y_662_, v___y_663_);
v___y_668_ = _res.v0;
v___y_669_ = _res.v1;
}
if (v___y_669_ == 0)
{
lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___y_672_; uint8_t v___y_673_; 
v___x_670_ = lean_unsigned_to_nat(1u);
v___x_671_ = lean_array_get_borrowed(v___x_657_, v_args_659_, v___x_670_);
lean_inc(v___x_671_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(v___x_671_, v___y_660_, v___y_661_, v___y_662_, v___y_663_);
v___y_672_ = _res.v0;
v___y_673_ = _res.v1;
}
if (v___y_673_ == 0)
{
lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___y_676_; uint8_t v___y_677_; 
v___x_674_ = lean_unsigned_to_nat(2u);
v___x_675_ = lean_array_get_borrowed(v___x_657_, v_args_659_, v___x_674_);
lean_inc(v___x_675_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(v___x_675_, v___y_660_, v___y_661_, v___y_662_, v___y_663_);
v___y_676_ = _res.v0;
v___y_677_ = _res.v1;
}
if (v___y_677_ == 0)
{
lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___y_680_; uint8_t v___y_681_; 
v___x_678_ = lean_unsigned_to_nat(3u);
v___x_679_ = lean_array_get_borrowed(v___x_657_, v_args_659_, v___x_678_);
lean_inc(v___x_679_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(v___x_679_, v___y_660_, v___y_661_, v___y_662_, v___y_663_);
v___y_680_ = _res.v0;
v___y_681_ = _res.v1;
}
if (v___y_681_ == 0)
{
lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___y_684_; uint8_t v___y_685_; 
v___x_682_ = lean_unsigned_to_nat(4u);
v___x_683_ = lean_array_get_borrowed(v___x_657_, v_args_659_, v___x_682_);
lean_inc(v___x_683_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(v___x_683_, v___y_660_, v___y_661_, v___y_662_, v___y_663_);
v___y_684_ = _res.v0;
v___y_685_ = _res.v1;
}
if (v___y_685_ == 0)
{
lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v___y_688_; uint8_t v___y_689_; 
v___x_686_ = lean_unsigned_to_nat(5u);
v___x_687_ = lean_array_get_borrowed(v___x_657_, v_args_659_, v___x_686_);
lean_inc(v___x_687_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(v___x_687_, v___y_660_, v___y_661_, v___y_662_, v___y_663_);
v___y_688_ = _res.v0;
v___y_689_ = _res.v1;
}
if (v___y_689_ == 0)
{
lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___y_692_; uint8_t v___y_693_; 
v___x_690_ = lean_unsigned_to_nat(6u);
v___x_691_ = lean_array_get_borrowed(v___x_657_, v_args_659_, v___x_690_);
lean_inc(v___x_691_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(v___x_691_, v___y_660_, v___y_661_, v___y_662_, v___y_663_);
v___y_692_ = _res.v0;
v___y_693_ = _res.v1;
}
if (v___y_693_ == 0)
{
lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___y_696_; uint8_t v___y_697_; 
v___x_694_ = lean_unsigned_to_nat(7u);
v___x_695_ = lean_array_get_borrowed(v___x_657_, v_args_659_, v___x_694_);
lean_inc(v___x_695_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(v___x_695_, v___y_660_, v___y_661_, v___y_662_, v___y_663_);
v___y_696_ = _res.v0;
v___y_697_ = _res.v1;
}
if (v___y_697_ == 0)
{
lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___y_700_; uint8_t v___y_701_; 
v___x_698_ = lean_unsigned_to_nat(8u);
v___x_699_ = lean_array_get_borrowed(v___x_657_, v_args_659_, v___x_698_);
lean_inc(v___x_699_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(v___x_699_, v___y_660_, v___y_661_, v___y_662_, v___y_663_);
v___y_700_ = _res.v0;
v___y_701_ = _res.v1;
}
if (v___y_701_ == 0)
{
lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___y_704_; uint8_t v___y_705_; 
v___x_702_ = lean_unsigned_to_nat(9u);
v___x_703_ = lean_array_get_borrowed(v___x_657_, v_args_659_, v___x_702_);
lean_inc(v___x_703_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(v___x_703_, v___y_660_, v___y_661_, v___y_662_, v___y_663_);
v___y_704_ = _res.v0;
v___y_705_ = _res.v1;
}
if (v___y_705_ == 0)
{
lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___y_708_; uint8_t v___y_709_; 
v___x_706_ = lean_unsigned_to_nat(10u);
v___x_707_ = lean_array_get_borrowed(v___x_657_, v_args_659_, v___x_706_);
lean_inc(v___x_707_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(v___x_707_, v___y_660_, v___y_661_, v___y_662_, v___y_663_);
v___y_708_ = _res.v0;
v___y_709_ = _res.v1;
}
if (v___y_709_ == 0)
{
lean_object* v___x_710_; uint8_t v___x_711_; uint8_t v___x_712_; uint8_t v___x_713_; uint8_t v___x_714_; uint8_t v___x_715_; uint8_t v___x_716_; uint8_t v___x_717_; uint8_t v___x_718_; uint8_t v___x_719_; uint8_t v___x_720_; uint8_t v___x_721_; uint8_t v_tag_722_; 
v___x_710_ = lean_alloc_ctor(0, 0, 11);
v___x_711_ = lean_unbox(v___y_668_);
lean_dec(v___y_668_);
lean_ctor_set_uint8(v___x_710_, 0, v___x_711_);
v___x_712_ = lean_unbox(v___y_672_);
lean_dec(v___y_672_);
lean_ctor_set_uint8(v___x_710_, 1, v___x_712_);
v___x_713_ = lean_unbox(v___y_676_);
lean_dec(v___y_676_);
lean_ctor_set_uint8(v___x_710_, 2, v___x_713_);
v___x_714_ = lean_unbox(v___y_680_);
lean_dec(v___y_680_);
lean_ctor_set_uint8(v___x_710_, 3, v___x_714_);
v___x_715_ = lean_unbox(v___y_684_);
lean_dec(v___y_684_);
lean_ctor_set_uint8(v___x_710_, 4, v___x_715_);
v___x_716_ = lean_unbox(v___y_688_);
lean_dec(v___y_688_);
lean_ctor_set_uint8(v___x_710_, 5, v___x_716_);
v___x_717_ = lean_unbox(v___y_692_);
lean_dec(v___y_692_);
lean_ctor_set_uint8(v___x_710_, 6, v___x_717_);
v___x_718_ = lean_unbox(v___y_696_);
lean_dec(v___y_696_);
lean_ctor_set_uint8(v___x_710_, 7, v___x_718_);
v___x_719_ = lean_unbox(v___y_700_);
lean_dec(v___y_700_);
lean_ctor_set_uint8(v___x_710_, 8, v___x_719_);
v___x_720_ = lean_unbox(v___y_704_);
lean_dec(v___y_704_);
lean_ctor_set_uint8(v___x_710_, 9, v___x_720_);
v___x_721_ = lean_unbox(v___y_708_);
lean_dec(v___y_708_);
lean_ctor_set_uint8(v___x_710_, 10, v___x_721_);
v_tag_722_ = 0;
struct lean_results_1 _res = {v___x_710_, v_tag_722_};
return _res;
}
else
{
uint8_t v_tag_723_; 
lean_dec(v___y_704_);
lean_dec(v___y_700_);
lean_dec(v___y_696_);
lean_dec(v___y_692_);
lean_dec(v___y_688_);
lean_dec(v___y_684_);
lean_dec(v___y_680_);
lean_dec(v___y_676_);
lean_dec(v___y_672_);
lean_dec(v___y_668_);
v_tag_723_ = 1;
struct lean_results_1 _res = {v___y_708_, v_tag_723_};
return _res;
}
}
else
{
uint8_t v_tag_724_; 
lean_dec(v___y_700_);
lean_dec(v___y_696_);
lean_dec(v___y_692_);
lean_dec(v___y_688_);
lean_dec(v___y_684_);
lean_dec(v___y_680_);
lean_dec(v___y_676_);
lean_dec(v___y_672_);
lean_dec(v___y_668_);
v_tag_724_ = 1;
struct lean_results_1 _res = {v___y_704_, v_tag_724_};
return _res;
}
}
else
{
uint8_t v_tag_725_; 
lean_dec(v___y_696_);
lean_dec(v___y_692_);
lean_dec(v___y_688_);
lean_dec(v___y_684_);
lean_dec(v___y_680_);
lean_dec(v___y_676_);
lean_dec(v___y_672_);
lean_dec(v___y_668_);
v_tag_725_ = 1;
struct lean_results_1 _res = {v___y_700_, v_tag_725_};
return _res;
}
}
else
{
uint8_t v_tag_726_; 
lean_dec(v___y_692_);
lean_dec(v___y_688_);
lean_dec(v___y_684_);
lean_dec(v___y_680_);
lean_dec(v___y_676_);
lean_dec(v___y_672_);
lean_dec(v___y_668_);
v_tag_726_ = 1;
struct lean_results_1 _res = {v___y_696_, v_tag_726_};
return _res;
}
}
else
{
uint8_t v_tag_727_; 
lean_dec(v___y_688_);
lean_dec(v___y_684_);
lean_dec(v___y_680_);
lean_dec(v___y_676_);
lean_dec(v___y_672_);
lean_dec(v___y_668_);
v_tag_727_ = 1;
struct lean_results_1 _res = {v___y_692_, v_tag_727_};
return _res;
}
}
else
{
uint8_t v_tag_728_; 
lean_dec(v___y_684_);
lean_dec(v___y_680_);
lean_dec(v___y_676_);
lean_dec(v___y_672_);
lean_dec(v___y_668_);
v_tag_728_ = 1;
struct lean_results_1 _res = {v___y_688_, v_tag_728_};
return _res;
}
}
else
{
uint8_t v_tag_729_; 
lean_dec(v___y_680_);
lean_dec(v___y_676_);
lean_dec(v___y_672_);
lean_dec(v___y_668_);
v_tag_729_ = 1;
struct lean_results_1 _res = {v___y_684_, v_tag_729_};
return _res;
}
}
else
{
uint8_t v_tag_730_; 
lean_dec(v___y_676_);
lean_dec(v___y_672_);
lean_dec(v___y_668_);
v_tag_730_ = 1;
struct lean_results_1 _res = {v___y_680_, v_tag_730_};
return _res;
}
}
else
{
uint8_t v_tag_731_; 
lean_dec(v___y_672_);
lean_dec(v___y_668_);
v_tag_731_ = 1;
struct lean_results_1 _res = {v___y_676_, v_tag_731_};
return _res;
}
}
else
{
uint8_t v_tag_732_; 
lean_dec(v___y_668_);
v_tag_732_ = 1;
struct lean_results_1 _res = {v___y_672_, v_tag_732_};
return _res;
}
}
else
{
uint8_t v_tag_733_; 
v_tag_733_ = 1;
struct lean_results_1 _res = {v___y_668_, v_tag_733_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___lam__0___boxed(lean_object* v___x_745_, lean_object* v_ctor_746_, lean_object* v_args_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_, lean_object* v___y_752_){
_start:
{
lean_object* v_res_753_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___lam__0(v___x_745_, v_ctor_746_, v_args_747_, v___y_748_, v___y_749_, v___y_750_, v___y_751_);
v_res_753_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_753_, 0, _res.v0);
}
lean_dec(v___y_751_);
lean_dec_ref(v___y_750_);
lean_dec(v___y_749_);
lean_dec_ref(v___y_748_);
lean_dec_ref(v_args_747_);
lean_dec_ref(v_ctor_746_);
lean_dec_ref(v___x_745_);
return v_res_753_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__0(void){
_start:
{
lean_object* v___x_754_; lean_object* v___f_755_; 
v___x_754_ = l_Lean_instInhabitedExpr;
v___f_755_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___lam__0___boxed), 8, 1);
lean_closure_set(v___f_755_, 0, v___x_754_);
return v___f_755_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr(lean_object* v_a_762_, lean_object* v_a_763_, lean_object* v_a_764_, lean_object* v_a_765_, lean_object* v_a_766_){
_start:
{
lean_object* v___f_768_; lean_object* v___x_769_; 
v___f_768_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__0, &l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__0_once, _init_l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__0);
v___x_769_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__3));
return l_Lean_Elab_ConfigEval_EvalExpr_withSimpleEvalExpr___redArg(v___x_769_, v___f_768_, v_a_762_, v_a_763_, v_a_764_, v_a_765_, v_a_766_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___boxed(lean_object* v_a_772_, lean_object* v_a_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_, lean_object* v_a_777_){
_start:
{
lean_object* v_res_778_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr(v_a_772_, v_a_773_, v_a_774_, v_a_775_, v_a_776_);
v_res_778_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_778_, 0, _res.v0);
}
lean_dec(v_a_776_);
lean_dec_ref(v_a_775_);
lean_dec(v_a_774_);
lean_dec_ref(v_a_773_);
return v_res_778_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__1(lean_object* v_00_u03b1_779_, lean_object* v_msg_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__1___redArg(v_msg_780_, v___y_781_, v___y_782_, v___y_783_, v___y_784_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__1___boxed(lean_object* v_00_u03b1_788_, lean_object* v_msg_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_){
_start:
{
lean_object* v_res_795_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__1(v_00_u03b1_788_, v_msg_789_, v___y_790_, v___y_791_, v___y_792_, v___y_793_);
v_res_795_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_795_, 0, _res.v0);
}
lean_dec(v___y_793_);
lean_dec_ref(v___y_792_);
lean_dec(v___y_791_);
lean_dec_ref(v___y_790_);
return v_res_795_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig___closed__1(void){
_start:
{
lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; 
v___x_797_ = lean_box(0);
v___x_798_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__3));
v___x_799_ = l_Lean_Expr_const___override(v___x_798_, v___x_797_);
return v___x_799_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig___closed__2(void){
_start:
{
lean_object* v___x_800_; lean_object* v___x_801_; 
v___x_800_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig___closed__1, &l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig___closed__1_once, _init_l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig___closed__1);
v___x_801_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_801_, 0, v___x_800_);
return v___x_801_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig___closed__3(void){
_start:
{
lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; 
v___x_802_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig___closed__2, &l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig___closed__2_once, _init_l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig___closed__2);
v___x_803_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig___closed__0));
v___x_804_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_804_, 0, v___x_803_);
lean_ctor_set(v___x_804_, 1, v___x_802_);
return v___x_804_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig(void){
_start:
{
lean_object* v___x_805_; 
v___x_805_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig___closed__3, &l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig___closed__3_once, _init_l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig___closed__3);
return v___x_805_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__0___redArg(lean_object* v_e_806_, lean_object* v___y_807_){
_start:
{
uint8_t v___x_809_; 
v___x_809_ = l_Lean_Expr_hasMVar(v_e_806_);
if (v___x_809_ == 0)
{
uint8_t v_tag_810_; 
v_tag_810_ = 0;
struct lean_results_1 _res = {v_e_806_, v_tag_810_};
return _res;
}
else
{
lean_object* v___x_811_; lean_object* v_mctx_812_; lean_object* v___x_813_; lean_object* v_fst_814_; lean_object* v_snd_815_; lean_object* v___x_816_; lean_object* v_cache_817_; lean_object* v_zetaDeltaFVarIds_818_; lean_object* v_postponed_819_; lean_object* v_diag_820_; lean_object* v___x_822_; uint8_t v_isShared_823_; uint8_t v_isSharedCheck_829_; 
v___x_811_ = lean_st_ref_get(v___y_807_);
v_mctx_812_ = lean_ctor_get(v___x_811_, 0);
lean_inc_ref(v_mctx_812_);
lean_dec(v___x_811_);
v___x_813_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_806_, v_mctx_812_);
v_fst_814_ = lean_ctor_get(v___x_813_, 0);
lean_inc(v_fst_814_);
v_snd_815_ = lean_ctor_get(v___x_813_, 1);
lean_inc(v_snd_815_);
lean_dec_ref(v___x_813_);
v___x_816_ = lean_st_ref_take(v___y_807_);
v_cache_817_ = lean_ctor_get(v___x_816_, 1);
v_zetaDeltaFVarIds_818_ = lean_ctor_get(v___x_816_, 2);
v_postponed_819_ = lean_ctor_get(v___x_816_, 3);
v_diag_820_ = lean_ctor_get(v___x_816_, 4);
v_isSharedCheck_829_ = !lean_is_exclusive(v___x_816_);
if (v_isSharedCheck_829_ == 0)
{
lean_object* v_unused_830_; 
v_unused_830_ = lean_ctor_get(v___x_816_, 0);
lean_dec(v_unused_830_);
v___x_822_ = v___x_816_;
v_isShared_823_ = v_isSharedCheck_829_;
goto v_resetjp_821_;
}
else
{
lean_inc(v_diag_820_);
lean_inc(v_postponed_819_);
lean_inc(v_zetaDeltaFVarIds_818_);
lean_inc(v_cache_817_);
lean_dec(v___x_816_);
v___x_822_ = lean_box(0);
v_isShared_823_ = v_isSharedCheck_829_;
goto v_resetjp_821_;
}
v_resetjp_821_:
{
lean_object* v___x_825_; 
if (v_isShared_823_ == 0)
{
lean_ctor_set(v___x_822_, 0, v_snd_815_);
v___x_825_ = v___x_822_;
goto v_reusejp_824_;
}
else
{
lean_object* v_reuseFailAlloc_828_; 
v_reuseFailAlloc_828_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_828_, 0, v_snd_815_);
lean_ctor_set(v_reuseFailAlloc_828_, 1, v_cache_817_);
lean_ctor_set(v_reuseFailAlloc_828_, 2, v_zetaDeltaFVarIds_818_);
lean_ctor_set(v_reuseFailAlloc_828_, 3, v_postponed_819_);
lean_ctor_set(v_reuseFailAlloc_828_, 4, v_diag_820_);
v___x_825_ = v_reuseFailAlloc_828_;
goto v_reusejp_824_;
}
v_reusejp_824_:
{
lean_object* v___x_826_; uint8_t v_tag_827_; 
v___x_826_ = lean_st_ref_put(v___y_807_, v___x_825_);
v_tag_827_ = 0;
struct lean_results_1 _res = {v_fst_814_, v_tag_827_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__0___redArg___boxed(lean_object* v_e_831_, lean_object* v___y_832_, lean_object* v___y_833_){
_start:
{
lean_object* v_res_834_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__0___redArg(v_e_831_, v___y_832_);
v_res_834_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_834_, 0, _res.v0);
}
lean_dec(v___y_832_);
return v_res_834_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__4(lean_object* v_x_842_, lean_object* v_x_843_){
_start:
{
if (!lean_is_scalar(v_x_843_))
{
lean_object* v_head_844_; lean_object* v_tail_845_; lean_object* v___x_847_; uint8_t v_isShared_848_; uint8_t v_isSharedCheck_867_; 
v_head_844_ = lean_ctor_get(v_x_843_, 0);
v_tail_845_ = lean_ctor_get(v_x_843_, 1);
v_isSharedCheck_867_ = !lean_is_exclusive(v_x_843_);
if (v_isSharedCheck_867_ == 0)
{
v___x_847_ = v_x_843_;
v_isShared_848_ = v_isSharedCheck_867_;
goto v_resetjp_846_;
}
else
{
lean_inc(v_tail_845_);
lean_inc(v_head_844_);
lean_dec(v_x_843_);
v___x_847_ = lean_box(0);
v_isShared_848_ = v_isSharedCheck_867_;
goto v_resetjp_846_;
}
v_resetjp_846_:
{
lean_object* v_before_849_; lean_object* v___x_851_; uint8_t v_isShared_852_; uint8_t v_isSharedCheck_865_; 
v_before_849_ = lean_ctor_get(v_head_844_, 0);
v_isSharedCheck_865_ = !lean_is_exclusive(v_head_844_);
if (v_isSharedCheck_865_ == 0)
{
lean_object* v_unused_866_; 
v_unused_866_ = lean_ctor_get(v_head_844_, 1);
lean_dec(v_unused_866_);
v___x_851_ = v_head_844_;
v_isShared_852_ = v_isSharedCheck_865_;
goto v_resetjp_850_;
}
else
{
lean_inc(v_before_849_);
lean_dec(v_head_844_);
v___x_851_ = lean_box(0);
v_isShared_852_ = v_isSharedCheck_865_;
goto v_resetjp_850_;
}
v_resetjp_850_:
{
lean_object* v___x_853_; lean_object* v___x_855_; 
v___x_853_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__4___closed__0));
if (v_isShared_852_ == 0)
{
lean_ctor_set_tag(v___x_851_, 8);
lean_ctor_set(v___x_851_, 1, v___x_853_);
lean_ctor_set(v___x_851_, 0, v_x_842_);
v___x_855_ = v___x_851_;
goto v_reusejp_854_;
}
else
{
lean_object* v_reuseFailAlloc_864_; 
v_reuseFailAlloc_864_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_864_, 0, v_x_842_);
lean_ctor_set(v_reuseFailAlloc_864_, 1, v___x_853_);
v___x_855_ = v_reuseFailAlloc_864_;
goto v_reusejp_854_;
}
v_reusejp_854_:
{
lean_object* v___x_856_; lean_object* v___x_858_; 
v___x_856_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__4___closed__3));
if (v_isShared_848_ == 0)
{
lean_ctor_set_tag(v___x_847_, 8);
lean_ctor_set(v___x_847_, 1, v___x_856_);
lean_ctor_set(v___x_847_, 0, v___x_855_);
v___x_858_ = v___x_847_;
goto v_reusejp_857_;
}
else
{
lean_object* v_reuseFailAlloc_863_; 
v_reuseFailAlloc_863_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_863_, 0, v___x_855_);
lean_ctor_set(v_reuseFailAlloc_863_, 1, v___x_856_);
v___x_858_ = v_reuseFailAlloc_863_;
goto v_reusejp_857_;
}
v_reusejp_857_:
{
lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; 
v___x_859_ = l_Lean_MessageData_ofSyntax(v_before_849_);
v___x_860_ = l_Lean_indentD(v___x_859_);
v___x_861_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_861_, 0, v___x_858_);
lean_ctor_set(v___x_861_, 1, v___x_860_);
v_x_842_ = v___x_861_;
v_x_843_ = v_tail_845_;
goto _start;
}
}
}
}
}
else
{
return v_x_842_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg(lean_object* v_msgData_873_, lean_object* v_macroStack_874_, lean_object* v___y_875_){
_start:
{
lean_object* v___x_877_; lean_object* v___x_878_; uint8_t v___x_879_; 
v___x_877_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_875_);
v___x_878_ = l_Lean_Elab_pp_macroStack;
v___x_879_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5_spec__7(v___x_877_, v___x_878_);
lean_dec_ref(v___x_877_);
if (v___x_879_ == 0)
{
uint8_t v_tag_880_; 
lean_dec(v_macroStack_874_);
v_tag_880_ = 0;
struct lean_results_1 _res = {v_msgData_873_, v_tag_880_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_874_))
{
lean_object* v_head_882_; lean_object* v_after_883_; lean_object* v___x_885_; uint8_t v_isShared_886_; uint8_t v_isSharedCheck_898_; 
v_head_882_ = lean_ctor_get(v_macroStack_874_, 0);
lean_inc(v_head_882_);
v_after_883_ = lean_ctor_get(v_head_882_, 1);
v_isSharedCheck_898_ = !lean_is_exclusive(v_head_882_);
if (v_isSharedCheck_898_ == 0)
{
lean_object* v_unused_899_; 
v_unused_899_ = lean_ctor_get(v_head_882_, 0);
lean_dec(v_unused_899_);
v___x_885_ = v_head_882_;
v_isShared_886_ = v_isSharedCheck_898_;
goto v_resetjp_884_;
}
else
{
lean_inc(v_after_883_);
lean_dec(v_head_882_);
v___x_885_ = lean_box(0);
v_isShared_886_ = v_isSharedCheck_898_;
goto v_resetjp_884_;
}
v_resetjp_884_:
{
lean_object* v___x_887_; lean_object* v___x_889_; 
v___x_887_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__4___closed__0));
if (v_isShared_886_ == 0)
{
lean_ctor_set_tag(v___x_885_, 8);
lean_ctor_set(v___x_885_, 1, v___x_887_);
lean_ctor_set(v___x_885_, 0, v_msgData_873_);
v___x_889_ = v___x_885_;
goto v_reusejp_888_;
}
else
{
lean_object* v_reuseFailAlloc_897_; 
v_reuseFailAlloc_897_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_897_, 0, v_msgData_873_);
lean_ctor_set(v_reuseFailAlloc_897_, 1, v___x_887_);
v___x_889_ = v_reuseFailAlloc_897_;
goto v_reusejp_888_;
}
v_reusejp_888_:
{
lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v_msgData_894_; lean_object* v___x_895_; uint8_t v_tag_896_; 
v___x_890_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg___closed__2));
v___x_891_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_891_, 0, v___x_889_);
lean_ctor_set(v___x_891_, 1, v___x_890_);
v___x_892_ = l_Lean_MessageData_ofSyntax(v_after_883_);
v___x_893_ = l_Lean_indentD(v___x_892_);
v_msgData_894_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_894_, 0, v___x_891_);
lean_ctor_set(v_msgData_894_, 1, v___x_893_);
v___x_895_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2_spec__4(v_msgData_894_, v_macroStack_874_);
v_tag_896_ = 0;
struct lean_results_1 _res = {v___x_895_, v_tag_896_};
return _res;
}
}
}
else
{
uint8_t v_tag_881_; 
v_tag_881_ = 0;
struct lean_results_1 _res = {v_msgData_873_, v_tag_881_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_msgData_900_, lean_object* v_macroStack_901_, lean_object* v___y_902_, lean_object* v___y_903_){
_start:
{
lean_object* v_res_904_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg(v_msgData_900_, v_macroStack_901_, v___y_902_);
v_res_904_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_904_, 0, _res.v0);
}
lean_dec_ref(v___y_902_);
return v_res_904_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1___redArg(lean_object* v_msg_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_){
_start:
{
lean_object* v_ref_913_; lean_object* v_macroStack_914_; lean_object* v___x_915_; lean_object* v___y_916_; uint8_t v___y_917_; lean_object* v___y_918_; uint8_t v___y_919_; lean_object* v___x_920_; uint8_t v_tag_921_; 
v_ref_913_ = lean_ctor_get(v___y_910_, 2);
v_macroStack_914_ = lean_ctor_get(v___y_906_, 1);
v___x_915_ = l_Lean_Elab_getBetterRef(v_ref_913_, v_macroStack_914_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5_spec__6(v_msg_905_, v___y_908_, v___y_909_, v___y_910_, v___y_911_);
v___y_916_ = _res.v0;
v___y_917_ = _res.v1;
}
lean_inc(v_macroStack_914_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg(v___y_916_, v_macroStack_914_, v___y_910_);
v___y_918_ = _res.v0;
v___y_919_ = _res.v1;
}
v___x_920_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_920_, 0, v___x_915_);
lean_ctor_set(v___x_920_, 1, v___y_918_);
v_tag_921_ = 1;
struct lean_results_1 _res = {v___x_920_, v_tag_921_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1___redArg___boxed(lean_object* v_msg_922_, lean_object* v___y_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_){
_start:
{
lean_object* v_res_930_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1___redArg(v_msg_922_, v___y_923_, v___y_924_, v___y_925_, v___y_926_, v___y_927_, v___y_928_);
v_res_930_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_930_, 0, _res.v0);
}
lean_dec(v___y_928_);
lean_dec_ref(v___y_927_);
lean_dec(v___y_926_);
lean_dec_ref(v___y_925_);
lean_dec(v___y_924_);
lean_dec_ref(v___y_923_);
return v_res_930_;
}
}
static lean_object* _init_l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; 
v___x_931_ = lean_box(0);
v___x_932_ = l_Lean_Elab_abortTermExceptionId;
v___x_933_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_933_, 0, v___x_932_);
lean_ctor_set(v___x_933_, 1, v___x_931_);
return v___x_933_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__2___redArg(){
_start:
{
lean_object* v___x_935_; uint8_t v_tag_936_; 
v___x_935_ = lean_obj_once(&l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__2___redArg___closed__0, &l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__2___redArg___closed__0_once, _init_l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__2___redArg___closed__0);
v_tag_936_ = 1;
struct lean_results_1 _res = {v___x_935_, v_tag_936_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__2___redArg___boxed(lean_object* v___y_937_){
_start:
{
lean_object* v_res_938_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__2___redArg();
v_res_938_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_938_, 0, _res.v0);
}
return v_res_938_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__1(void){
_start:
{
lean_object* v___x_940_; lean_object* v___x_941_; 
v___x_940_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__0));
v___x_941_ = l_Lean_stringToMessageData(v___x_940_);
return v___x_941_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__2(void){
_start:
{
lean_object* v___x_942_; lean_object* v___x_943_; 
v___x_942_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig___closed__1, &l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig___closed__1_once, _init_l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig___closed__1);
v___x_943_ = l_Lean_MessageData_ofExpr(v___x_942_);
return v___x_943_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__3(void){
_start:
{
lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; 
v___x_944_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__2, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__2_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__2);
v___x_945_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__1, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__1_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__1);
v___x_946_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_946_, 0, v___x_945_);
lean_ctor_set(v___x_946_, 1, v___x_944_);
return v___x_946_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__5(void){
_start:
{
lean_object* v___x_948_; lean_object* v___x_949_; 
v___x_948_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__4));
v___x_949_ = l_Lean_stringToMessageData(v___x_948_);
return v___x_949_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__6(void){
_start:
{
lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; 
v___x_950_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__5, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__5_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__5);
v___x_951_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__3, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__3_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__3);
v___x_952_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_952_, 0, v___x_951_);
lean_ctor_set(v___x_952_, 1, v___x_950_);
return v___x_952_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__8(void){
_start:
{
lean_object* v___x_954_; lean_object* v___x_955_; 
v___x_954_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__7));
v___x_955_ = l_Lean_stringToMessageData(v___x_954_);
return v___x_955_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__10(void){
_start:
{
lean_object* v___x_957_; lean_object* v___x_958_; 
v___x_957_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__9));
v___x_958_ = l_Lean_stringToMessageData(v___x_957_);
return v___x_958_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0(lean_object* v_stx_959_, lean_object* v_a_960_, lean_object* v_a_961_, lean_object* v_a_962_, lean_object* v_a_963_, lean_object* v_a_964_, lean_object* v_a_965_){
_start:
{
lean_object* v_ty_x3f_967_; uint8_t v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v_toCold_973_; lean_object* v_currRecDepth_974_; lean_object* v_ref_975_; uint16_t v_optionFlags_976_; uint8_t v_suppressElabErrors_977_; uint8_t v_checkDeprecated_978_; uint8_t v_isRecordingDeps_979_; uint8_t v___x_980_; lean_object* v_ref_981_; lean_object* v___x_982_; lean_object* v___y_983_; uint8_t v___y_984_; 
v_ty_x3f_967_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig___closed__2, &l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig___closed__2_once, _init_l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig___closed__2);
v___x_968_ = 1;
v___x_969_ = lean_box(0);
v___x_970_ = lean_box(v___x_968_);
v___x_971_ = lean_box(v___x_968_);
lean_inc(v_stx_959_);
v___x_972_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_elabTermEnsuringType___boxed), 12, 5);
lean_closure_set(v___x_972_, 0, v_stx_959_);
lean_closure_set(v___x_972_, 1, v_ty_x3f_967_);
lean_closure_set(v___x_972_, 2, v___x_970_);
lean_closure_set(v___x_972_, 3, v___x_971_);
lean_closure_set(v___x_972_, 4, v___x_969_);
v_toCold_973_ = lean_ctor_get(v_a_964_, 0);
v_currRecDepth_974_ = lean_ctor_get(v_a_964_, 1);
v_ref_975_ = lean_ctor_get(v_a_964_, 2);
v_optionFlags_976_ = lean_ctor_get_uint16(v_a_964_, sizeof(void*)*3);
v_suppressElabErrors_977_ = lean_ctor_get_uint8(v_a_964_, sizeof(void*)*3 + 2);
v_checkDeprecated_978_ = lean_ctor_get_uint8(v_a_964_, sizeof(void*)*3 + 3);
v_isRecordingDeps_979_ = lean_ctor_get_uint8(v_a_964_, sizeof(void*)*3 + 4);
v___x_980_ = 1;
v_ref_981_ = l_Lean_replaceRef(v_stx_959_, v_ref_975_);
lean_dec(v_stx_959_);
lean_inc(v_currRecDepth_974_);
lean_inc_ref(v_toCold_973_);
v___x_982_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_982_, 0, v_toCold_973_);
lean_ctor_set(v___x_982_, 1, v_currRecDepth_974_);
lean_ctor_set(v___x_982_, 2, v_ref_981_);
lean_ctor_set_uint16(v___x_982_, sizeof(void*)*3, v_optionFlags_976_);
lean_ctor_set_uint8(v___x_982_, sizeof(void*)*3 + 2, v_suppressElabErrors_977_);
lean_ctor_set_uint8(v___x_982_, sizeof(void*)*3 + 3, v_checkDeprecated_978_);
lean_ctor_set_uint8(v___x_982_, sizeof(void*)*3 + 4, v_isRecordingDeps_979_);
{
struct lean_results_1 _res = l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_box(0), v___x_972_, v___x_980_, v_a_960_, v_a_961_, v_a_962_, v_a_963_, v___x_982_, v_a_965_);
v___y_983_ = _res.v0;
v___y_984_ = _res.v1;
}
if (v___y_984_ == 0)
{
lean_object* v___y_985_; uint8_t v___y_986_; lean_object* v___y_988_; lean_object* v___y_989_; lean_object* v___y_990_; lean_object* v___y_991_; lean_object* v___y_992_; lean_object* v___y_993_; lean_object* v___y_1017_; lean_object* v___y_1018_; lean_object* v___y_1019_; lean_object* v___y_1020_; lean_object* v___y_1021_; lean_object* v___y_1022_; lean_object* v___y_1034_; lean_object* v___y_1035_; lean_object* v___y_1036_; lean_object* v___y_1037_; lean_object* v___y_1038_; lean_object* v___y_1039_; uint8_t v___x_1046_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__0___redArg(v___y_983_, v_a_963_);
v___y_985_ = _res.v0;
v___y_986_ = _res.v1;
}
v___x_1046_ = l_Lean_Expr_hasSorry(v___y_985_);
if (v___x_1046_ == 0)
{
v___y_1017_ = v_a_960_;
v___y_1018_ = v_a_961_;
v___y_1019_ = v_a_962_;
v___y_1020_ = v_a_963_;
v___y_1021_ = v___x_982_;
v___y_1022_ = v_a_965_;
goto v___jp_1016_;
}
else
{
uint8_t v___x_1047_; 
v___x_1047_ = l_Lean_Expr_hasSyntheticSorry(v___y_985_);
if (v___x_1047_ == 0)
{
v___y_1034_ = v_a_960_;
v___y_1035_ = v_a_961_;
v___y_1036_ = v_a_962_;
v___y_1037_ = v_a_963_;
v___y_1038_ = v___x_982_;
v___y_1039_ = v_a_965_;
goto v___jp_1033_;
}
else
{
lean_object* v___y_1048_; uint8_t v___y_1049_; uint8_t v_tag_1050_; 
lean_dec(v___y_985_);
lean_dec_ref_known(v___x_982_, 3);
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__2___redArg();
v___y_1048_ = _res.v0;
v___y_1049_ = _res.v1;
}
v_tag_1050_ = 1;
struct lean_results_1 _res = {v___y_1048_, v_tag_1050_};
return _res;
}
}
v___jp_987_:
{
lean_object* v___x_994_; lean_object* v___y_995_; uint8_t v___y_996_; 
v___x_994_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_inc(v___y_985_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr(v___y_985_, v___y_990_, v___y_991_, v___y_992_, v___y_993_);
v___y_995_ = _res.v0;
v___y_996_ = _res.v1;
}
if (v___y_996_ == 0)
{
lean_dec_ref(v___y_992_);
lean_dec(v___y_985_);
struct lean_results_1 _res = {v___y_995_, v___y_996_};
return _res;
}
else
{
uint8_t v___x_997_; 
v___x_997_ = l_Lean_Exception_isInterrupt(v___y_995_);
if (v___x_997_ == 0)
{
uint8_t v___x_998_; 
lean_inc(v___y_995_);
v___x_998_ = l_Lean_Exception_isRuntime(v___y_995_);
if (v___x_998_ == 0)
{
if (lean_obj_tag(v___y_995_) == 0)
{
lean_dec_ref(v___y_992_);
lean_dec(v___y_985_);
struct lean_results_1 _res = {v___y_995_, v___y_996_};
return _res;
}
else
{
lean_object* v_id_999_; uint8_t v___x_1000_; 
v_id_999_ = lean_ctor_get(v___y_995_, 0);
v___x_1000_ = l_Lean_instBEqInternalExceptionId_beq(v___x_994_, v_id_999_);
if (v___x_1000_ == 0)
{
lean_dec_ref(v___y_992_);
lean_dec(v___y_985_);
struct lean_results_1 _res = {v___y_995_, v___y_996_};
return _res;
}
else
{
lean_object* v___x_1002_; uint8_t v_isShared_1003_; uint8_t v_isSharedCheck_1013_; 
v_isSharedCheck_1013_ = !lean_is_exclusive(v___y_995_);
if (v_isSharedCheck_1013_ == 0)
{
lean_object* v_unused_1014_; lean_object* v_unused_1015_; 
v_unused_1014_ = lean_ctor_get(v___y_995_, 1);
lean_dec(v_unused_1014_);
v_unused_1015_ = lean_ctor_get(v___y_995_, 0);
lean_dec(v_unused_1015_);
v___x_1002_ = v___y_995_;
v_isShared_1003_ = v_isSharedCheck_1013_;
goto v_resetjp_1001_;
}
else
{
lean_dec(v___y_995_);
v___x_1002_ = lean_box(0);
v_isShared_1003_ = v_isSharedCheck_1013_;
goto v_resetjp_1001_;
}
v_resetjp_1001_:
{
lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1008_; 
v___x_1004_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__6, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__6_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__6);
v___x_1005_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__8, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__8_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__8);
v___x_1006_ = l_Lean_indentExpr(v___y_985_);
if (v_isShared_1003_ == 0)
{
lean_ctor_set_tag(v___x_1002_, 8);
lean_ctor_set(v___x_1002_, 1, v___x_1006_);
lean_ctor_set(v___x_1002_, 0, v___x_1005_);
v___x_1008_ = v___x_1002_;
goto v_reusejp_1007_;
}
else
{
lean_object* v_reuseFailAlloc_1012_; 
v_reuseFailAlloc_1012_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1012_, 0, v___x_1005_);
lean_ctor_set(v_reuseFailAlloc_1012_, 1, v___x_1006_);
v___x_1008_ = v_reuseFailAlloc_1012_;
goto v_reusejp_1007_;
}
v_reusejp_1007_:
{
lean_object* v___x_1009_; lean_object* v___y_1010_; uint8_t v___y_1011_; 
v___x_1009_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1009_, 0, v___x_1008_);
lean_ctor_set(v___x_1009_, 1, v___x_1004_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1___redArg(v___x_1009_, v___y_988_, v___y_989_, v___y_990_, v___y_991_, v___y_992_, v___y_993_);
v___y_1010_ = _res.v0;
v___y_1011_ = _res.v1;
}
lean_dec_ref(v___y_992_);
struct lean_results_1 _res = {v___y_1010_, v___y_1011_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v___y_992_);
lean_dec(v___y_985_);
struct lean_results_1 _res = {v___y_995_, v___y_996_};
return _res;
}
}
else
{
lean_dec_ref(v___y_992_);
lean_dec(v___y_985_);
struct lean_results_1 _res = {v___y_995_, v___y_996_};
return _res;
}
}
}
v___jp_1016_:
{
lean_object* v___y_1023_; uint8_t v___y_1024_; 
lean_inc(v___y_985_);
{
struct lean_results_1 _res = l_Lean_Meta_getMVars(v___y_985_, v___y_1019_, v___y_1020_, v___y_1021_, v___y_1022_);
v___y_1023_ = _res.v0;
v___y_1024_ = _res.v1;
}
if (v___y_1024_ == 0)
{
lean_object* v___y_1025_; uint8_t v___y_1026_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_logUnassignedUsingErrorInfos(v___y_1023_, v___x_969_, v___y_1017_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_, v___y_1022_);
v___y_1025_ = _res.v0;
v___y_1026_ = _res.v1;
}
lean_dec(v___y_1023_);
if (v___y_1026_ == 0)
{
uint8_t v___x_1027_; 
v___x_1027_ = lean_unbox(v___y_1025_);
lean_dec(v___y_1025_);
if (v___x_1027_ == 0)
{
v___y_988_ = v___y_1017_;
v___y_989_ = v___y_1018_;
v___y_990_ = v___y_1019_;
v___y_991_ = v___y_1020_;
v___y_992_ = v___y_1021_;
v___y_993_ = v___y_1022_;
goto v___jp_987_;
}
else
{
lean_object* v___y_1028_; uint8_t v___y_1029_; uint8_t v_tag_1030_; 
lean_dec_ref(v___y_1021_);
lean_dec(v___y_985_);
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__2___redArg();
v___y_1028_ = _res.v0;
v___y_1029_ = _res.v1;
}
v_tag_1030_ = 1;
struct lean_results_1 _res = {v___y_1028_, v_tag_1030_};
return _res;
}
}
else
{
uint8_t v_tag_1031_; 
lean_dec_ref(v___y_1021_);
lean_dec(v___y_985_);
v_tag_1031_ = 1;
struct lean_results_1 _res = {v___y_1025_, v_tag_1031_};
return _res;
}
}
else
{
uint8_t v_tag_1032_; 
lean_dec_ref(v___y_1021_);
lean_dec(v___y_985_);
v_tag_1032_ = 1;
struct lean_results_1 _res = {v___y_1023_, v_tag_1032_};
return _res;
}
}
v___jp_1033_:
{
lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___y_1043_; uint8_t v___y_1044_; uint8_t v_tag_1045_; 
v___x_1040_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__10, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__10_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__10);
v___x_1041_ = l_Lean_indentExpr(v___y_985_);
v___x_1042_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1042_, 0, v___x_1040_);
lean_ctor_set(v___x_1042_, 1, v___x_1041_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1___redArg(v___x_1042_, v___y_1034_, v___y_1035_, v___y_1036_, v___y_1037_, v___y_1038_, v___y_1039_);
v___y_1043_ = _res.v0;
v___y_1044_ = _res.v1;
}
lean_dec_ref(v___y_1038_);
v_tag_1045_ = 1;
struct lean_results_1 _res = {v___y_1043_, v_tag_1045_};
return _res;
}
}
else
{
uint8_t v_tag_1051_; 
lean_dec_ref_known(v___x_982_, 3);
v_tag_1051_ = 1;
struct lean_results_1 _res = {v___y_983_, v_tag_1051_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___boxed(lean_object* v_stx_1052_, lean_object* v_a_1053_, lean_object* v_a_1054_, lean_object* v_a_1055_, lean_object* v_a_1056_, lean_object* v_a_1057_, lean_object* v_a_1058_, lean_object* v_a_1059_){
_start:
{
lean_object* v_res_1060_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0(v_stx_1052_, v_a_1053_, v_a_1054_, v_a_1055_, v_a_1056_, v_a_1057_, v_a_1058_);
v_res_1060_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1060_, 0, _res.v0);
}
lean_dec(v_a_1058_);
lean_dec_ref(v_a_1057_);
lean_dec(v_a_1056_);
lean_dec_ref(v_a_1055_);
lean_dec(v_a_1054_);
lean_dec_ref(v_a_1053_);
return v_res_1060_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0(lean_object* v_config_1130_, lean_object* v_item_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_){
_start:
{
lean_object* v_item_1140_; lean_object* v___x_1144_; lean_object* v___y_1145_; uint8_t v___y_1146_; 
v___x_1144_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__3));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo(v_item_1131_, v___x_1144_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v___y_1145_ = _res.v0;
v___y_1146_ = _res.v1;
}
if (v___y_1146_ == 0)
{
uint8_t v___x_1147_; 
lean_dec(v___y_1145_);
v___x_1147_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v_item_1131_);
if (v___x_1147_ == 0)
{
lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; uint8_t v___x_1151_; 
v___x_1148_ = l_Lean_Elab_ConfigEval_ConfigItem_getRootStr(v_item_1131_);
lean_inc_ref(v_item_1131_);
v___x_1149_ = l_Lean_Elab_ConfigEval_ConfigItem_shift(v_item_1131_);
v___x_1150_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__1));
v___x_1151_ = lean_string_dec_lt(v___x_1148_, v___x_1150_);
if (v___x_1151_ == 0)
{
lean_object* v___x_1152_; uint8_t v___x_1153_; 
v___x_1152_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__2));
v___x_1153_ = lean_string_dec_lt(v___x_1148_, v___x_1152_);
if (v___x_1153_ == 0)
{
uint8_t v___x_1154_; 
v___x_1154_ = lean_string_dec_eq(v___x_1148_, v___x_1152_);
if (v___x_1154_ == 0)
{
lean_object* v___x_1155_; uint8_t v___x_1156_; 
v___x_1155_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__3));
v___x_1156_ = lean_string_dec_eq(v___x_1148_, v___x_1155_);
if (v___x_1156_ == 0)
{
lean_object* v___x_1157_; uint8_t v___x_1158_; 
v___x_1157_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__4));
v___x_1158_ = lean_string_dec_eq(v___x_1148_, v___x_1157_);
lean_dec_ref(v___x_1148_);
if (v___x_1158_ == 0)
{
lean_dec_ref(v_item_1131_);
lean_dec_ref(v_config_1130_);
v_item_1140_ = v___x_1149_;
goto v___jp_1139_;
}
else
{
lean_object* v___x_1159_; lean_object* v___y_1160_; uint8_t v___y_1161_; 
v___x_1159_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__5));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1131_, v___x_1159_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v___y_1160_ = _res.v0;
v___y_1161_ = _res.v1;
}
if (v___y_1161_ == 0)
{
uint8_t v___x_1162_; 
lean_dec(v___y_1160_);
v___x_1162_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1149_);
if (v___x_1162_ == 0)
{
lean_dec_ref(v_item_1131_);
lean_dec_ref(v_config_1130_);
v_item_1140_ = v___x_1149_;
goto v___jp_1139_;
}
else
{
lean_object* v___y_1163_; uint8_t v___y_1164_; 
lean_dec_ref(v___x_1149_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_1131_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v___y_1163_ = _res.v0;
v___y_1164_ = _res.v1;
}
if (v___y_1164_ == 0)
{
uint8_t v_proofs_1165_; uint8_t v_types_1166_; uint8_t v_implicits_1167_; uint8_t v_descend_1168_; uint8_t v_underBinder_1169_; uint8_t v_merge_1170_; uint8_t v_useContext_1171_; uint8_t v_onlyGivenNames_1172_; uint8_t v_preserveBinderNames_1173_; uint8_t v_lift_1174_; lean_object* v___x_1176_; uint8_t v_isShared_1177_; uint8_t v_isSharedCheck_1183_; 
v_proofs_1165_ = lean_ctor_get_uint8(v_config_1130_, 0);
v_types_1166_ = lean_ctor_get_uint8(v_config_1130_, 1);
v_implicits_1167_ = lean_ctor_get_uint8(v_config_1130_, 2);
v_descend_1168_ = lean_ctor_get_uint8(v_config_1130_, 3);
v_underBinder_1169_ = lean_ctor_get_uint8(v_config_1130_, 4);
v_merge_1170_ = lean_ctor_get_uint8(v_config_1130_, 6);
v_useContext_1171_ = lean_ctor_get_uint8(v_config_1130_, 7);
v_onlyGivenNames_1172_ = lean_ctor_get_uint8(v_config_1130_, 8);
v_preserveBinderNames_1173_ = lean_ctor_get_uint8(v_config_1130_, 9);
v_lift_1174_ = lean_ctor_get_uint8(v_config_1130_, 10);
v_isSharedCheck_1183_ = !lean_is_exclusive(v_config_1130_);
if (v_isSharedCheck_1183_ == 0)
{
v___x_1176_ = v_config_1130_;
v_isShared_1177_ = v_isSharedCheck_1183_;
goto v_resetjp_1175_;
}
else
{
lean_dec(v_config_1130_);
v___x_1176_ = lean_box(0);
v_isShared_1177_ = v_isSharedCheck_1183_;
goto v_resetjp_1175_;
}
v_resetjp_1175_:
{
lean_object* v___x_1179_; 
if (v_isShared_1177_ == 0)
{
v___x_1179_ = v___x_1176_;
goto v_reusejp_1178_;
}
else
{
lean_object* v_reuseFailAlloc_1182_; 
v_reuseFailAlloc_1182_ = lean_alloc_ctor(0, 0, 11);
lean_ctor_set_uint8(v_reuseFailAlloc_1182_, 0, v_proofs_1165_);
lean_ctor_set_uint8(v_reuseFailAlloc_1182_, 1, v_types_1166_);
lean_ctor_set_uint8(v_reuseFailAlloc_1182_, 2, v_implicits_1167_);
lean_ctor_set_uint8(v_reuseFailAlloc_1182_, 3, v_descend_1168_);
lean_ctor_set_uint8(v_reuseFailAlloc_1182_, 4, v_underBinder_1169_);
v___x_1179_ = v_reuseFailAlloc_1182_;
goto v_reusejp_1178_;
}
v_reusejp_1178_:
{
uint8_t v___x_1180_; uint8_t v_tag_1181_; 
v___x_1180_ = lean_unbox(v___y_1163_);
lean_dec(v___y_1163_);
lean_ctor_set_uint8(v___x_1179_, 5, v___x_1180_);
lean_ctor_set_uint8(v___x_1179_, 6, v_merge_1170_);
lean_ctor_set_uint8(v___x_1179_, 7, v_useContext_1171_);
lean_ctor_set_uint8(v___x_1179_, 8, v_onlyGivenNames_1172_);
lean_ctor_set_uint8(v___x_1179_, 9, v_preserveBinderNames_1173_);
lean_ctor_set_uint8(v___x_1179_, 10, v_lift_1174_);
v_tag_1181_ = 0;
struct lean_results_1 _res = {v___x_1179_, v_tag_1181_};
return _res;
}
}
}
else
{
uint8_t v_tag_1184_; 
lean_dec_ref(v_config_1130_);
v_tag_1184_ = 1;
struct lean_results_1 _res = {v___y_1163_, v_tag_1184_};
return _res;
}
}
}
else
{
uint8_t v_tag_1185_; 
lean_dec_ref(v___x_1149_);
lean_dec_ref(v_item_1131_);
lean_dec_ref(v_config_1130_);
v_tag_1185_ = 1;
struct lean_results_1 _res = {v___y_1160_, v_tag_1185_};
return _res;
}
}
}
else
{
lean_object* v___x_1186_; lean_object* v___y_1187_; uint8_t v___y_1188_; 
lean_dec_ref(v___x_1148_);
v___x_1186_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__6));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1131_, v___x_1186_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v___y_1187_ = _res.v0;
v___y_1188_ = _res.v1;
}
if (v___y_1188_ == 0)
{
uint8_t v___x_1189_; 
lean_dec(v___y_1187_);
v___x_1189_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1149_);
if (v___x_1189_ == 0)
{
lean_dec_ref(v_item_1131_);
lean_dec_ref(v_config_1130_);
v_item_1140_ = v___x_1149_;
goto v___jp_1139_;
}
else
{
lean_object* v___y_1190_; uint8_t v___y_1191_; 
lean_dec_ref(v___x_1149_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_1131_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v___y_1190_ = _res.v0;
v___y_1191_ = _res.v1;
}
if (v___y_1191_ == 0)
{
uint8_t v_proofs_1192_; uint8_t v_types_1193_; uint8_t v_implicits_1194_; uint8_t v_descend_1195_; uint8_t v_underBinder_1196_; uint8_t v_usedOnly_1197_; uint8_t v_merge_1198_; uint8_t v_onlyGivenNames_1199_; uint8_t v_preserveBinderNames_1200_; uint8_t v_lift_1201_; lean_object* v___x_1203_; uint8_t v_isShared_1204_; uint8_t v_isSharedCheck_1210_; 
v_proofs_1192_ = lean_ctor_get_uint8(v_config_1130_, 0);
v_types_1193_ = lean_ctor_get_uint8(v_config_1130_, 1);
v_implicits_1194_ = lean_ctor_get_uint8(v_config_1130_, 2);
v_descend_1195_ = lean_ctor_get_uint8(v_config_1130_, 3);
v_underBinder_1196_ = lean_ctor_get_uint8(v_config_1130_, 4);
v_usedOnly_1197_ = lean_ctor_get_uint8(v_config_1130_, 5);
v_merge_1198_ = lean_ctor_get_uint8(v_config_1130_, 6);
v_onlyGivenNames_1199_ = lean_ctor_get_uint8(v_config_1130_, 8);
v_preserveBinderNames_1200_ = lean_ctor_get_uint8(v_config_1130_, 9);
v_lift_1201_ = lean_ctor_get_uint8(v_config_1130_, 10);
v_isSharedCheck_1210_ = !lean_is_exclusive(v_config_1130_);
if (v_isSharedCheck_1210_ == 0)
{
v___x_1203_ = v_config_1130_;
v_isShared_1204_ = v_isSharedCheck_1210_;
goto v_resetjp_1202_;
}
else
{
lean_dec(v_config_1130_);
v___x_1203_ = lean_box(0);
v_isShared_1204_ = v_isSharedCheck_1210_;
goto v_resetjp_1202_;
}
v_resetjp_1202_:
{
lean_object* v___x_1206_; 
if (v_isShared_1204_ == 0)
{
v___x_1206_ = v___x_1203_;
goto v_reusejp_1205_;
}
else
{
lean_object* v_reuseFailAlloc_1209_; 
v_reuseFailAlloc_1209_ = lean_alloc_ctor(0, 0, 11);
lean_ctor_set_uint8(v_reuseFailAlloc_1209_, 0, v_proofs_1192_);
lean_ctor_set_uint8(v_reuseFailAlloc_1209_, 1, v_types_1193_);
lean_ctor_set_uint8(v_reuseFailAlloc_1209_, 2, v_implicits_1194_);
lean_ctor_set_uint8(v_reuseFailAlloc_1209_, 3, v_descend_1195_);
lean_ctor_set_uint8(v_reuseFailAlloc_1209_, 4, v_underBinder_1196_);
lean_ctor_set_uint8(v_reuseFailAlloc_1209_, 5, v_usedOnly_1197_);
lean_ctor_set_uint8(v_reuseFailAlloc_1209_, 6, v_merge_1198_);
v___x_1206_ = v_reuseFailAlloc_1209_;
goto v_reusejp_1205_;
}
v_reusejp_1205_:
{
uint8_t v___x_1207_; uint8_t v_tag_1208_; 
v___x_1207_ = lean_unbox(v___y_1190_);
lean_dec(v___y_1190_);
lean_ctor_set_uint8(v___x_1206_, 7, v___x_1207_);
lean_ctor_set_uint8(v___x_1206_, 8, v_onlyGivenNames_1199_);
lean_ctor_set_uint8(v___x_1206_, 9, v_preserveBinderNames_1200_);
lean_ctor_set_uint8(v___x_1206_, 10, v_lift_1201_);
v_tag_1208_ = 0;
struct lean_results_1 _res = {v___x_1206_, v_tag_1208_};
return _res;
}
}
}
else
{
uint8_t v_tag_1211_; 
lean_dec_ref(v_config_1130_);
v_tag_1211_ = 1;
struct lean_results_1 _res = {v___y_1190_, v_tag_1211_};
return _res;
}
}
}
else
{
uint8_t v_tag_1212_; 
lean_dec_ref(v___x_1149_);
lean_dec_ref(v_item_1131_);
lean_dec_ref(v_config_1130_);
v_tag_1212_ = 1;
struct lean_results_1 _res = {v___y_1187_, v_tag_1212_};
return _res;
}
}
}
else
{
lean_object* v___x_1213_; lean_object* v___y_1214_; uint8_t v___y_1215_; 
lean_dec_ref(v___x_1148_);
v___x_1213_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__7));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1131_, v___x_1213_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v___y_1214_ = _res.v0;
v___y_1215_ = _res.v1;
}
if (v___y_1215_ == 0)
{
uint8_t v___x_1216_; 
lean_dec(v___y_1214_);
v___x_1216_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1149_);
if (v___x_1216_ == 0)
{
lean_dec_ref(v_item_1131_);
lean_dec_ref(v_config_1130_);
v_item_1140_ = v___x_1149_;
goto v___jp_1139_;
}
else
{
lean_object* v___y_1217_; uint8_t v___y_1218_; 
lean_dec_ref(v___x_1149_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_1131_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v___y_1217_ = _res.v0;
v___y_1218_ = _res.v1;
}
if (v___y_1218_ == 0)
{
uint8_t v_proofs_1219_; uint8_t v_types_1220_; uint8_t v_implicits_1221_; uint8_t v_descend_1222_; uint8_t v_usedOnly_1223_; uint8_t v_merge_1224_; uint8_t v_useContext_1225_; uint8_t v_onlyGivenNames_1226_; uint8_t v_preserveBinderNames_1227_; uint8_t v_lift_1228_; lean_object* v___x_1230_; uint8_t v_isShared_1231_; uint8_t v_isSharedCheck_1237_; 
v_proofs_1219_ = lean_ctor_get_uint8(v_config_1130_, 0);
v_types_1220_ = lean_ctor_get_uint8(v_config_1130_, 1);
v_implicits_1221_ = lean_ctor_get_uint8(v_config_1130_, 2);
v_descend_1222_ = lean_ctor_get_uint8(v_config_1130_, 3);
v_usedOnly_1223_ = lean_ctor_get_uint8(v_config_1130_, 5);
v_merge_1224_ = lean_ctor_get_uint8(v_config_1130_, 6);
v_useContext_1225_ = lean_ctor_get_uint8(v_config_1130_, 7);
v_onlyGivenNames_1226_ = lean_ctor_get_uint8(v_config_1130_, 8);
v_preserveBinderNames_1227_ = lean_ctor_get_uint8(v_config_1130_, 9);
v_lift_1228_ = lean_ctor_get_uint8(v_config_1130_, 10);
v_isSharedCheck_1237_ = !lean_is_exclusive(v_config_1130_);
if (v_isSharedCheck_1237_ == 0)
{
v___x_1230_ = v_config_1130_;
v_isShared_1231_ = v_isSharedCheck_1237_;
goto v_resetjp_1229_;
}
else
{
lean_dec(v_config_1130_);
v___x_1230_ = lean_box(0);
v_isShared_1231_ = v_isSharedCheck_1237_;
goto v_resetjp_1229_;
}
v_resetjp_1229_:
{
lean_object* v___x_1233_; 
if (v_isShared_1231_ == 0)
{
v___x_1233_ = v___x_1230_;
goto v_reusejp_1232_;
}
else
{
lean_object* v_reuseFailAlloc_1236_; 
v_reuseFailAlloc_1236_ = lean_alloc_ctor(0, 0, 11);
lean_ctor_set_uint8(v_reuseFailAlloc_1236_, 0, v_proofs_1219_);
lean_ctor_set_uint8(v_reuseFailAlloc_1236_, 1, v_types_1220_);
lean_ctor_set_uint8(v_reuseFailAlloc_1236_, 2, v_implicits_1221_);
lean_ctor_set_uint8(v_reuseFailAlloc_1236_, 3, v_descend_1222_);
v___x_1233_ = v_reuseFailAlloc_1236_;
goto v_reusejp_1232_;
}
v_reusejp_1232_:
{
uint8_t v___x_1234_; uint8_t v_tag_1235_; 
v___x_1234_ = lean_unbox(v___y_1217_);
lean_dec(v___y_1217_);
lean_ctor_set_uint8(v___x_1233_, 4, v___x_1234_);
lean_ctor_set_uint8(v___x_1233_, 5, v_usedOnly_1223_);
lean_ctor_set_uint8(v___x_1233_, 6, v_merge_1224_);
lean_ctor_set_uint8(v___x_1233_, 7, v_useContext_1225_);
lean_ctor_set_uint8(v___x_1233_, 8, v_onlyGivenNames_1226_);
lean_ctor_set_uint8(v___x_1233_, 9, v_preserveBinderNames_1227_);
lean_ctor_set_uint8(v___x_1233_, 10, v_lift_1228_);
v_tag_1235_ = 0;
struct lean_results_1 _res = {v___x_1233_, v_tag_1235_};
return _res;
}
}
}
else
{
uint8_t v_tag_1238_; 
lean_dec_ref(v_config_1130_);
v_tag_1238_ = 1;
struct lean_results_1 _res = {v___y_1217_, v_tag_1238_};
return _res;
}
}
}
else
{
uint8_t v_tag_1239_; 
lean_dec_ref(v___x_1149_);
lean_dec_ref(v_item_1131_);
lean_dec_ref(v_config_1130_);
v_tag_1239_ = 1;
struct lean_results_1 _res = {v___y_1214_, v_tag_1239_};
return _res;
}
}
}
else
{
uint8_t v___x_1240_; 
v___x_1240_ = lean_string_dec_eq(v___x_1148_, v___x_1150_);
if (v___x_1240_ == 0)
{
lean_object* v___x_1241_; uint8_t v___x_1242_; 
v___x_1241_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__8));
v___x_1242_ = lean_string_dec_eq(v___x_1148_, v___x_1241_);
if (v___x_1242_ == 0)
{
lean_object* v___x_1243_; uint8_t v___x_1244_; 
v___x_1243_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__9));
v___x_1244_ = lean_string_dec_eq(v___x_1148_, v___x_1243_);
lean_dec_ref(v___x_1148_);
if (v___x_1244_ == 0)
{
lean_dec_ref(v_item_1131_);
lean_dec_ref(v_config_1130_);
v_item_1140_ = v___x_1149_;
goto v___jp_1139_;
}
else
{
lean_object* v___x_1245_; lean_object* v___y_1246_; uint8_t v___y_1247_; 
v___x_1245_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__10));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1131_, v___x_1245_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v___y_1246_ = _res.v0;
v___y_1247_ = _res.v1;
}
if (v___y_1247_ == 0)
{
uint8_t v___x_1248_; 
lean_dec(v___y_1246_);
v___x_1248_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1149_);
if (v___x_1248_ == 0)
{
lean_dec_ref(v_item_1131_);
lean_dec_ref(v_config_1130_);
v_item_1140_ = v___x_1149_;
goto v___jp_1139_;
}
else
{
lean_object* v___y_1249_; uint8_t v___y_1250_; 
lean_dec_ref(v___x_1149_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_1131_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v___y_1249_ = _res.v0;
v___y_1250_ = _res.v1;
}
if (v___y_1250_ == 0)
{
uint8_t v_proofs_1251_; uint8_t v_implicits_1252_; uint8_t v_descend_1253_; uint8_t v_underBinder_1254_; uint8_t v_usedOnly_1255_; uint8_t v_merge_1256_; uint8_t v_useContext_1257_; uint8_t v_onlyGivenNames_1258_; uint8_t v_preserveBinderNames_1259_; uint8_t v_lift_1260_; lean_object* v___x_1262_; uint8_t v_isShared_1263_; uint8_t v_isSharedCheck_1269_; 
v_proofs_1251_ = lean_ctor_get_uint8(v_config_1130_, 0);
v_implicits_1252_ = lean_ctor_get_uint8(v_config_1130_, 2);
v_descend_1253_ = lean_ctor_get_uint8(v_config_1130_, 3);
v_underBinder_1254_ = lean_ctor_get_uint8(v_config_1130_, 4);
v_usedOnly_1255_ = lean_ctor_get_uint8(v_config_1130_, 5);
v_merge_1256_ = lean_ctor_get_uint8(v_config_1130_, 6);
v_useContext_1257_ = lean_ctor_get_uint8(v_config_1130_, 7);
v_onlyGivenNames_1258_ = lean_ctor_get_uint8(v_config_1130_, 8);
v_preserveBinderNames_1259_ = lean_ctor_get_uint8(v_config_1130_, 9);
v_lift_1260_ = lean_ctor_get_uint8(v_config_1130_, 10);
v_isSharedCheck_1269_ = !lean_is_exclusive(v_config_1130_);
if (v_isSharedCheck_1269_ == 0)
{
v___x_1262_ = v_config_1130_;
v_isShared_1263_ = v_isSharedCheck_1269_;
goto v_resetjp_1261_;
}
else
{
lean_dec(v_config_1130_);
v___x_1262_ = lean_box(0);
v_isShared_1263_ = v_isSharedCheck_1269_;
goto v_resetjp_1261_;
}
v_resetjp_1261_:
{
lean_object* v___x_1265_; 
if (v_isShared_1263_ == 0)
{
v___x_1265_ = v___x_1262_;
goto v_reusejp_1264_;
}
else
{
lean_object* v_reuseFailAlloc_1268_; 
v_reuseFailAlloc_1268_ = lean_alloc_ctor(0, 0, 11);
lean_ctor_set_uint8(v_reuseFailAlloc_1268_, 0, v_proofs_1251_);
v___x_1265_ = v_reuseFailAlloc_1268_;
goto v_reusejp_1264_;
}
v_reusejp_1264_:
{
uint8_t v___x_1266_; uint8_t v_tag_1267_; 
v___x_1266_ = lean_unbox(v___y_1249_);
lean_dec(v___y_1249_);
lean_ctor_set_uint8(v___x_1265_, 1, v___x_1266_);
lean_ctor_set_uint8(v___x_1265_, 2, v_implicits_1252_);
lean_ctor_set_uint8(v___x_1265_, 3, v_descend_1253_);
lean_ctor_set_uint8(v___x_1265_, 4, v_underBinder_1254_);
lean_ctor_set_uint8(v___x_1265_, 5, v_usedOnly_1255_);
lean_ctor_set_uint8(v___x_1265_, 6, v_merge_1256_);
lean_ctor_set_uint8(v___x_1265_, 7, v_useContext_1257_);
lean_ctor_set_uint8(v___x_1265_, 8, v_onlyGivenNames_1258_);
lean_ctor_set_uint8(v___x_1265_, 9, v_preserveBinderNames_1259_);
lean_ctor_set_uint8(v___x_1265_, 10, v_lift_1260_);
v_tag_1267_ = 0;
struct lean_results_1 _res = {v___x_1265_, v_tag_1267_};
return _res;
}
}
}
else
{
uint8_t v_tag_1270_; 
lean_dec_ref(v_config_1130_);
v_tag_1270_ = 1;
struct lean_results_1 _res = {v___y_1249_, v_tag_1270_};
return _res;
}
}
}
else
{
uint8_t v_tag_1271_; 
lean_dec_ref(v___x_1149_);
lean_dec_ref(v_item_1131_);
lean_dec_ref(v_config_1130_);
v_tag_1271_ = 1;
struct lean_results_1 _res = {v___y_1246_, v_tag_1271_};
return _res;
}
}
}
else
{
lean_object* v___x_1272_; lean_object* v___y_1273_; uint8_t v___y_1274_; 
lean_dec_ref(v___x_1148_);
v___x_1272_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__11));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1131_, v___x_1272_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v___y_1273_ = _res.v0;
v___y_1274_ = _res.v1;
}
if (v___y_1274_ == 0)
{
uint8_t v___x_1275_; 
lean_dec(v___y_1273_);
v___x_1275_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1149_);
if (v___x_1275_ == 0)
{
lean_dec_ref(v_item_1131_);
lean_dec_ref(v_config_1130_);
v_item_1140_ = v___x_1149_;
goto v___jp_1139_;
}
else
{
lean_object* v___y_1276_; uint8_t v___y_1277_; 
lean_dec_ref(v___x_1149_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_1131_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v___y_1276_ = _res.v0;
v___y_1277_ = _res.v1;
}
if (v___y_1277_ == 0)
{
uint8_t v_types_1278_; uint8_t v_implicits_1279_; uint8_t v_descend_1280_; uint8_t v_underBinder_1281_; uint8_t v_usedOnly_1282_; uint8_t v_merge_1283_; uint8_t v_useContext_1284_; uint8_t v_onlyGivenNames_1285_; uint8_t v_preserveBinderNames_1286_; uint8_t v_lift_1287_; lean_object* v___x_1289_; uint8_t v_isShared_1290_; uint8_t v_isSharedCheck_1296_; 
v_types_1278_ = lean_ctor_get_uint8(v_config_1130_, 1);
v_implicits_1279_ = lean_ctor_get_uint8(v_config_1130_, 2);
v_descend_1280_ = lean_ctor_get_uint8(v_config_1130_, 3);
v_underBinder_1281_ = lean_ctor_get_uint8(v_config_1130_, 4);
v_usedOnly_1282_ = lean_ctor_get_uint8(v_config_1130_, 5);
v_merge_1283_ = lean_ctor_get_uint8(v_config_1130_, 6);
v_useContext_1284_ = lean_ctor_get_uint8(v_config_1130_, 7);
v_onlyGivenNames_1285_ = lean_ctor_get_uint8(v_config_1130_, 8);
v_preserveBinderNames_1286_ = lean_ctor_get_uint8(v_config_1130_, 9);
v_lift_1287_ = lean_ctor_get_uint8(v_config_1130_, 10);
v_isSharedCheck_1296_ = !lean_is_exclusive(v_config_1130_);
if (v_isSharedCheck_1296_ == 0)
{
v___x_1289_ = v_config_1130_;
v_isShared_1290_ = v_isSharedCheck_1296_;
goto v_resetjp_1288_;
}
else
{
lean_dec(v_config_1130_);
v___x_1289_ = lean_box(0);
v_isShared_1290_ = v_isSharedCheck_1296_;
goto v_resetjp_1288_;
}
v_resetjp_1288_:
{
lean_object* v___x_1292_; 
if (v_isShared_1290_ == 0)
{
v___x_1292_ = v___x_1289_;
goto v_reusejp_1291_;
}
else
{
lean_object* v_reuseFailAlloc_1295_; 
v_reuseFailAlloc_1295_ = lean_alloc_ctor(0, 0, 11);
v___x_1292_ = v_reuseFailAlloc_1295_;
goto v_reusejp_1291_;
}
v_reusejp_1291_:
{
uint8_t v___x_1293_; uint8_t v_tag_1294_; 
v___x_1293_ = lean_unbox(v___y_1276_);
lean_dec(v___y_1276_);
lean_ctor_set_uint8(v___x_1292_, 0, v___x_1293_);
lean_ctor_set_uint8(v___x_1292_, 1, v_types_1278_);
lean_ctor_set_uint8(v___x_1292_, 2, v_implicits_1279_);
lean_ctor_set_uint8(v___x_1292_, 3, v_descend_1280_);
lean_ctor_set_uint8(v___x_1292_, 4, v_underBinder_1281_);
lean_ctor_set_uint8(v___x_1292_, 5, v_usedOnly_1282_);
lean_ctor_set_uint8(v___x_1292_, 6, v_merge_1283_);
lean_ctor_set_uint8(v___x_1292_, 7, v_useContext_1284_);
lean_ctor_set_uint8(v___x_1292_, 8, v_onlyGivenNames_1285_);
lean_ctor_set_uint8(v___x_1292_, 9, v_preserveBinderNames_1286_);
lean_ctor_set_uint8(v___x_1292_, 10, v_lift_1287_);
v_tag_1294_ = 0;
struct lean_results_1 _res = {v___x_1292_, v_tag_1294_};
return _res;
}
}
}
else
{
uint8_t v_tag_1297_; 
lean_dec_ref(v_config_1130_);
v_tag_1297_ = 1;
struct lean_results_1 _res = {v___y_1276_, v_tag_1297_};
return _res;
}
}
}
else
{
uint8_t v_tag_1298_; 
lean_dec_ref(v___x_1149_);
lean_dec_ref(v_item_1131_);
lean_dec_ref(v_config_1130_);
v_tag_1298_ = 1;
struct lean_results_1 _res = {v___y_1273_, v_tag_1298_};
return _res;
}
}
}
else
{
lean_object* v___x_1299_; lean_object* v___y_1300_; uint8_t v___y_1301_; 
lean_dec_ref(v___x_1148_);
v___x_1299_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__12));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1131_, v___x_1299_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v___y_1300_ = _res.v0;
v___y_1301_ = _res.v1;
}
if (v___y_1301_ == 0)
{
uint8_t v___x_1302_; 
lean_dec(v___y_1300_);
v___x_1302_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1149_);
if (v___x_1302_ == 0)
{
lean_dec_ref(v_item_1131_);
lean_dec_ref(v_config_1130_);
v_item_1140_ = v___x_1149_;
goto v___jp_1139_;
}
else
{
lean_object* v___y_1303_; uint8_t v___y_1304_; 
lean_dec_ref(v___x_1149_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_1131_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v___y_1303_ = _res.v0;
v___y_1304_ = _res.v1;
}
if (v___y_1304_ == 0)
{
uint8_t v_proofs_1305_; uint8_t v_types_1306_; uint8_t v_implicits_1307_; uint8_t v_descend_1308_; uint8_t v_underBinder_1309_; uint8_t v_usedOnly_1310_; uint8_t v_merge_1311_; uint8_t v_useContext_1312_; uint8_t v_onlyGivenNames_1313_; uint8_t v_lift_1314_; lean_object* v___x_1316_; uint8_t v_isShared_1317_; uint8_t v_isSharedCheck_1323_; 
v_proofs_1305_ = lean_ctor_get_uint8(v_config_1130_, 0);
v_types_1306_ = lean_ctor_get_uint8(v_config_1130_, 1);
v_implicits_1307_ = lean_ctor_get_uint8(v_config_1130_, 2);
v_descend_1308_ = lean_ctor_get_uint8(v_config_1130_, 3);
v_underBinder_1309_ = lean_ctor_get_uint8(v_config_1130_, 4);
v_usedOnly_1310_ = lean_ctor_get_uint8(v_config_1130_, 5);
v_merge_1311_ = lean_ctor_get_uint8(v_config_1130_, 6);
v_useContext_1312_ = lean_ctor_get_uint8(v_config_1130_, 7);
v_onlyGivenNames_1313_ = lean_ctor_get_uint8(v_config_1130_, 8);
v_lift_1314_ = lean_ctor_get_uint8(v_config_1130_, 10);
v_isSharedCheck_1323_ = !lean_is_exclusive(v_config_1130_);
if (v_isSharedCheck_1323_ == 0)
{
v___x_1316_ = v_config_1130_;
v_isShared_1317_ = v_isSharedCheck_1323_;
goto v_resetjp_1315_;
}
else
{
lean_dec(v_config_1130_);
v___x_1316_ = lean_box(0);
v_isShared_1317_ = v_isSharedCheck_1323_;
goto v_resetjp_1315_;
}
v_resetjp_1315_:
{
lean_object* v___x_1319_; 
if (v_isShared_1317_ == 0)
{
v___x_1319_ = v___x_1316_;
goto v_reusejp_1318_;
}
else
{
lean_object* v_reuseFailAlloc_1322_; 
v_reuseFailAlloc_1322_ = lean_alloc_ctor(0, 0, 11);
lean_ctor_set_uint8(v_reuseFailAlloc_1322_, 0, v_proofs_1305_);
lean_ctor_set_uint8(v_reuseFailAlloc_1322_, 1, v_types_1306_);
lean_ctor_set_uint8(v_reuseFailAlloc_1322_, 2, v_implicits_1307_);
lean_ctor_set_uint8(v_reuseFailAlloc_1322_, 3, v_descend_1308_);
lean_ctor_set_uint8(v_reuseFailAlloc_1322_, 4, v_underBinder_1309_);
lean_ctor_set_uint8(v_reuseFailAlloc_1322_, 5, v_usedOnly_1310_);
lean_ctor_set_uint8(v_reuseFailAlloc_1322_, 6, v_merge_1311_);
lean_ctor_set_uint8(v_reuseFailAlloc_1322_, 7, v_useContext_1312_);
lean_ctor_set_uint8(v_reuseFailAlloc_1322_, 8, v_onlyGivenNames_1313_);
v___x_1319_ = v_reuseFailAlloc_1322_;
goto v_reusejp_1318_;
}
v_reusejp_1318_:
{
uint8_t v___x_1320_; uint8_t v_tag_1321_; 
v___x_1320_ = lean_unbox(v___y_1303_);
lean_dec(v___y_1303_);
lean_ctor_set_uint8(v___x_1319_, 9, v___x_1320_);
lean_ctor_set_uint8(v___x_1319_, 10, v_lift_1314_);
v_tag_1321_ = 0;
struct lean_results_1 _res = {v___x_1319_, v_tag_1321_};
return _res;
}
}
}
else
{
uint8_t v_tag_1324_; 
lean_dec_ref(v_config_1130_);
v_tag_1324_ = 1;
struct lean_results_1 _res = {v___y_1303_, v_tag_1324_};
return _res;
}
}
}
else
{
uint8_t v_tag_1325_; 
lean_dec_ref(v___x_1149_);
lean_dec_ref(v_item_1131_);
lean_dec_ref(v_config_1130_);
v_tag_1325_ = 1;
struct lean_results_1 _res = {v___y_1300_, v_tag_1325_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1326_; uint8_t v___x_1327_; 
v___x_1326_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__13));
v___x_1327_ = lean_string_dec_lt(v___x_1148_, v___x_1326_);
if (v___x_1327_ == 0)
{
uint8_t v___x_1328_; 
v___x_1328_ = lean_string_dec_eq(v___x_1148_, v___x_1326_);
if (v___x_1328_ == 0)
{
lean_object* v___x_1329_; uint8_t v___x_1330_; 
v___x_1329_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__14));
v___x_1330_ = lean_string_dec_eq(v___x_1148_, v___x_1329_);
if (v___x_1330_ == 0)
{
lean_object* v___x_1331_; uint8_t v___x_1332_; 
v___x_1331_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__15));
v___x_1332_ = lean_string_dec_eq(v___x_1148_, v___x_1331_);
lean_dec_ref(v___x_1148_);
if (v___x_1332_ == 0)
{
lean_dec_ref(v_item_1131_);
lean_dec_ref(v_config_1130_);
v_item_1140_ = v___x_1149_;
goto v___jp_1139_;
}
else
{
lean_object* v___x_1333_; lean_object* v___y_1334_; uint8_t v___y_1335_; 
v___x_1333_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__16));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1131_, v___x_1333_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v___y_1334_ = _res.v0;
v___y_1335_ = _res.v1;
}
if (v___y_1335_ == 0)
{
uint8_t v___x_1336_; 
lean_dec(v___y_1334_);
v___x_1336_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1149_);
if (v___x_1336_ == 0)
{
lean_dec_ref(v_item_1131_);
lean_dec_ref(v_config_1130_);
v_item_1140_ = v___x_1149_;
goto v___jp_1139_;
}
else
{
lean_object* v___y_1337_; uint8_t v___y_1338_; 
lean_dec_ref(v___x_1149_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_1131_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v___y_1337_ = _res.v0;
v___y_1338_ = _res.v1;
}
if (v___y_1338_ == 0)
{
uint8_t v_proofs_1339_; uint8_t v_types_1340_; uint8_t v_implicits_1341_; uint8_t v_descend_1342_; uint8_t v_underBinder_1343_; uint8_t v_usedOnly_1344_; uint8_t v_merge_1345_; uint8_t v_useContext_1346_; uint8_t v_preserveBinderNames_1347_; uint8_t v_lift_1348_; lean_object* v___x_1350_; uint8_t v_isShared_1351_; uint8_t v_isSharedCheck_1357_; 
v_proofs_1339_ = lean_ctor_get_uint8(v_config_1130_, 0);
v_types_1340_ = lean_ctor_get_uint8(v_config_1130_, 1);
v_implicits_1341_ = lean_ctor_get_uint8(v_config_1130_, 2);
v_descend_1342_ = lean_ctor_get_uint8(v_config_1130_, 3);
v_underBinder_1343_ = lean_ctor_get_uint8(v_config_1130_, 4);
v_usedOnly_1344_ = lean_ctor_get_uint8(v_config_1130_, 5);
v_merge_1345_ = lean_ctor_get_uint8(v_config_1130_, 6);
v_useContext_1346_ = lean_ctor_get_uint8(v_config_1130_, 7);
v_preserveBinderNames_1347_ = lean_ctor_get_uint8(v_config_1130_, 9);
v_lift_1348_ = lean_ctor_get_uint8(v_config_1130_, 10);
v_isSharedCheck_1357_ = !lean_is_exclusive(v_config_1130_);
if (v_isSharedCheck_1357_ == 0)
{
v___x_1350_ = v_config_1130_;
v_isShared_1351_ = v_isSharedCheck_1357_;
goto v_resetjp_1349_;
}
else
{
lean_dec(v_config_1130_);
v___x_1350_ = lean_box(0);
v_isShared_1351_ = v_isSharedCheck_1357_;
goto v_resetjp_1349_;
}
v_resetjp_1349_:
{
lean_object* v___x_1353_; 
if (v_isShared_1351_ == 0)
{
v___x_1353_ = v___x_1350_;
goto v_reusejp_1352_;
}
else
{
lean_object* v_reuseFailAlloc_1356_; 
v_reuseFailAlloc_1356_ = lean_alloc_ctor(0, 0, 11);
lean_ctor_set_uint8(v_reuseFailAlloc_1356_, 0, v_proofs_1339_);
lean_ctor_set_uint8(v_reuseFailAlloc_1356_, 1, v_types_1340_);
lean_ctor_set_uint8(v_reuseFailAlloc_1356_, 2, v_implicits_1341_);
lean_ctor_set_uint8(v_reuseFailAlloc_1356_, 3, v_descend_1342_);
lean_ctor_set_uint8(v_reuseFailAlloc_1356_, 4, v_underBinder_1343_);
lean_ctor_set_uint8(v_reuseFailAlloc_1356_, 5, v_usedOnly_1344_);
lean_ctor_set_uint8(v_reuseFailAlloc_1356_, 6, v_merge_1345_);
lean_ctor_set_uint8(v_reuseFailAlloc_1356_, 7, v_useContext_1346_);
v___x_1353_ = v_reuseFailAlloc_1356_;
goto v_reusejp_1352_;
}
v_reusejp_1352_:
{
uint8_t v___x_1354_; uint8_t v_tag_1355_; 
v___x_1354_ = lean_unbox(v___y_1337_);
lean_dec(v___y_1337_);
lean_ctor_set_uint8(v___x_1353_, 8, v___x_1354_);
lean_ctor_set_uint8(v___x_1353_, 9, v_preserveBinderNames_1347_);
lean_ctor_set_uint8(v___x_1353_, 10, v_lift_1348_);
v_tag_1355_ = 0;
struct lean_results_1 _res = {v___x_1353_, v_tag_1355_};
return _res;
}
}
}
else
{
uint8_t v_tag_1358_; 
lean_dec_ref(v_config_1130_);
v_tag_1358_ = 1;
struct lean_results_1 _res = {v___y_1337_, v_tag_1358_};
return _res;
}
}
}
else
{
uint8_t v_tag_1359_; 
lean_dec_ref(v___x_1149_);
lean_dec_ref(v_item_1131_);
lean_dec_ref(v_config_1130_);
v_tag_1359_ = 1;
struct lean_results_1 _res = {v___y_1334_, v_tag_1359_};
return _res;
}
}
}
else
{
lean_object* v___x_1360_; lean_object* v___y_1361_; uint8_t v___y_1362_; 
lean_dec_ref(v___x_1148_);
v___x_1360_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__17));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1131_, v___x_1360_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v___y_1361_ = _res.v0;
v___y_1362_ = _res.v1;
}
if (v___y_1362_ == 0)
{
uint8_t v___x_1363_; 
lean_dec(v___y_1361_);
v___x_1363_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1149_);
if (v___x_1363_ == 0)
{
lean_dec_ref(v_item_1131_);
lean_dec_ref(v_config_1130_);
v_item_1140_ = v___x_1149_;
goto v___jp_1139_;
}
else
{
lean_object* v___y_1364_; uint8_t v___y_1365_; 
lean_dec_ref(v___x_1149_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_1131_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v___y_1364_ = _res.v0;
v___y_1365_ = _res.v1;
}
if (v___y_1365_ == 0)
{
uint8_t v_proofs_1366_; uint8_t v_types_1367_; uint8_t v_implicits_1368_; uint8_t v_descend_1369_; uint8_t v_underBinder_1370_; uint8_t v_usedOnly_1371_; uint8_t v_useContext_1372_; uint8_t v_onlyGivenNames_1373_; uint8_t v_preserveBinderNames_1374_; uint8_t v_lift_1375_; lean_object* v___x_1377_; uint8_t v_isShared_1378_; uint8_t v_isSharedCheck_1384_; 
v_proofs_1366_ = lean_ctor_get_uint8(v_config_1130_, 0);
v_types_1367_ = lean_ctor_get_uint8(v_config_1130_, 1);
v_implicits_1368_ = lean_ctor_get_uint8(v_config_1130_, 2);
v_descend_1369_ = lean_ctor_get_uint8(v_config_1130_, 3);
v_underBinder_1370_ = lean_ctor_get_uint8(v_config_1130_, 4);
v_usedOnly_1371_ = lean_ctor_get_uint8(v_config_1130_, 5);
v_useContext_1372_ = lean_ctor_get_uint8(v_config_1130_, 7);
v_onlyGivenNames_1373_ = lean_ctor_get_uint8(v_config_1130_, 8);
v_preserveBinderNames_1374_ = lean_ctor_get_uint8(v_config_1130_, 9);
v_lift_1375_ = lean_ctor_get_uint8(v_config_1130_, 10);
v_isSharedCheck_1384_ = !lean_is_exclusive(v_config_1130_);
if (v_isSharedCheck_1384_ == 0)
{
v___x_1377_ = v_config_1130_;
v_isShared_1378_ = v_isSharedCheck_1384_;
goto v_resetjp_1376_;
}
else
{
lean_dec(v_config_1130_);
v___x_1377_ = lean_box(0);
v_isShared_1378_ = v_isSharedCheck_1384_;
goto v_resetjp_1376_;
}
v_resetjp_1376_:
{
lean_object* v___x_1380_; 
if (v_isShared_1378_ == 0)
{
v___x_1380_ = v___x_1377_;
goto v_reusejp_1379_;
}
else
{
lean_object* v_reuseFailAlloc_1383_; 
v_reuseFailAlloc_1383_ = lean_alloc_ctor(0, 0, 11);
lean_ctor_set_uint8(v_reuseFailAlloc_1383_, 0, v_proofs_1366_);
lean_ctor_set_uint8(v_reuseFailAlloc_1383_, 1, v_types_1367_);
lean_ctor_set_uint8(v_reuseFailAlloc_1383_, 2, v_implicits_1368_);
lean_ctor_set_uint8(v_reuseFailAlloc_1383_, 3, v_descend_1369_);
lean_ctor_set_uint8(v_reuseFailAlloc_1383_, 4, v_underBinder_1370_);
lean_ctor_set_uint8(v_reuseFailAlloc_1383_, 5, v_usedOnly_1371_);
v___x_1380_ = v_reuseFailAlloc_1383_;
goto v_reusejp_1379_;
}
v_reusejp_1379_:
{
uint8_t v___x_1381_; uint8_t v_tag_1382_; 
v___x_1381_ = lean_unbox(v___y_1364_);
lean_dec(v___y_1364_);
lean_ctor_set_uint8(v___x_1380_, 6, v___x_1381_);
lean_ctor_set_uint8(v___x_1380_, 7, v_useContext_1372_);
lean_ctor_set_uint8(v___x_1380_, 8, v_onlyGivenNames_1373_);
lean_ctor_set_uint8(v___x_1380_, 9, v_preserveBinderNames_1374_);
lean_ctor_set_uint8(v___x_1380_, 10, v_lift_1375_);
v_tag_1382_ = 0;
struct lean_results_1 _res = {v___x_1380_, v_tag_1382_};
return _res;
}
}
}
else
{
uint8_t v_tag_1385_; 
lean_dec_ref(v_config_1130_);
v_tag_1385_ = 1;
struct lean_results_1 _res = {v___y_1364_, v_tag_1385_};
return _res;
}
}
}
else
{
uint8_t v_tag_1386_; 
lean_dec_ref(v___x_1149_);
lean_dec_ref(v_item_1131_);
lean_dec_ref(v_config_1130_);
v_tag_1386_ = 1;
struct lean_results_1 _res = {v___y_1361_, v_tag_1386_};
return _res;
}
}
}
else
{
lean_object* v___x_1387_; lean_object* v___y_1388_; uint8_t v___y_1389_; 
lean_dec_ref(v___x_1148_);
v___x_1387_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__18));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1131_, v___x_1387_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v___y_1388_ = _res.v0;
v___y_1389_ = _res.v1;
}
if (v___y_1389_ == 0)
{
uint8_t v___x_1390_; 
lean_dec(v___y_1388_);
v___x_1390_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1149_);
if (v___x_1390_ == 0)
{
lean_dec_ref(v_item_1131_);
lean_dec_ref(v_config_1130_);
v_item_1140_ = v___x_1149_;
goto v___jp_1139_;
}
else
{
lean_object* v___y_1391_; uint8_t v___y_1392_; 
lean_dec_ref(v___x_1149_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_1131_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v___y_1391_ = _res.v0;
v___y_1392_ = _res.v1;
}
if (v___y_1392_ == 0)
{
uint8_t v_proofs_1393_; uint8_t v_types_1394_; uint8_t v_implicits_1395_; uint8_t v_descend_1396_; uint8_t v_underBinder_1397_; uint8_t v_usedOnly_1398_; uint8_t v_merge_1399_; uint8_t v_useContext_1400_; uint8_t v_onlyGivenNames_1401_; uint8_t v_preserveBinderNames_1402_; lean_object* v___x_1404_; uint8_t v_isShared_1405_; uint8_t v_isSharedCheck_1411_; 
v_proofs_1393_ = lean_ctor_get_uint8(v_config_1130_, 0);
v_types_1394_ = lean_ctor_get_uint8(v_config_1130_, 1);
v_implicits_1395_ = lean_ctor_get_uint8(v_config_1130_, 2);
v_descend_1396_ = lean_ctor_get_uint8(v_config_1130_, 3);
v_underBinder_1397_ = lean_ctor_get_uint8(v_config_1130_, 4);
v_usedOnly_1398_ = lean_ctor_get_uint8(v_config_1130_, 5);
v_merge_1399_ = lean_ctor_get_uint8(v_config_1130_, 6);
v_useContext_1400_ = lean_ctor_get_uint8(v_config_1130_, 7);
v_onlyGivenNames_1401_ = lean_ctor_get_uint8(v_config_1130_, 8);
v_preserveBinderNames_1402_ = lean_ctor_get_uint8(v_config_1130_, 9);
v_isSharedCheck_1411_ = !lean_is_exclusive(v_config_1130_);
if (v_isSharedCheck_1411_ == 0)
{
v___x_1404_ = v_config_1130_;
v_isShared_1405_ = v_isSharedCheck_1411_;
goto v_resetjp_1403_;
}
else
{
lean_dec(v_config_1130_);
v___x_1404_ = lean_box(0);
v_isShared_1405_ = v_isSharedCheck_1411_;
goto v_resetjp_1403_;
}
v_resetjp_1403_:
{
lean_object* v___x_1407_; 
if (v_isShared_1405_ == 0)
{
v___x_1407_ = v___x_1404_;
goto v_reusejp_1406_;
}
else
{
lean_object* v_reuseFailAlloc_1410_; 
v_reuseFailAlloc_1410_ = lean_alloc_ctor(0, 0, 11);
lean_ctor_set_uint8(v_reuseFailAlloc_1410_, 0, v_proofs_1393_);
lean_ctor_set_uint8(v_reuseFailAlloc_1410_, 1, v_types_1394_);
lean_ctor_set_uint8(v_reuseFailAlloc_1410_, 2, v_implicits_1395_);
lean_ctor_set_uint8(v_reuseFailAlloc_1410_, 3, v_descend_1396_);
lean_ctor_set_uint8(v_reuseFailAlloc_1410_, 4, v_underBinder_1397_);
lean_ctor_set_uint8(v_reuseFailAlloc_1410_, 5, v_usedOnly_1398_);
lean_ctor_set_uint8(v_reuseFailAlloc_1410_, 6, v_merge_1399_);
lean_ctor_set_uint8(v_reuseFailAlloc_1410_, 7, v_useContext_1400_);
lean_ctor_set_uint8(v_reuseFailAlloc_1410_, 8, v_onlyGivenNames_1401_);
lean_ctor_set_uint8(v_reuseFailAlloc_1410_, 9, v_preserveBinderNames_1402_);
v___x_1407_ = v_reuseFailAlloc_1410_;
goto v_reusejp_1406_;
}
v_reusejp_1406_:
{
uint8_t v___x_1408_; uint8_t v_tag_1409_; 
v___x_1408_ = lean_unbox(v___y_1391_);
lean_dec(v___y_1391_);
lean_ctor_set_uint8(v___x_1407_, 10, v___x_1408_);
v_tag_1409_ = 0;
struct lean_results_1 _res = {v___x_1407_, v_tag_1409_};
return _res;
}
}
}
else
{
uint8_t v_tag_1412_; 
lean_dec_ref(v_config_1130_);
v_tag_1412_ = 1;
struct lean_results_1 _res = {v___y_1391_, v_tag_1412_};
return _res;
}
}
}
else
{
uint8_t v_tag_1413_; 
lean_dec_ref(v___x_1149_);
lean_dec_ref(v_item_1131_);
lean_dec_ref(v_config_1130_);
v_tag_1413_ = 1;
struct lean_results_1 _res = {v___y_1388_, v_tag_1413_};
return _res;
}
}
}
else
{
lean_object* v___x_1414_; uint8_t v___x_1415_; 
v___x_1414_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__19));
v___x_1415_ = lean_string_dec_eq(v___x_1148_, v___x_1414_);
if (v___x_1415_ == 0)
{
lean_object* v___x_1416_; uint8_t v___x_1417_; 
v___x_1416_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__20));
v___x_1417_ = lean_string_dec_eq(v___x_1148_, v___x_1416_);
if (v___x_1417_ == 0)
{
lean_object* v___x_1418_; uint8_t v___x_1419_; 
v___x_1418_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__21));
v___x_1419_ = lean_string_dec_eq(v___x_1148_, v___x_1418_);
lean_dec_ref(v___x_1148_);
if (v___x_1419_ == 0)
{
lean_dec_ref(v_item_1131_);
lean_dec_ref(v_config_1130_);
v_item_1140_ = v___x_1149_;
goto v___jp_1139_;
}
else
{
lean_object* v___x_1420_; lean_object* v___y_1421_; uint8_t v___y_1422_; 
v___x_1420_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__22));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1131_, v___x_1420_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v___y_1421_ = _res.v0;
v___y_1422_ = _res.v1;
}
if (v___y_1422_ == 0)
{
uint8_t v___x_1423_; 
lean_dec(v___y_1421_);
v___x_1423_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1149_);
if (v___x_1423_ == 0)
{
lean_dec_ref(v_item_1131_);
lean_dec_ref(v_config_1130_);
v_item_1140_ = v___x_1149_;
goto v___jp_1139_;
}
else
{
lean_object* v___y_1424_; uint8_t v___y_1425_; 
lean_dec_ref(v___x_1149_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_1131_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v___y_1424_ = _res.v0;
v___y_1425_ = _res.v1;
}
if (v___y_1425_ == 0)
{
uint8_t v_proofs_1426_; uint8_t v_types_1427_; uint8_t v_descend_1428_; uint8_t v_underBinder_1429_; uint8_t v_usedOnly_1430_; uint8_t v_merge_1431_; uint8_t v_useContext_1432_; uint8_t v_onlyGivenNames_1433_; uint8_t v_preserveBinderNames_1434_; uint8_t v_lift_1435_; lean_object* v___x_1437_; uint8_t v_isShared_1438_; uint8_t v_isSharedCheck_1444_; 
v_proofs_1426_ = lean_ctor_get_uint8(v_config_1130_, 0);
v_types_1427_ = lean_ctor_get_uint8(v_config_1130_, 1);
v_descend_1428_ = lean_ctor_get_uint8(v_config_1130_, 3);
v_underBinder_1429_ = lean_ctor_get_uint8(v_config_1130_, 4);
v_usedOnly_1430_ = lean_ctor_get_uint8(v_config_1130_, 5);
v_merge_1431_ = lean_ctor_get_uint8(v_config_1130_, 6);
v_useContext_1432_ = lean_ctor_get_uint8(v_config_1130_, 7);
v_onlyGivenNames_1433_ = lean_ctor_get_uint8(v_config_1130_, 8);
v_preserveBinderNames_1434_ = lean_ctor_get_uint8(v_config_1130_, 9);
v_lift_1435_ = lean_ctor_get_uint8(v_config_1130_, 10);
v_isSharedCheck_1444_ = !lean_is_exclusive(v_config_1130_);
if (v_isSharedCheck_1444_ == 0)
{
v___x_1437_ = v_config_1130_;
v_isShared_1438_ = v_isSharedCheck_1444_;
goto v_resetjp_1436_;
}
else
{
lean_dec(v_config_1130_);
v___x_1437_ = lean_box(0);
v_isShared_1438_ = v_isSharedCheck_1444_;
goto v_resetjp_1436_;
}
v_resetjp_1436_:
{
lean_object* v___x_1440_; 
if (v_isShared_1438_ == 0)
{
v___x_1440_ = v___x_1437_;
goto v_reusejp_1439_;
}
else
{
lean_object* v_reuseFailAlloc_1443_; 
v_reuseFailAlloc_1443_ = lean_alloc_ctor(0, 0, 11);
lean_ctor_set_uint8(v_reuseFailAlloc_1443_, 0, v_proofs_1426_);
lean_ctor_set_uint8(v_reuseFailAlloc_1443_, 1, v_types_1427_);
v___x_1440_ = v_reuseFailAlloc_1443_;
goto v_reusejp_1439_;
}
v_reusejp_1439_:
{
uint8_t v___x_1441_; uint8_t v_tag_1442_; 
v___x_1441_ = lean_unbox(v___y_1424_);
lean_dec(v___y_1424_);
lean_ctor_set_uint8(v___x_1440_, 2, v___x_1441_);
lean_ctor_set_uint8(v___x_1440_, 3, v_descend_1428_);
lean_ctor_set_uint8(v___x_1440_, 4, v_underBinder_1429_);
lean_ctor_set_uint8(v___x_1440_, 5, v_usedOnly_1430_);
lean_ctor_set_uint8(v___x_1440_, 6, v_merge_1431_);
lean_ctor_set_uint8(v___x_1440_, 7, v_useContext_1432_);
lean_ctor_set_uint8(v___x_1440_, 8, v_onlyGivenNames_1433_);
lean_ctor_set_uint8(v___x_1440_, 9, v_preserveBinderNames_1434_);
lean_ctor_set_uint8(v___x_1440_, 10, v_lift_1435_);
v_tag_1442_ = 0;
struct lean_results_1 _res = {v___x_1440_, v_tag_1442_};
return _res;
}
}
}
else
{
uint8_t v_tag_1445_; 
lean_dec_ref(v_config_1130_);
v_tag_1445_ = 1;
struct lean_results_1 _res = {v___y_1424_, v_tag_1445_};
return _res;
}
}
}
else
{
uint8_t v_tag_1446_; 
lean_dec_ref(v___x_1149_);
lean_dec_ref(v_item_1131_);
lean_dec_ref(v_config_1130_);
v_tag_1446_ = 1;
struct lean_results_1 _res = {v___y_1421_, v_tag_1446_};
return _res;
}
}
}
else
{
lean_object* v___x_1447_; lean_object* v___y_1448_; uint8_t v___y_1449_; 
lean_dec_ref(v___x_1148_);
v___x_1447_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__23));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1131_, v___x_1447_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v___y_1448_ = _res.v0;
v___y_1449_ = _res.v1;
}
if (v___y_1449_ == 0)
{
uint8_t v___x_1450_; 
lean_dec(v___y_1448_);
v___x_1450_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1149_);
if (v___x_1450_ == 0)
{
lean_dec_ref(v_item_1131_);
lean_dec_ref(v_config_1130_);
v_item_1140_ = v___x_1149_;
goto v___jp_1139_;
}
else
{
lean_object* v___y_1451_; uint8_t v___y_1452_; 
lean_dec_ref(v___x_1149_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_1131_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v___y_1451_ = _res.v0;
v___y_1452_ = _res.v1;
}
if (v___y_1452_ == 0)
{
uint8_t v_proofs_1453_; uint8_t v_types_1454_; uint8_t v_implicits_1455_; uint8_t v_underBinder_1456_; uint8_t v_usedOnly_1457_; uint8_t v_merge_1458_; uint8_t v_useContext_1459_; uint8_t v_onlyGivenNames_1460_; uint8_t v_preserveBinderNames_1461_; uint8_t v_lift_1462_; lean_object* v___x_1464_; uint8_t v_isShared_1465_; uint8_t v_isSharedCheck_1471_; 
v_proofs_1453_ = lean_ctor_get_uint8(v_config_1130_, 0);
v_types_1454_ = lean_ctor_get_uint8(v_config_1130_, 1);
v_implicits_1455_ = lean_ctor_get_uint8(v_config_1130_, 2);
v_underBinder_1456_ = lean_ctor_get_uint8(v_config_1130_, 4);
v_usedOnly_1457_ = lean_ctor_get_uint8(v_config_1130_, 5);
v_merge_1458_ = lean_ctor_get_uint8(v_config_1130_, 6);
v_useContext_1459_ = lean_ctor_get_uint8(v_config_1130_, 7);
v_onlyGivenNames_1460_ = lean_ctor_get_uint8(v_config_1130_, 8);
v_preserveBinderNames_1461_ = lean_ctor_get_uint8(v_config_1130_, 9);
v_lift_1462_ = lean_ctor_get_uint8(v_config_1130_, 10);
v_isSharedCheck_1471_ = !lean_is_exclusive(v_config_1130_);
if (v_isSharedCheck_1471_ == 0)
{
v___x_1464_ = v_config_1130_;
v_isShared_1465_ = v_isSharedCheck_1471_;
goto v_resetjp_1463_;
}
else
{
lean_dec(v_config_1130_);
v___x_1464_ = lean_box(0);
v_isShared_1465_ = v_isSharedCheck_1471_;
goto v_resetjp_1463_;
}
v_resetjp_1463_:
{
lean_object* v___x_1467_; 
if (v_isShared_1465_ == 0)
{
v___x_1467_ = v___x_1464_;
goto v_reusejp_1466_;
}
else
{
lean_object* v_reuseFailAlloc_1470_; 
v_reuseFailAlloc_1470_ = lean_alloc_ctor(0, 0, 11);
lean_ctor_set_uint8(v_reuseFailAlloc_1470_, 0, v_proofs_1453_);
lean_ctor_set_uint8(v_reuseFailAlloc_1470_, 1, v_types_1454_);
lean_ctor_set_uint8(v_reuseFailAlloc_1470_, 2, v_implicits_1455_);
v___x_1467_ = v_reuseFailAlloc_1470_;
goto v_reusejp_1466_;
}
v_reusejp_1466_:
{
uint8_t v___x_1468_; uint8_t v_tag_1469_; 
v___x_1468_ = lean_unbox(v___y_1451_);
lean_dec(v___y_1451_);
lean_ctor_set_uint8(v___x_1467_, 3, v___x_1468_);
lean_ctor_set_uint8(v___x_1467_, 4, v_underBinder_1456_);
lean_ctor_set_uint8(v___x_1467_, 5, v_usedOnly_1457_);
lean_ctor_set_uint8(v___x_1467_, 6, v_merge_1458_);
lean_ctor_set_uint8(v___x_1467_, 7, v_useContext_1459_);
lean_ctor_set_uint8(v___x_1467_, 8, v_onlyGivenNames_1460_);
lean_ctor_set_uint8(v___x_1467_, 9, v_preserveBinderNames_1461_);
lean_ctor_set_uint8(v___x_1467_, 10, v_lift_1462_);
v_tag_1469_ = 0;
struct lean_results_1 _res = {v___x_1467_, v_tag_1469_};
return _res;
}
}
}
else
{
uint8_t v_tag_1472_; 
lean_dec_ref(v_config_1130_);
v_tag_1472_ = 1;
struct lean_results_1 _res = {v___y_1451_, v_tag_1472_};
return _res;
}
}
}
else
{
uint8_t v_tag_1473_; 
lean_dec_ref(v___x_1149_);
lean_dec_ref(v_item_1131_);
lean_dec_ref(v_config_1130_);
v_tag_1473_ = 1;
struct lean_results_1 _res = {v___y_1448_, v_tag_1473_};
return _res;
}
}
}
else
{
uint8_t v___x_1474_; 
lean_dec_ref(v___x_1148_);
lean_dec_ref(v_config_1130_);
v___x_1474_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1149_);
if (v___x_1474_ == 0)
{
lean_dec_ref(v_item_1131_);
v_item_1140_ = v___x_1149_;
goto v___jp_1139_;
}
else
{
lean_object* v_value_1475_; 
lean_dec_ref(v___x_1149_);
v_value_1475_ = lean_ctor_get(v_item_1131_, 2);
lean_inc(v_value_1475_);
lean_dec_ref(v_item_1131_);
return l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0(v_value_1475_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
}
}
}
}
}
else
{
lean_dec_ref(v_config_1130_);
v_item_1140_ = v_item_1131_;
goto v___jp_1139_;
}
}
else
{
uint8_t v_tag_1478_; 
lean_dec_ref(v_item_1131_);
lean_dec_ref(v_config_1130_);
v_tag_1478_ = 1;
struct lean_results_1 _res = {v___y_1145_, v_tag_1478_};
return _res;
}
v___jp_1139_:
{
lean_object* v___x_1141_; 
v___x_1141_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__0));
return l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg(v_item_1140_, v___x_1141_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___boxed(lean_object* v_config_1479_, lean_object* v_item_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_, lean_object* v___y_1486_, lean_object* v___y_1487_){
_start:
{
lean_object* v_res_1488_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0(v_config_1479_, v_item_1480_, v___y_1481_, v___y_1482_, v___y_1483_, v___y_1484_, v___y_1485_, v___y_1486_);
v_res_1488_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1488_, 0, _res.v0);
}
lean_dec(v___y_1486_);
lean_dec_ref(v___y_1485_);
lean_dec(v___y_1484_);
lean_dec_ref(v___y_1483_);
lean_dec(v___y_1482_);
lean_dec_ref(v___y_1481_);
return v_res_1488_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__0(lean_object* v_e_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__0___redArg(v_e_1491_, v___y_1495_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__0___boxed(lean_object* v_e_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_){
_start:
{
lean_object* v_res_1509_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__0(v_e_1501_, v___y_1502_, v___y_1503_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_);
v_res_1509_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1509_, 0, _res.v0);
}
lean_dec(v___y_1507_);
lean_dec_ref(v___y_1506_);
lean_dec(v___y_1505_);
lean_dec_ref(v___y_1504_);
lean_dec(v___y_1503_);
lean_dec_ref(v___y_1502_);
return v_res_1509_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__2(lean_object* v_00_u03b1_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_){
_start:
{
return l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__2___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__2___boxed(lean_object* v_00_u03b1_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_){
_start:
{
lean_object* v_res_1528_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__2(v_00_u03b1_1520_, v___y_1521_, v___y_1522_, v___y_1523_, v___y_1524_, v___y_1525_, v___y_1526_);
v_res_1528_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1528_, 0, _res.v0);
}
lean_dec(v___y_1526_);
lean_dec_ref(v___y_1525_);
lean_dec(v___y_1524_);
lean_dec_ref(v___y_1523_);
lean_dec(v___y_1522_);
lean_dec_ref(v___y_1521_);
return v_res_1528_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1(lean_object* v_00_u03b1_1529_, lean_object* v_msg_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1___redArg(v_msg_1530_, v___y_1531_, v___y_1532_, v___y_1533_, v___y_1534_, v___y_1535_, v___y_1536_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1540_, lean_object* v_msg_1541_, lean_object* v___y_1542_, lean_object* v___y_1543_, lean_object* v___y_1544_, lean_object* v___y_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_){
_start:
{
lean_object* v_res_1549_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1(v_00_u03b1_1540_, v_msg_1541_, v___y_1542_, v___y_1543_, v___y_1544_, v___y_1545_, v___y_1546_, v___y_1547_);
v_res_1549_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1549_, 0, _res.v0);
}
lean_dec(v___y_1547_);
lean_dec_ref(v___y_1546_);
lean_dec(v___y_1545_);
lean_dec_ref(v___y_1544_);
lean_dec(v___y_1543_);
lean_dec_ref(v___y_1542_);
return v_res_1549_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2(lean_object* v_msgData_1550_, lean_object* v_macroStack_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2___redArg(v_msgData_1550_, v_macroStack_1551_, v___y_1556_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2___boxed(lean_object* v_msgData_1561_, lean_object* v_macroStack_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_){
_start:
{
lean_object* v_res_1570_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1_spec__2(v_msgData_1561_, v_macroStack_1562_, v___y_1563_, v___y_1564_, v___y_1565_, v___y_1566_, v___y_1567_, v___y_1568_);
v_res_1570_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1570_, 0, _res.v0);
}
lean_dec(v___y_1568_);
lean_dec_ref(v___y_1567_);
lean_dec(v___y_1566_);
lean_dec_ref(v___y_1565_);
lean_dec(v___y_1564_);
lean_dec_ref(v___y_1563_);
return v_res_1570_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_elabExtractLetsConfig___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; 
v___x_1571_ = lean_box(0);
v___x_1572_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___closed__3));
v___x_1573_ = l_Lean_mkConst(v___x_1572_, v___x_1571_);
return v___x_1573_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_elabExtractLetsConfig___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1574_; lean_object* v___x_1575_; 
v___x_1574_ = lean_obj_once(&l_Lean_Elab_Tactic_elabExtractLetsConfig___redArg___lam__0___closed__0, &l_Lean_Elab_Tactic_elabExtractLetsConfig___redArg___lam__0___closed__0_once, _init_l_Lean_Elab_Tactic_elabExtractLetsConfig___redArg___lam__0___closed__0);
v___x_1575_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1575_, 0, v___x_1574_);
return v___x_1575_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabExtractLetsConfig___redArg___lam__0(lean_object* v_cfg_1576_, lean_object* v_cfgItem_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_, lean_object* v___y_1581_, lean_object* v___y_1582_, lean_object* v___y_1583_){
_start:
{
lean_object* v___x_1585_; 
v___x_1585_ = lean_obj_once(&l_Lean_Elab_Tactic_elabExtractLetsConfig___redArg___lam__0___closed__1, &l_Lean_Elab_Tactic_elabExtractLetsConfig___redArg___lam__0___closed__1_once, _init_l_Lean_Elab_Tactic_elabExtractLetsConfig___redArg___lam__0___closed__1);
return l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg(v_cfg_1576_, v_cfgItem_1577_, v___x_1585_, v___y_1578_, v___y_1579_, v___y_1580_, v___y_1581_, v___y_1582_, v___y_1583_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabExtractLetsConfig___redArg___lam__0___boxed(lean_object* v_cfg_1588_, lean_object* v_cfgItem_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_){
_start:
{
lean_object* v_res_1597_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabExtractLetsConfig___redArg___lam__0(v_cfg_1588_, v_cfgItem_1589_, v___y_1590_, v___y_1591_, v___y_1592_, v___y_1593_, v___y_1594_, v___y_1595_);
v_res_1597_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1597_, 0, _res.v0);
}
lean_dec(v___y_1595_);
lean_dec_ref(v___y_1594_);
lean_dec(v___y_1593_);
lean_dec_ref(v___y_1592_);
lean_dec(v___y_1591_);
lean_dec_ref(v___y_1590_);
lean_dec(v_cfgItem_1589_);
return v_res_1597_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabExtractLetsConfig___redArg(lean_object* v_cfg_1599_, lean_object* v_init_1600_, uint8_t v_logExceptions_1601_, lean_object* v_a_1602_, lean_object* v_a_1603_, lean_object* v_a_1604_){
_start:
{
lean_object* v_onErr_1606_; lean_object* v_eval_1607_; 
v_onErr_1606_ = ((lean_object*)(l_Lean_Elab_Tactic_elabExtractLetsConfig___redArg___closed__0));
v_eval_1607_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___closed__0));
if (v_logExceptions_1601_ == 0)
{
return l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27___redArg(v_eval_1607_, v_init_1600_, v_cfg_1599_, v_onErr_1606_, v_logExceptions_1601_, v_a_1603_, v_a_1604_);
}
else
{
uint8_t v_recover_1610_; 
v_recover_1610_ = lean_ctor_get_uint8(v_a_1602_, sizeof(void*)*1);
return l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27___redArg(v_eval_1607_, v_init_1600_, v_cfg_1599_, v_onErr_1606_, v_recover_1610_, v_a_1603_, v_a_1604_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabExtractLetsConfig___redArg___boxed(lean_object* v_cfg_1613_, lean_object* v_init_1614_, lean_object* v_logExceptions_1615_, lean_object* v_a_1616_, lean_object* v_a_1617_, lean_object* v_a_1618_, lean_object* v_a_1619_){
_start:
{
uint8_t v_logExceptions_boxed_1620_; lean_object* v_res_1621_; 
v_logExceptions_boxed_1620_ = lean_unbox(v_logExceptions_1615_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabExtractLetsConfig___redArg(v_cfg_1613_, v_init_1614_, v_logExceptions_boxed_1620_, v_a_1616_, v_a_1617_, v_a_1618_);
v_res_1621_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1621_, 0, _res.v0);
}
lean_dec(v_a_1618_);
lean_dec_ref(v_a_1617_);
lean_dec_ref(v_a_1616_);
return v_res_1621_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabExtractLetsConfig(lean_object* v_cfg_1622_, lean_object* v_init_1623_, uint8_t v_logExceptions_1624_, lean_object* v_a_1625_, lean_object* v_a_1626_, lean_object* v_a_1627_, lean_object* v_a_1628_, lean_object* v_a_1629_, lean_object* v_a_1630_, lean_object* v_a_1631_, lean_object* v_a_1632_){
_start:
{
return l_Lean_Elab_Tactic_elabExtractLetsConfig___redArg(v_cfg_1622_, v_init_1623_, v_logExceptions_1624_, v_a_1625_, v_a_1631_, v_a_1632_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabExtractLetsConfig___boxed(lean_object* v_cfg_1636_, lean_object* v_init_1637_, lean_object* v_logExceptions_1638_, lean_object* v_a_1639_, lean_object* v_a_1640_, lean_object* v_a_1641_, lean_object* v_a_1642_, lean_object* v_a_1643_, lean_object* v_a_1644_, lean_object* v_a_1645_, lean_object* v_a_1646_, lean_object* v_a_1647_){
_start:
{
uint8_t v_logExceptions_boxed_1648_; lean_object* v_res_1649_; 
v_logExceptions_boxed_1648_ = lean_unbox(v_logExceptions_1638_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabExtractLetsConfig(v_cfg_1636_, v_init_1637_, v_logExceptions_boxed_1648_, v_a_1639_, v_a_1640_, v_a_1641_, v_a_1642_, v_a_1643_, v_a_1644_, v_a_1645_, v_a_1646_);
v_res_1649_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1649_, 0, _res.v0);
}
lean_dec(v_a_1646_);
lean_dec_ref(v_a_1645_);
lean_dec(v_a_1644_);
lean_dec_ref(v_a_1643_);
lean_dec(v_a_1642_);
lean_dec_ref(v_a_1641_);
lean_dec(v_a_1640_);
lean_dec_ref(v_a_1639_);
return v_res_1649_;
}
}
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalExtractLets_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; 
v___x_1650_ = lean_box(0);
v___x_1651_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_1652_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1652_, 0, v___x_1651_);
lean_ctor_set(v___x_1652_, 1, v___x_1650_);
return v___x_1652_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalExtractLets_spec__1___redArg(){
_start:
{
lean_object* v___x_1654_; uint8_t v_tag_1655_; 
v___x_1654_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalExtractLets_spec__1___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalExtractLets_spec__1___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalExtractLets_spec__1___redArg___closed__0);
v_tag_1655_ = 1;
struct lean_results_1 _res = {v___x_1654_, v_tag_1655_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalExtractLets_spec__1___redArg___boxed(lean_object* v___y_1656_){
_start:
{
lean_object* v_res_1657_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalExtractLets_spec__1___redArg();
v_res_1657_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1657_, 0, _res.v0);
}
return v_res_1657_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalExtractLets_spec__1(lean_object* v_00_u03b1_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalExtractLets_spec__1___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalExtractLets_spec__1___boxed(lean_object* v_00_u03b1_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_){
_start:
{
lean_object* v_res_1680_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalExtractLets_spec__1(v_00_u03b1_1670_, v___y_1671_, v___y_1672_, v___y_1673_, v___y_1674_, v___y_1675_, v___y_1676_, v___y_1677_, v___y_1678_);
v_res_1680_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1680_, 0, _res.v0);
}
lean_dec(v___y_1678_);
lean_dec_ref(v___y_1677_);
lean_dec(v___y_1676_);
lean_dec_ref(v___y_1675_);
lean_dec(v___y_1674_);
lean_dec_ref(v___y_1673_);
lean_dec(v___y_1672_);
lean_dec_ref(v___y_1671_);
return v_res_1680_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_evalExtractLets_spec__0___redArg(lean_object* v_msg_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_){
_start:
{
lean_object* v_ref_1687_; lean_object* v___y_1688_; uint8_t v___y_1689_; lean_object* v___x_1690_; uint8_t v_tag_1691_; 
v_ref_1687_ = lean_ctor_get(v___y_1684_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Elab_Tactic_extractLetsAddVarInfo_spec__0_spec__1_spec__3_spec__5_spec__6(v_msg_1681_, v___y_1682_, v___y_1683_, v___y_1684_, v___y_1685_);
v___y_1688_ = _res.v0;
v___y_1689_ = _res.v1;
}
lean_inc(v_ref_1687_);
v___x_1690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1690_, 0, v_ref_1687_);
lean_ctor_set(v___x_1690_, 1, v___y_1688_);
v_tag_1691_ = 1;
struct lean_results_1 _res = {v___x_1690_, v_tag_1691_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_evalExtractLets_spec__0___redArg___boxed(lean_object* v_msg_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_, lean_object* v___y_1697_){
_start:
{
lean_object* v_res_1698_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_evalExtractLets_spec__0___redArg(v_msg_1692_, v___y_1693_, v___y_1694_, v___y_1695_, v___y_1696_);
v_res_1698_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1698_, 0, _res.v0);
}
lean_dec(v___y_1696_);
lean_dec_ref(v___y_1695_);
lean_dec(v___y_1694_);
lean_dec_ref(v___y_1693_);
return v_res_1698_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_evalExtractLets___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1700_; lean_object* v___x_1701_; 
v___x_1700_ = ((lean_object*)(l_Lean_Elab_Tactic_evalExtractLets___lam__0___closed__0));
v___x_1701_ = l_Lean_stringToMessageData(v___x_1700_);
return v___x_1701_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalExtractLets___lam__0(lean_object* v_x_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_, lean_object* v___y_1707_, lean_object* v___y_1708_, lean_object* v___y_1709_, lean_object* v___y_1710_){
_start:
{
lean_object* v___x_1712_; 
v___x_1712_ = lean_obj_once(&l_Lean_Elab_Tactic_evalExtractLets___lam__0___closed__1, &l_Lean_Elab_Tactic_evalExtractLets___lam__0___closed__1_once, _init_l_Lean_Elab_Tactic_evalExtractLets___lam__0___closed__1);
return l_Lean_throwError___at___00Lean_Elab_Tactic_evalExtractLets_spec__0___redArg(v___x_1712_, v___y_1707_, v___y_1708_, v___y_1709_, v___y_1710_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalExtractLets___lam__0___boxed(lean_object* v_x_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_, lean_object* v___y_1721_, lean_object* v___y_1722_, lean_object* v___y_1723_, lean_object* v___y_1724_){
_start:
{
lean_object* v_res_1725_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalExtractLets___lam__0(v_x_1715_, v___y_1716_, v___y_1717_, v___y_1718_, v___y_1719_, v___y_1720_, v___y_1721_, v___y_1722_, v___y_1723_);
v_res_1725_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1725_, 0, _res.v0);
}
lean_dec(v___y_1723_);
lean_dec_ref(v___y_1722_);
lean_dec(v___y_1721_);
lean_dec_ref(v___y_1720_);
lean_dec(v___y_1719_);
lean_dec_ref(v___y_1718_);
lean_dec(v___y_1717_);
lean_dec_ref(v___y_1716_);
lean_dec(v_x_1715_);
return v_res_1725_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalExtractLets___lam__1(lean_object* v_h_1726_, lean_object* v___x_1727_, lean_object* v_a_1728_, lean_object* v___y_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_){
_start:
{
lean_object* v___y_1738_; uint8_t v___y_1739_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_1730_, v___y_1733_, v___y_1734_, v___y_1735_, v___y_1736_);
v___y_1738_ = _res.v0;
v___y_1739_ = _res.v1;
}
if (v___y_1739_ == 0)
{
lean_object* v___y_1740_; uint8_t v___y_1741_; 
{
struct lean_results_1 _res = l_Lean_MVarId_extractLetsLocalDecl(v___y_1738_, v_h_1726_, v___x_1727_, v_a_1728_, v___y_1733_, v___y_1734_, v___y_1735_, v___y_1736_);
v___y_1740_ = _res.v0;
v___y_1741_ = _res.v1;
}
if (v___y_1741_ == 0)
{
lean_object* v_fst_1742_; lean_object* v_snd_1743_; lean_object* v_fst_1744_; lean_object* v___x_1746_; uint8_t v_isShared_1747_; uint8_t v_isSharedCheck_1756_; 
v_fst_1742_ = lean_ctor_get(v___y_1740_, 0);
lean_inc(v_fst_1742_);
v_snd_1743_ = lean_ctor_get(v___y_1740_, 1);
lean_inc(v_snd_1743_);
lean_dec(v___y_1740_);
v_fst_1744_ = lean_ctor_get(v_fst_1742_, 0);
v_isSharedCheck_1756_ = !lean_is_exclusive(v_fst_1742_);
if (v_isSharedCheck_1756_ == 0)
{
lean_object* v_unused_1757_; 
v_unused_1757_ = lean_ctor_get(v_fst_1742_, 1);
lean_dec(v_unused_1757_);
v___x_1746_ = v_fst_1742_;
v_isShared_1747_ = v_isSharedCheck_1756_;
goto v_resetjp_1745_;
}
else
{
lean_inc(v_fst_1744_);
lean_dec(v_fst_1742_);
v___x_1746_ = lean_box(0);
v_isShared_1747_ = v_isSharedCheck_1756_;
goto v_resetjp_1745_;
}
v_resetjp_1745_:
{
lean_object* v___x_1748_; lean_object* v___x_1750_; 
v___x_1748_ = lean_box(0);
if (v_isShared_1747_ == 0)
{
lean_ctor_set_tag(v___x_1746_, 1);
lean_ctor_set(v___x_1746_, 1, v___x_1748_);
lean_ctor_set(v___x_1746_, 0, v_snd_1743_);
v___x_1750_ = v___x_1746_;
goto v_reusejp_1749_;
}
else
{
lean_object* v_reuseFailAlloc_1755_; 
v_reuseFailAlloc_1755_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1755_, 0, v_snd_1743_);
lean_ctor_set(v_reuseFailAlloc_1755_, 1, v___x_1748_);
v___x_1750_ = v_reuseFailAlloc_1755_;
goto v_reusejp_1749_;
}
v_reusejp_1749_:
{
lean_object* v___y_1751_; uint8_t v___y_1752_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_1750_, v___y_1730_, v___y_1733_, v___y_1734_, v___y_1735_, v___y_1736_);
v___y_1751_ = _res.v0;
v___y_1752_ = _res.v1;
}
if (v___y_1752_ == 0)
{
uint8_t v_tag_1753_; 
lean_dec(v___y_1751_);
v_tag_1753_ = 0;
struct lean_results_1 _res = {v_fst_1744_, v_tag_1753_};
return _res;
}
else
{
uint8_t v_tag_1754_; 
lean_dec(v_fst_1744_);
v_tag_1754_ = 1;
struct lean_results_1 _res = {v___y_1751_, v_tag_1754_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1758_; 
v_tag_1758_ = 1;
struct lean_results_1 _res = {v___y_1740_, v_tag_1758_};
return _res;
}
}
else
{
uint8_t v_tag_1759_; 
lean_dec_ref(v_a_1728_);
lean_dec(v___x_1727_);
lean_dec(v_h_1726_);
v_tag_1759_ = 1;
struct lean_results_1 _res = {v___y_1738_, v_tag_1759_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalExtractLets___lam__1___boxed(lean_object* v_h_1760_, lean_object* v___x_1761_, lean_object* v_a_1762_, lean_object* v___y_1763_, lean_object* v___y_1764_, lean_object* v___y_1765_, lean_object* v___y_1766_, lean_object* v___y_1767_, lean_object* v___y_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_, lean_object* v___y_1771_){
_start:
{
lean_object* v_res_1772_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalExtractLets___lam__1(v_h_1760_, v___x_1761_, v_a_1762_, v___y_1763_, v___y_1764_, v___y_1765_, v___y_1766_, v___y_1767_, v___y_1768_, v___y_1769_, v___y_1770_);
v_res_1772_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1772_, 0, _res.v0);
}
lean_dec(v___y_1770_);
lean_dec_ref(v___y_1769_);
lean_dec(v___y_1768_);
lean_dec_ref(v___y_1767_);
lean_dec(v___y_1766_);
lean_dec_ref(v___y_1765_);
lean_dec(v___y_1764_);
lean_dec_ref(v___y_1763_);
return v_res_1772_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalExtractLets___lam__2(lean_object* v___x_1773_, lean_object* v_a_1774_, lean_object* v_ids_1775_, lean_object* v_h_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_, lean_object* v___y_1780_, lean_object* v___y_1781_, lean_object* v___y_1782_, lean_object* v___y_1783_, lean_object* v___y_1784_){
_start:
{
lean_object* v___f_1786_; lean_object* v___y_1787_; uint8_t v___y_1788_; 
v___f_1786_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalExtractLets___lam__1___boxed), 12, 3);
lean_closure_set(v___f_1786_, 0, v_h_1776_);
lean_closure_set(v___f_1786_, 1, v___x_1773_);
lean_closure_set(v___f_1786_, 2, v_a_1774_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_withMainContext___redArg(v___f_1786_, v___y_1777_, v___y_1778_, v___y_1779_, v___y_1780_, v___y_1781_, v___y_1782_, v___y_1783_, v___y_1784_);
v___y_1787_ = _res.v0;
v___y_1788_ = _res.v1;
}
if (v___y_1788_ == 0)
{
return l_Lean_Elab_Tactic_extractLetsAddVarInfo(v_ids_1775_, v___y_1787_, v___y_1777_, v___y_1778_, v___y_1779_, v___y_1780_, v___y_1781_, v___y_1782_, v___y_1783_, v___y_1784_);
}
else
{
uint8_t v_tag_1791_; 
lean_dec_ref(v_ids_1775_);
v_tag_1791_ = 1;
struct lean_results_1 _res = {v___y_1787_, v_tag_1791_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalExtractLets___lam__2___boxed(lean_object* v___x_1792_, lean_object* v_a_1793_, lean_object* v_ids_1794_, lean_object* v_h_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_, lean_object* v___y_1799_, lean_object* v___y_1800_, lean_object* v___y_1801_, lean_object* v___y_1802_, lean_object* v___y_1803_, lean_object* v___y_1804_){
_start:
{
lean_object* v_res_1805_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalExtractLets___lam__2(v___x_1792_, v_a_1793_, v_ids_1794_, v_h_1795_, v___y_1796_, v___y_1797_, v___y_1798_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_);
v_res_1805_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1805_, 0, _res.v0);
}
lean_dec(v___y_1803_);
lean_dec_ref(v___y_1802_);
lean_dec(v___y_1801_);
lean_dec_ref(v___y_1800_);
lean_dec(v___y_1799_);
lean_dec_ref(v___y_1798_);
lean_dec(v___y_1797_);
lean_dec_ref(v___y_1796_);
return v_res_1805_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalExtractLets___lam__3(lean_object* v___x_1806_, lean_object* v_a_1807_, lean_object* v___y_1808_, lean_object* v___y_1809_, lean_object* v___y_1810_, lean_object* v___y_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_){
_start:
{
lean_object* v___y_1817_; uint8_t v___y_1818_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_1809_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_);
v___y_1817_ = _res.v0;
v___y_1818_ = _res.v1;
}
if (v___y_1818_ == 0)
{
lean_object* v___y_1819_; uint8_t v___y_1820_; 
{
struct lean_results_1 _res = l_Lean_MVarId_extractLets(v___y_1817_, v___x_1806_, v_a_1807_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_);
v___y_1819_ = _res.v0;
v___y_1820_ = _res.v1;
}
if (v___y_1820_ == 0)
{
lean_object* v_fst_1821_; lean_object* v_snd_1822_; lean_object* v_fst_1823_; lean_object* v___x_1825_; uint8_t v_isShared_1826_; uint8_t v_isSharedCheck_1835_; 
v_fst_1821_ = lean_ctor_get(v___y_1819_, 0);
lean_inc(v_fst_1821_);
v_snd_1822_ = lean_ctor_get(v___y_1819_, 1);
lean_inc(v_snd_1822_);
lean_dec(v___y_1819_);
v_fst_1823_ = lean_ctor_get(v_fst_1821_, 0);
v_isSharedCheck_1835_ = !lean_is_exclusive(v_fst_1821_);
if (v_isSharedCheck_1835_ == 0)
{
lean_object* v_unused_1836_; 
v_unused_1836_ = lean_ctor_get(v_fst_1821_, 1);
lean_dec(v_unused_1836_);
v___x_1825_ = v_fst_1821_;
v_isShared_1826_ = v_isSharedCheck_1835_;
goto v_resetjp_1824_;
}
else
{
lean_inc(v_fst_1823_);
lean_dec(v_fst_1821_);
v___x_1825_ = lean_box(0);
v_isShared_1826_ = v_isSharedCheck_1835_;
goto v_resetjp_1824_;
}
v_resetjp_1824_:
{
lean_object* v___x_1827_; lean_object* v___x_1829_; 
v___x_1827_ = lean_box(0);
if (v_isShared_1826_ == 0)
{
lean_ctor_set_tag(v___x_1825_, 1);
lean_ctor_set(v___x_1825_, 1, v___x_1827_);
lean_ctor_set(v___x_1825_, 0, v_snd_1822_);
v___x_1829_ = v___x_1825_;
goto v_reusejp_1828_;
}
else
{
lean_object* v_reuseFailAlloc_1834_; 
v_reuseFailAlloc_1834_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1834_, 0, v_snd_1822_);
lean_ctor_set(v_reuseFailAlloc_1834_, 1, v___x_1827_);
v___x_1829_ = v_reuseFailAlloc_1834_;
goto v_reusejp_1828_;
}
v_reusejp_1828_:
{
lean_object* v___y_1830_; uint8_t v___y_1831_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_1829_, v___y_1809_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_);
v___y_1830_ = _res.v0;
v___y_1831_ = _res.v1;
}
if (v___y_1831_ == 0)
{
uint8_t v_tag_1832_; 
lean_dec(v___y_1830_);
v_tag_1832_ = 0;
struct lean_results_1 _res = {v_fst_1823_, v_tag_1832_};
return _res;
}
else
{
uint8_t v_tag_1833_; 
lean_dec(v_fst_1823_);
v_tag_1833_ = 1;
struct lean_results_1 _res = {v___y_1830_, v_tag_1833_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1837_; 
v_tag_1837_ = 1;
struct lean_results_1 _res = {v___y_1819_, v_tag_1837_};
return _res;
}
}
else
{
uint8_t v_tag_1838_; 
lean_dec_ref(v_a_1807_);
lean_dec(v___x_1806_);
v_tag_1838_ = 1;
struct lean_results_1 _res = {v___y_1817_, v_tag_1838_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalExtractLets___lam__3___boxed(lean_object* v___x_1839_, lean_object* v_a_1840_, lean_object* v___y_1841_, lean_object* v___y_1842_, lean_object* v___y_1843_, lean_object* v___y_1844_, lean_object* v___y_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_, lean_object* v___y_1849_){
_start:
{
lean_object* v_res_1850_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalExtractLets___lam__3(v___x_1839_, v_a_1840_, v___y_1841_, v___y_1842_, v___y_1843_, v___y_1844_, v___y_1845_, v___y_1846_, v___y_1847_, v___y_1848_);
v_res_1850_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1850_, 0, _res.v0);
}
lean_dec(v___y_1848_);
lean_dec_ref(v___y_1847_);
lean_dec(v___y_1846_);
lean_dec_ref(v___y_1845_);
lean_dec(v___y_1844_);
lean_dec_ref(v___y_1843_);
lean_dec(v___y_1842_);
lean_dec_ref(v___y_1841_);
return v_res_1850_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalExtractLets___lam__4(lean_object* v___f_1851_, lean_object* v_ids_1852_, lean_object* v___y_1853_, lean_object* v___y_1854_, lean_object* v___y_1855_, lean_object* v___y_1856_, lean_object* v___y_1857_, lean_object* v___y_1858_, lean_object* v___y_1859_, lean_object* v___y_1860_){
_start:
{
lean_object* v___y_1862_; uint8_t v___y_1863_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_withMainContext___redArg(v___f_1851_, v___y_1853_, v___y_1854_, v___y_1855_, v___y_1856_, v___y_1857_, v___y_1858_, v___y_1859_, v___y_1860_);
v___y_1862_ = _res.v0;
v___y_1863_ = _res.v1;
}
if (v___y_1863_ == 0)
{
return l_Lean_Elab_Tactic_extractLetsAddVarInfo(v_ids_1852_, v___y_1862_, v___y_1853_, v___y_1854_, v___y_1855_, v___y_1856_, v___y_1857_, v___y_1858_, v___y_1859_, v___y_1860_);
}
else
{
uint8_t v_tag_1866_; 
lean_dec_ref(v_ids_1852_);
v_tag_1866_ = 1;
struct lean_results_1 _res = {v___y_1862_, v_tag_1866_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalExtractLets___lam__4___boxed(lean_object* v___f_1867_, lean_object* v_ids_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_, lean_object* v___y_1874_, lean_object* v___y_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_){
_start:
{
lean_object* v_res_1878_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalExtractLets___lam__4(v___f_1867_, v_ids_1868_, v___y_1869_, v___y_1870_, v___y_1871_, v___y_1872_, v___y_1873_, v___y_1874_, v___y_1875_, v___y_1876_);
v_res_1878_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1878_, 0, _res.v0);
}
lean_dec(v___y_1876_);
lean_dec_ref(v___y_1875_);
lean_dec(v___y_1874_);
lean_dec_ref(v___y_1873_);
lean_dec(v___y_1872_);
lean_dec_ref(v___y_1871_);
lean_dec(v___y_1870_);
lean_dec_ref(v___y_1869_);
return v_res_1878_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_evalExtractLets_spec__2(size_t v_sz_1879_, size_t v_i_1880_, lean_object* v_bs_1881_){
_start:
{
uint8_t v___x_1882_; 
v___x_1882_ = lean_usize_dec_lt(v_i_1880_, v_sz_1879_);
if (v___x_1882_ == 0)
{
return v_bs_1881_;
}
else
{
lean_object* v_v_1883_; lean_object* v___x_1884_; lean_object* v_bs_x27_1885_; lean_object* v___x_1886_; size_t v___x_1887_; size_t v___x_1888_; lean_object* v___x_1889_; 
v_v_1883_ = lean_array_uget(v_bs_1881_, v_i_1880_);
v___x_1884_ = lean_unsigned_to_nat(0u);
v_bs_x27_1885_ = lean_array_uset(v_bs_1881_, v_i_1880_, v___x_1884_);
v___x_1886_ = l_Lean_Elab_Tactic_getNameOfIdent_x27(v_v_1883_);
lean_dec(v_v_1883_);
v___x_1887_ = ((size_t)1ULL);
v___x_1888_ = lean_usize_add(v_i_1880_, v___x_1887_);
v___x_1889_ = lean_array_uset(v_bs_x27_1885_, v_i_1880_, v___x_1886_);
v_i_1880_ = v___x_1888_;
v_bs_1881_ = v___x_1889_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_evalExtractLets_spec__2___boxed(lean_object* v_sz_1891_, lean_object* v_i_1892_, lean_object* v_bs_1893_){
_start:
{
size_t v_sz_boxed_1894_; size_t v_i_boxed_1895_; lean_object* v_res_1896_; 
v_sz_boxed_1894_ = lean_unbox_usize(v_sz_1891_);
lean_dec(v_sz_1891_);
v_i_boxed_1895_ = lean_unbox_usize(v_i_1892_);
lean_dec(v_i_1892_);
v_res_1896_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_evalExtractLets_spec__2(v_sz_boxed_1894_, v_i_boxed_1895_, v_bs_1893_);
return v_res_1896_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalExtractLets(lean_object* v_x_1917_, lean_object* v_a_1918_, lean_object* v_a_1919_, lean_object* v_a_1920_, lean_object* v_a_1921_, lean_object* v_a_1922_, lean_object* v_a_1923_, lean_object* v_a_1924_, lean_object* v_a_1925_){
_start:
{
lean_object* v___x_1927_; uint8_t v___x_1928_; 
v___x_1927_ = ((lean_object*)(l_Lean_Elab_Tactic_evalExtractLets___closed__2));
lean_inc(v_x_1917_);
v___x_1928_ = l_Lean_Syntax_isOfKind(v_x_1917_, v___x_1927_);
if (v___x_1928_ == 0)
{
lean_dec(v_x_1917_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalExtractLets_spec__1___redArg();
}
else
{
lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; uint8_t v___x_1934_; 
v___x_1931_ = lean_unsigned_to_nat(1u);
v___x_1932_ = l_Lean_Syntax_getArg(v_x_1917_, v___x_1931_);
v___x_1933_ = ((lean_object*)(l_Lean_Elab_Tactic_evalExtractLets___closed__4));
lean_inc(v___x_1932_);
v___x_1934_ = l_Lean_Syntax_isOfKind(v___x_1932_, v___x_1933_);
if (v___x_1934_ == 0)
{
lean_dec(v___x_1932_);
lean_dec(v_x_1917_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalExtractLets_spec__1___redArg();
}
else
{
lean_object* v___f_1937_; lean_object* v___y_1939_; lean_object* v___y_1940_; lean_object* v___y_1941_; lean_object* v___y_1942_; lean_object* v___y_1943_; lean_object* v___y_1944_; lean_object* v___y_1945_; lean_object* v___y_1946_; lean_object* v___y_1947_; lean_object* v___y_1948_; lean_object* v___y_1949_; lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v_loc_x3f_1957_; lean_object* v___y_1958_; lean_object* v___y_1959_; lean_object* v___y_1960_; lean_object* v___y_1961_; lean_object* v___y_1962_; lean_object* v___y_1963_; lean_object* v___y_1964_; lean_object* v___y_1965_; lean_object* v___x_1988_; lean_object* v___x_1989_; uint8_t v___x_1990_; 
v___f_1937_ = ((lean_object*)(l_Lean_Elab_Tactic_evalExtractLets___closed__5));
v___x_1954_ = lean_unsigned_to_nat(2u);
v___x_1955_ = l_Lean_Syntax_getArg(v_x_1917_, v___x_1954_);
v___x_1988_ = lean_unsigned_to_nat(3u);
v___x_1989_ = l_Lean_Syntax_getArg(v_x_1917_, v___x_1988_);
lean_dec(v_x_1917_);
v___x_1990_ = l_Lean_Syntax_isNone(v___x_1989_);
if (v___x_1990_ == 0)
{
uint8_t v___x_1991_; 
lean_inc(v___x_1989_);
v___x_1991_ = l_Lean_Syntax_matchesNull(v___x_1989_, v___x_1931_);
if (v___x_1991_ == 0)
{
lean_dec(v___x_1989_);
lean_dec(v___x_1955_);
lean_dec(v___x_1932_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalExtractLets_spec__1___redArg();
}
else
{
lean_object* v___x_1994_; lean_object* v_loc_x3f_1995_; lean_object* v___x_1996_; uint8_t v___x_1997_; 
v___x_1994_ = lean_unsigned_to_nat(0u);
v_loc_x3f_1995_ = l_Lean_Syntax_getArg(v___x_1989_, v___x_1994_);
lean_dec(v___x_1989_);
v___x_1996_ = ((lean_object*)(l_Lean_Elab_Tactic_evalExtractLets___closed__7));
lean_inc(v_loc_x3f_1995_);
v___x_1997_ = l_Lean_Syntax_isOfKind(v_loc_x3f_1995_, v___x_1996_);
if (v___x_1997_ == 0)
{
lean_dec(v_loc_x3f_1995_);
lean_dec(v___x_1955_);
lean_dec(v___x_1932_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalExtractLets_spec__1___redArg();
}
else
{
lean_object* v___x_2000_; 
v___x_2000_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2000_, 0, v_loc_x3f_1995_);
v_loc_x3f_1957_ = v___x_2000_;
v___y_1958_ = v_a_1918_;
v___y_1959_ = v_a_1919_;
v___y_1960_ = v_a_1920_;
v___y_1961_ = v_a_1921_;
v___y_1962_ = v_a_1922_;
v___y_1963_ = v_a_1923_;
v___y_1964_ = v_a_1924_;
v___y_1965_ = v_a_1925_;
goto v___jp_1956_;
}
}
}
else
{
lean_object* v___x_2001_; 
lean_dec(v___x_1989_);
v___x_2001_ = lean_box(0);
v_loc_x3f_1957_ = v___x_2001_;
v___y_1958_ = v_a_1918_;
v___y_1959_ = v_a_1919_;
v___y_1960_ = v_a_1920_;
v___y_1961_ = v_a_1921_;
v___y_1962_ = v_a_1922_;
v___y_1963_ = v_a_1923_;
v___y_1964_ = v_a_1924_;
v___y_1965_ = v_a_1925_;
goto v___jp_1956_;
}
v___jp_1938_:
{
lean_object* v___x_1950_; lean_object* v___x_1951_; lean_object* v___y_1952_; uint8_t v___y_1953_; 
v___x_1950_ = l_Lean_mkOptionalNode(v___y_1949_);
v___x_1951_ = l_Lean_Elab_Tactic_expandOptLocation(v___x_1950_);
lean_dec(v___x_1950_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_withLocation(v___x_1951_, v___y_1941_, v___y_1944_, v___f_1937_, v___y_1948_, v___y_1946_, v___y_1945_, v___y_1940_, v___y_1943_, v___y_1942_, v___y_1939_, v___y_1947_);
v___y_1952_ = _res.v0;
v___y_1953_ = _res.v1;
}
lean_dec(v___x_1951_);
struct lean_results_1 _res = {v___y_1952_, v___y_1953_};
return _res;
}
v___jp_1956_:
{
lean_object* v_ids_1966_; uint8_t v___x_1967_; lean_object* v___x_1968_; lean_object* v___y_1969_; uint8_t v___y_1970_; 
v_ids_1966_ = l_Lean_Syntax_getArgs(v___x_1955_);
lean_dec(v___x_1955_);
v___x_1967_ = 0;
v___x_1968_ = lean_alloc_ctor(0, 0, 11);
lean_ctor_set_uint8(v___x_1968_, 0, v___x_1967_);
lean_ctor_set_uint8(v___x_1968_, 1, v___x_1934_);
lean_ctor_set_uint8(v___x_1968_, 2, v___x_1967_);
lean_ctor_set_uint8(v___x_1968_, 3, v___x_1934_);
lean_ctor_set_uint8(v___x_1968_, 4, v___x_1934_);
lean_ctor_set_uint8(v___x_1968_, 5, v___x_1967_);
lean_ctor_set_uint8(v___x_1968_, 6, v___x_1934_);
lean_ctor_set_uint8(v___x_1968_, 7, v___x_1934_);
lean_ctor_set_uint8(v___x_1968_, 8, v___x_1967_);
lean_ctor_set_uint8(v___x_1968_, 9, v___x_1967_);
lean_ctor_set_uint8(v___x_1968_, 10, v___x_1967_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabExtractLetsConfig___redArg(v___x_1932_, v___x_1968_, v___x_1934_, v___y_1958_, v___y_1964_, v___y_1965_);
v___y_1969_ = _res.v0;
v___y_1970_ = _res.v1;
}
if (v___y_1970_ == 0)
{
size_t v_sz_1971_; size_t v___x_1972_; lean_object* v___x_1973_; lean_object* v___x_1974_; lean_object* v___f_1975_; lean_object* v___f_1976_; lean_object* v___f_1977_; 
v_sz_1971_ = lean_array_size(v_ids_1966_);
v___x_1972_ = ((size_t)0ULL);
lean_inc_ref_n(v_ids_1966_, 2);
v___x_1973_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_evalExtractLets_spec__2(v_sz_1971_, v___x_1972_, v_ids_1966_);
v___x_1974_ = lean_array_to_list(v___x_1973_);
lean_inc(v___y_1969_);
lean_inc(v___x_1974_);
v___f_1975_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalExtractLets___lam__2___boxed), 13, 3);
lean_closure_set(v___f_1975_, 0, v___x_1974_);
lean_closure_set(v___f_1975_, 1, v___y_1969_);
lean_closure_set(v___f_1975_, 2, v_ids_1966_);
v___f_1976_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalExtractLets___lam__3___boxed), 11, 2);
lean_closure_set(v___f_1976_, 0, v___x_1974_);
lean_closure_set(v___f_1976_, 1, v___y_1969_);
v___f_1977_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalExtractLets___lam__4___boxed), 11, 2);
lean_closure_set(v___f_1977_, 0, v___f_1976_);
lean_closure_set(v___f_1977_, 1, v_ids_1966_);
if (!lean_is_scalar(v_loc_x3f_1957_))
{
lean_object* v_val_1979_; lean_object* v___x_1981_; uint8_t v_isShared_1982_; uint8_t v_isSharedCheck_1986_; 
v_val_1979_ = lean_ctor_get(v_loc_x3f_1957_, 0);
v_isSharedCheck_1986_ = !lean_is_exclusive(v_loc_x3f_1957_);
if (v_isSharedCheck_1986_ == 0)
{
v___x_1981_ = v_loc_x3f_1957_;
v_isShared_1982_ = v_isSharedCheck_1986_;
goto v_resetjp_1980_;
}
else
{
lean_inc(v_val_1979_);
lean_dec(v_loc_x3f_1957_);
v___x_1981_ = lean_box(0);
v_isShared_1982_ = v_isSharedCheck_1986_;
goto v_resetjp_1980_;
}
v_resetjp_1980_:
{
lean_object* v___x_1984_; 
if (v_isShared_1982_ == 0)
{
v___x_1984_ = v___x_1981_;
goto v_reusejp_1983_;
}
else
{
lean_object* v_reuseFailAlloc_1985_; 
v_reuseFailAlloc_1985_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1985_, 0, v_val_1979_);
v___x_1984_ = v_reuseFailAlloc_1985_;
goto v_reusejp_1983_;
}
v_reusejp_1983_:
{
v___y_1939_ = v___y_1964_;
v___y_1940_ = v___y_1961_;
v___y_1941_ = v___f_1975_;
v___y_1942_ = v___y_1963_;
v___y_1943_ = v___y_1962_;
v___y_1944_ = v___f_1977_;
v___y_1945_ = v___y_1960_;
v___y_1946_ = v___y_1959_;
v___y_1947_ = v___y_1965_;
v___y_1948_ = v___y_1958_;
v___y_1949_ = v___x_1984_;
goto v___jp_1938_;
}
}
}
else
{
lean_object* v___x_1978_; 
v___x_1978_ = lean_box(0);
v___y_1939_ = v___y_1964_;
v___y_1940_ = v___y_1961_;
v___y_1941_ = v___f_1975_;
v___y_1942_ = v___y_1963_;
v___y_1943_ = v___y_1962_;
v___y_1944_ = v___f_1977_;
v___y_1945_ = v___y_1960_;
v___y_1946_ = v___y_1959_;
v___y_1947_ = v___y_1965_;
v___y_1948_ = v___y_1958_;
v___y_1949_ = v___x_1978_;
goto v___jp_1938_;
}
}
else
{
uint8_t v_tag_1987_; 
lean_dec_ref(v_ids_1966_);
lean_dec(v_loc_x3f_1957_);
v_tag_1987_ = 1;
struct lean_results_1 _res = {v___y_1969_, v_tag_1987_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalExtractLets___boxed(lean_object* v_x_2002_, lean_object* v_a_2003_, lean_object* v_a_2004_, lean_object* v_a_2005_, lean_object* v_a_2006_, lean_object* v_a_2007_, lean_object* v_a_2008_, lean_object* v_a_2009_, lean_object* v_a_2010_, lean_object* v_a_2011_){
_start:
{
lean_object* v_res_2012_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalExtractLets(v_x_2002_, v_a_2003_, v_a_2004_, v_a_2005_, v_a_2006_, v_a_2007_, v_a_2008_, v_a_2009_, v_a_2010_);
v_res_2012_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2012_, 0, _res.v0);
}
lean_dec(v_a_2010_);
lean_dec_ref(v_a_2009_);
lean_dec(v_a_2008_);
lean_dec_ref(v_a_2007_);
lean_dec(v_a_2006_);
lean_dec_ref(v_a_2005_);
lean_dec(v_a_2004_);
lean_dec_ref(v_a_2003_);
return v_res_2012_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_evalExtractLets_spec__0(lean_object* v_00_u03b1_2013_, lean_object* v_msg_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_, lean_object* v___y_2020_, lean_object* v___y_2021_, lean_object* v___y_2022_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_Tactic_evalExtractLets_spec__0___redArg(v_msg_2014_, v___y_2019_, v___y_2020_, v___y_2021_, v___y_2022_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_evalExtractLets_spec__0___boxed(lean_object* v_00_u03b1_2026_, lean_object* v_msg_2027_, lean_object* v___y_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_){
_start:
{
lean_object* v_res_2037_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_evalExtractLets_spec__0(v_00_u03b1_2026_, v_msg_2027_, v___y_2028_, v___y_2029_, v___y_2030_, v___y_2031_, v___y_2032_, v___y_2033_, v___y_2034_, v___y_2035_);
v_res_2037_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2037_, 0, _res.v0);
}
lean_dec(v___y_2035_);
lean_dec_ref(v___y_2034_);
lean_dec(v___y_2033_);
lean_dec_ref(v___y_2032_);
lean_dec(v___y_2031_);
lean_dec_ref(v___y_2030_);
lean_dec(v___y_2029_);
lean_dec_ref(v___y_2028_);
return v_res_2037_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalExtractLets___regBuiltin_Lean_Elab_Tactic_evalExtractLets__1(){
_start:
{
lean_object* v___x_2045_; lean_object* v___x_2046_; lean_object* v___x_2047_; lean_object* v___x_2048_; 
v___x_2045_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_2046_ = ((lean_object*)(l_Lean_Elab_Tactic_evalExtractLets___closed__2));
v___x_2047_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalExtractLets___regBuiltin_Lean_Elab_Tactic_evalExtractLets__1___closed__1));
v___x_2048_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalExtractLets___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2045_, v___x_2046_, v___x_2047_, v___x_2048_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalExtractLets___regBuiltin_Lean_Elab_Tactic_evalExtractLets__1___boxed(lean_object* v_a_2051_){
_start:
{
lean_object* v_res_2052_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalExtractLets___regBuiltin_Lean_Elab_Tactic_evalExtractLets__1();
v_res_2052_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2052_, 0, _res.v0);
}
return v_res_2052_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___lam__0(lean_object* v___x_2053_, lean_object* v_ctor_2054_, lean_object* v_args_2055_, lean_object* v___y_2056_, lean_object* v___y_2057_, lean_object* v___y_2058_, lean_object* v___y_2059_){
_start:
{
lean_object* v___x_2068_; uint8_t v___x_2069_; 
v___x_2068_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___lam__0___closed__0));
v___x_2069_ = lean_string_dec_eq(v_ctor_2054_, v___x_2068_);
if (v___x_2069_ == 0)
{
return l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__0___redArg();
}
else
{
lean_object* v___x_2072_; lean_object* v___x_2073_; uint8_t v___x_2074_; 
v___x_2072_ = lean_array_get_size(v_args_2055_);
v___x_2073_ = lean_unsigned_to_nat(1u);
v___x_2074_ = lean_nat_dec_eq(v___x_2072_, v___x_2073_);
if (v___x_2074_ == 0)
{
lean_object* v___x_2075_; lean_object* v___y_2076_; uint8_t v___y_2077_; uint8_t v_tag_2078_; 
v___x_2075_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___lam__0___closed__2, &l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___lam__0___closed__2_once, _init_l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___lam__0___closed__2);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr_spec__1___redArg(v___x_2075_, v___y_2056_, v___y_2057_, v___y_2058_, v___y_2059_);
v___y_2076_ = _res.v0;
v___y_2077_ = _res.v1;
}
v_tag_2078_ = 1;
struct lean_results_1 _res = {v___y_2076_, v_tag_2078_};
return _res;
}
else
{
goto v___jp_2061_;
}
}
v___jp_2061_:
{
lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___y_2064_; uint8_t v___y_2065_; 
v___x_2062_ = lean_unsigned_to_nat(0u);
v___x_2063_ = lean_array_get_borrowed(v___x_2053_, v_args_2055_, v___x_2062_);
lean_inc(v___x_2063_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr(v___x_2063_, v___y_2056_, v___y_2057_, v___y_2058_, v___y_2059_);
v___y_2064_ = _res.v0;
v___y_2065_ = _res.v1;
}
if (v___y_2065_ == 0)
{
uint8_t v_tag_2066_; 
v_tag_2066_ = 0;
struct lean_results_1 _res = {v___y_2064_, v_tag_2066_};
return _res;
}
else
{
uint8_t v_tag_2067_; 
v_tag_2067_ = 1;
struct lean_results_1 _res = {v___y_2064_, v_tag_2067_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___lam__0___boxed(lean_object* v___x_2079_, lean_object* v_ctor_2080_, lean_object* v_args_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_, lean_object* v___y_2084_, lean_object* v___y_2085_, lean_object* v___y_2086_){
_start:
{
lean_object* v_res_2087_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___lam__0(v___x_2079_, v_ctor_2080_, v_args_2081_, v___y_2082_, v___y_2083_, v___y_2084_, v___y_2085_);
v_res_2087_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2087_, 0, _res.v0);
}
lean_dec(v___y_2085_);
lean_dec_ref(v___y_2084_);
lean_dec(v___y_2083_);
lean_dec_ref(v___y_2082_);
lean_dec_ref(v_args_2081_);
lean_dec_ref(v_ctor_2080_);
lean_dec_ref(v___x_2079_);
return v_res_2087_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___closed__0(void){
_start:
{
lean_object* v___x_2088_; lean_object* v___f_2089_; 
v___x_2088_ = l_Lean_instInhabitedExpr;
v___f_2089_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___lam__0___boxed), 8, 1);
lean_closure_set(v___f_2089_, 0, v___x_2088_);
return v___f_2089_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr(lean_object* v_a_2095_, lean_object* v_a_2096_, lean_object* v_a_2097_, lean_object* v_a_2098_, lean_object* v_a_2099_){
_start:
{
lean_object* v___f_2101_; lean_object* v___x_2102_; 
v___f_2101_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___closed__0, &l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___closed__0_once, _init_l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___closed__0);
v___x_2102_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___closed__2));
return l_Lean_Elab_ConfigEval_EvalExpr_withSimpleEvalExpr___redArg(v___x_2102_, v___f_2101_, v_a_2095_, v_a_2096_, v_a_2097_, v_a_2098_, v_a_2099_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___boxed(lean_object* v_a_2105_, lean_object* v_a_2106_, lean_object* v_a_2107_, lean_object* v_a_2108_, lean_object* v_a_2109_, lean_object* v_a_2110_){
_start:
{
lean_object* v_res_2111_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr(v_a_2105_, v_a_2106_, v_a_2107_, v_a_2108_, v_a_2109_);
v_res_2111_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2111_, 0, _res.v0);
}
lean_dec(v_a_2109_);
lean_dec_ref(v_a_2108_);
lean_dec(v_a_2107_);
lean_dec_ref(v_a_2106_);
return v_res_2111_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig___closed__1(void){
_start:
{
lean_object* v___x_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; 
v___x_2113_ = lean_box(0);
v___x_2114_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___closed__2));
v___x_2115_ = l_Lean_Expr_const___override(v___x_2114_, v___x_2113_);
return v___x_2115_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig___closed__2(void){
_start:
{
lean_object* v___x_2116_; lean_object* v___x_2117_; 
v___x_2116_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig___closed__1, &l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig___closed__1_once, _init_l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig___closed__1);
v___x_2117_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2117_, 0, v___x_2116_);
return v___x_2117_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig___closed__3(void){
_start:
{
lean_object* v___x_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; 
v___x_2118_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig___closed__2, &l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig___closed__2_once, _init_l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig___closed__2);
v___x_2119_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig___closed__0));
v___x_2120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2120_, 0, v___x_2119_);
lean_ctor_set(v___x_2120_, 1, v___x_2118_);
return v___x_2120_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig(void){
_start:
{
lean_object* v___x_2121_; 
v___x_2121_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig___closed__3, &l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig___closed__3_once, _init_l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig___closed__3);
return v___x_2121_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem_spec__0___closed__0(void){
_start:
{
lean_object* v___x_2122_; lean_object* v___x_2123_; 
v___x_2122_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig___closed__1, &l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig___closed__1_once, _init_l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig___closed__1);
v___x_2123_ = l_Lean_MessageData_ofExpr(v___x_2122_);
return v___x_2123_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem_spec__0___closed__1(void){
_start:
{
lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; 
v___x_2124_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem_spec__0___closed__0, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem_spec__0___closed__0_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem_spec__0___closed__0);
v___x_2125_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__1, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__1_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__1);
v___x_2126_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2126_, 0, v___x_2125_);
lean_ctor_set(v___x_2126_, 1, v___x_2124_);
return v___x_2126_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem_spec__0___closed__2(void){
_start:
{
lean_object* v___x_2127_; lean_object* v___x_2128_; lean_object* v___x_2129_; 
v___x_2127_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__5, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__5_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__5);
v___x_2128_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem_spec__0___closed__1, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem_spec__0___closed__1_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem_spec__0___closed__1);
v___x_2129_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2129_, 0, v___x_2128_);
lean_ctor_set(v___x_2129_, 1, v___x_2127_);
return v___x_2129_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem_spec__0(lean_object* v_stx_2130_, lean_object* v_a_2131_, lean_object* v_a_2132_, lean_object* v_a_2133_, lean_object* v_a_2134_, lean_object* v_a_2135_, lean_object* v_a_2136_){
_start:
{
lean_object* v_ty_x3f_2138_; uint8_t v___x_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; lean_object* v___x_2142_; lean_object* v___x_2143_; lean_object* v_toCold_2144_; lean_object* v_currRecDepth_2145_; lean_object* v_ref_2146_; uint16_t v_optionFlags_2147_; uint8_t v_suppressElabErrors_2148_; uint8_t v_checkDeprecated_2149_; uint8_t v_isRecordingDeps_2150_; uint8_t v___x_2151_; lean_object* v_ref_2152_; lean_object* v___x_2153_; lean_object* v___y_2154_; uint8_t v___y_2155_; 
v_ty_x3f_2138_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig___closed__2, &l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig___closed__2_once, _init_l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig___closed__2);
v___x_2139_ = 1;
v___x_2140_ = lean_box(0);
v___x_2141_ = lean_box(v___x_2139_);
v___x_2142_ = lean_box(v___x_2139_);
lean_inc(v_stx_2130_);
v___x_2143_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_elabTermEnsuringType___boxed), 12, 5);
lean_closure_set(v___x_2143_, 0, v_stx_2130_);
lean_closure_set(v___x_2143_, 1, v_ty_x3f_2138_);
lean_closure_set(v___x_2143_, 2, v___x_2141_);
lean_closure_set(v___x_2143_, 3, v___x_2142_);
lean_closure_set(v___x_2143_, 4, v___x_2140_);
v_toCold_2144_ = lean_ctor_get(v_a_2135_, 0);
v_currRecDepth_2145_ = lean_ctor_get(v_a_2135_, 1);
v_ref_2146_ = lean_ctor_get(v_a_2135_, 2);
v_optionFlags_2147_ = lean_ctor_get_uint16(v_a_2135_, sizeof(void*)*3);
v_suppressElabErrors_2148_ = lean_ctor_get_uint8(v_a_2135_, sizeof(void*)*3 + 2);
v_checkDeprecated_2149_ = lean_ctor_get_uint8(v_a_2135_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2150_ = lean_ctor_get_uint8(v_a_2135_, sizeof(void*)*3 + 4);
v___x_2151_ = 1;
v_ref_2152_ = l_Lean_replaceRef(v_stx_2130_, v_ref_2146_);
lean_dec(v_stx_2130_);
lean_inc(v_currRecDepth_2145_);
lean_inc_ref(v_toCold_2144_);
v___x_2153_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2153_, 0, v_toCold_2144_);
lean_ctor_set(v___x_2153_, 1, v_currRecDepth_2145_);
lean_ctor_set(v___x_2153_, 2, v_ref_2152_);
lean_ctor_set_uint16(v___x_2153_, sizeof(void*)*3, v_optionFlags_2147_);
lean_ctor_set_uint8(v___x_2153_, sizeof(void*)*3 + 2, v_suppressElabErrors_2148_);
lean_ctor_set_uint8(v___x_2153_, sizeof(void*)*3 + 3, v_checkDeprecated_2149_);
lean_ctor_set_uint8(v___x_2153_, sizeof(void*)*3 + 4, v_isRecordingDeps_2150_);
{
struct lean_results_1 _res = l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_box(0), v___x_2143_, v___x_2151_, v_a_2131_, v_a_2132_, v_a_2133_, v_a_2134_, v___x_2153_, v_a_2136_);
v___y_2154_ = _res.v0;
v___y_2155_ = _res.v1;
}
if (v___y_2155_ == 0)
{
lean_object* v___y_2156_; uint8_t v___y_2157_; lean_object* v___y_2159_; lean_object* v___y_2160_; lean_object* v___y_2161_; lean_object* v___y_2162_; lean_object* v___y_2163_; lean_object* v___y_2164_; lean_object* v___y_2188_; lean_object* v___y_2189_; lean_object* v___y_2190_; lean_object* v___y_2191_; lean_object* v___y_2192_; lean_object* v___y_2193_; lean_object* v___y_2205_; lean_object* v___y_2206_; lean_object* v___y_2207_; lean_object* v___y_2208_; lean_object* v___y_2209_; lean_object* v___y_2210_; uint8_t v___x_2217_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__0___redArg(v___y_2154_, v_a_2134_);
v___y_2156_ = _res.v0;
v___y_2157_ = _res.v1;
}
v___x_2217_ = l_Lean_Expr_hasSorry(v___y_2156_);
if (v___x_2217_ == 0)
{
v___y_2188_ = v_a_2131_;
v___y_2189_ = v_a_2132_;
v___y_2190_ = v_a_2133_;
v___y_2191_ = v_a_2134_;
v___y_2192_ = v___x_2153_;
v___y_2193_ = v_a_2136_;
goto v___jp_2187_;
}
else
{
uint8_t v___x_2218_; 
v___x_2218_ = l_Lean_Expr_hasSyntheticSorry(v___y_2156_);
if (v___x_2218_ == 0)
{
v___y_2205_ = v_a_2131_;
v___y_2206_ = v_a_2132_;
v___y_2207_ = v_a_2133_;
v___y_2208_ = v_a_2134_;
v___y_2209_ = v___x_2153_;
v___y_2210_ = v_a_2136_;
goto v___jp_2204_;
}
else
{
lean_object* v___y_2219_; uint8_t v___y_2220_; uint8_t v_tag_2221_; 
lean_dec(v___y_2156_);
lean_dec_ref_known(v___x_2153_, 3);
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__2___redArg();
v___y_2219_ = _res.v0;
v___y_2220_ = _res.v1;
}
v_tag_2221_ = 1;
struct lean_results_1 _res = {v___y_2219_, v_tag_2221_};
return _res;
}
}
v___jp_2158_:
{
lean_object* v___x_2165_; lean_object* v___y_2166_; uint8_t v___y_2167_; 
v___x_2165_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_inc(v___y_2156_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr(v___y_2156_, v___y_2161_, v___y_2162_, v___y_2163_, v___y_2164_);
v___y_2166_ = _res.v0;
v___y_2167_ = _res.v1;
}
if (v___y_2167_ == 0)
{
lean_dec_ref(v___y_2163_);
lean_dec(v___y_2156_);
struct lean_results_1 _res = {v___y_2166_, v___y_2167_};
return _res;
}
else
{
uint8_t v___x_2168_; 
v___x_2168_ = l_Lean_Exception_isInterrupt(v___y_2166_);
if (v___x_2168_ == 0)
{
uint8_t v___x_2169_; 
lean_inc(v___y_2166_);
v___x_2169_ = l_Lean_Exception_isRuntime(v___y_2166_);
if (v___x_2169_ == 0)
{
if (lean_obj_tag(v___y_2166_) == 0)
{
lean_dec_ref(v___y_2163_);
lean_dec(v___y_2156_);
struct lean_results_1 _res = {v___y_2166_, v___y_2167_};
return _res;
}
else
{
lean_object* v_id_2170_; uint8_t v___x_2171_; 
v_id_2170_ = lean_ctor_get(v___y_2166_, 0);
v___x_2171_ = l_Lean_instBEqInternalExceptionId_beq(v___x_2165_, v_id_2170_);
if (v___x_2171_ == 0)
{
lean_dec_ref(v___y_2163_);
lean_dec(v___y_2156_);
struct lean_results_1 _res = {v___y_2166_, v___y_2167_};
return _res;
}
else
{
lean_object* v___x_2173_; uint8_t v_isShared_2174_; uint8_t v_isSharedCheck_2184_; 
v_isSharedCheck_2184_ = !lean_is_exclusive(v___y_2166_);
if (v_isSharedCheck_2184_ == 0)
{
lean_object* v_unused_2185_; lean_object* v_unused_2186_; 
v_unused_2185_ = lean_ctor_get(v___y_2166_, 1);
lean_dec(v_unused_2185_);
v_unused_2186_ = lean_ctor_get(v___y_2166_, 0);
lean_dec(v_unused_2186_);
v___x_2173_ = v___y_2166_;
v_isShared_2174_ = v_isSharedCheck_2184_;
goto v_resetjp_2172_;
}
else
{
lean_dec(v___y_2166_);
v___x_2173_ = lean_box(0);
v_isShared_2174_ = v_isSharedCheck_2184_;
goto v_resetjp_2172_;
}
v_resetjp_2172_:
{
lean_object* v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; lean_object* v___x_2179_; 
v___x_2175_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem_spec__0___closed__2, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem_spec__0___closed__2_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem_spec__0___closed__2);
v___x_2176_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__8, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__8_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__8);
v___x_2177_ = l_Lean_indentExpr(v___y_2156_);
if (v_isShared_2174_ == 0)
{
lean_ctor_set_tag(v___x_2173_, 8);
lean_ctor_set(v___x_2173_, 1, v___x_2177_);
lean_ctor_set(v___x_2173_, 0, v___x_2176_);
v___x_2179_ = v___x_2173_;
goto v_reusejp_2178_;
}
else
{
lean_object* v_reuseFailAlloc_2183_; 
v_reuseFailAlloc_2183_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2183_, 0, v___x_2176_);
lean_ctor_set(v_reuseFailAlloc_2183_, 1, v___x_2177_);
v___x_2179_ = v_reuseFailAlloc_2183_;
goto v_reusejp_2178_;
}
v_reusejp_2178_:
{
lean_object* v___x_2180_; lean_object* v___y_2181_; uint8_t v___y_2182_; 
v___x_2180_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2180_, 0, v___x_2179_);
lean_ctor_set(v___x_2180_, 1, v___x_2175_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1___redArg(v___x_2180_, v___y_2159_, v___y_2160_, v___y_2161_, v___y_2162_, v___y_2163_, v___y_2164_);
v___y_2181_ = _res.v0;
v___y_2182_ = _res.v1;
}
lean_dec_ref(v___y_2163_);
struct lean_results_1 _res = {v___y_2181_, v___y_2182_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v___y_2163_);
lean_dec(v___y_2156_);
struct lean_results_1 _res = {v___y_2166_, v___y_2167_};
return _res;
}
}
else
{
lean_dec_ref(v___y_2163_);
lean_dec(v___y_2156_);
struct lean_results_1 _res = {v___y_2166_, v___y_2167_};
return _res;
}
}
}
v___jp_2187_:
{
lean_object* v___y_2194_; uint8_t v___y_2195_; 
lean_inc(v___y_2156_);
{
struct lean_results_1 _res = l_Lean_Meta_getMVars(v___y_2156_, v___y_2190_, v___y_2191_, v___y_2192_, v___y_2193_);
v___y_2194_ = _res.v0;
v___y_2195_ = _res.v1;
}
if (v___y_2195_ == 0)
{
lean_object* v___y_2196_; uint8_t v___y_2197_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_logUnassignedUsingErrorInfos(v___y_2194_, v___x_2140_, v___y_2188_, v___y_2189_, v___y_2190_, v___y_2191_, v___y_2192_, v___y_2193_);
v___y_2196_ = _res.v0;
v___y_2197_ = _res.v1;
}
lean_dec(v___y_2194_);
if (v___y_2197_ == 0)
{
uint8_t v___x_2198_; 
v___x_2198_ = lean_unbox(v___y_2196_);
lean_dec(v___y_2196_);
if (v___x_2198_ == 0)
{
v___y_2159_ = v___y_2188_;
v___y_2160_ = v___y_2189_;
v___y_2161_ = v___y_2190_;
v___y_2162_ = v___y_2191_;
v___y_2163_ = v___y_2192_;
v___y_2164_ = v___y_2193_;
goto v___jp_2158_;
}
else
{
lean_object* v___y_2199_; uint8_t v___y_2200_; uint8_t v_tag_2201_; 
lean_dec_ref(v___y_2192_);
lean_dec(v___y_2156_);
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__2___redArg();
v___y_2199_ = _res.v0;
v___y_2200_ = _res.v1;
}
v_tag_2201_ = 1;
struct lean_results_1 _res = {v___y_2199_, v_tag_2201_};
return _res;
}
}
else
{
uint8_t v_tag_2202_; 
lean_dec_ref(v___y_2192_);
lean_dec(v___y_2156_);
v_tag_2202_ = 1;
struct lean_results_1 _res = {v___y_2196_, v_tag_2202_};
return _res;
}
}
else
{
uint8_t v_tag_2203_; 
lean_dec_ref(v___y_2192_);
lean_dec(v___y_2156_);
v_tag_2203_ = 1;
struct lean_results_1 _res = {v___y_2194_, v_tag_2203_};
return _res;
}
}
v___jp_2204_:
{
lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; lean_object* v___y_2214_; uint8_t v___y_2215_; uint8_t v_tag_2216_; 
v___x_2211_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__10, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__10_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0___closed__10);
v___x_2212_ = l_Lean_indentExpr(v___y_2156_);
v___x_2213_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2213_, 0, v___x_2211_);
lean_ctor_set(v___x_2213_, 1, v___x_2212_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem_spec__0_spec__1___redArg(v___x_2213_, v___y_2205_, v___y_2206_, v___y_2207_, v___y_2208_, v___y_2209_, v___y_2210_);
v___y_2214_ = _res.v0;
v___y_2215_ = _res.v1;
}
lean_dec_ref(v___y_2209_);
v_tag_2216_ = 1;
struct lean_results_1 _res = {v___y_2214_, v_tag_2216_};
return _res;
}
}
else
{
uint8_t v_tag_2222_; 
lean_dec_ref_known(v___x_2153_, 3);
v_tag_2222_ = 1;
struct lean_results_1 _res = {v___y_2154_, v_tag_2222_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem_spec__0___boxed(lean_object* v_stx_2223_, lean_object* v_a_2224_, lean_object* v_a_2225_, lean_object* v_a_2226_, lean_object* v_a_2227_, lean_object* v_a_2228_, lean_object* v_a_2229_, lean_object* v_a_2230_){
_start:
{
lean_object* v_res_2231_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem_spec__0(v_stx_2223_, v_a_2224_, v_a_2225_, v_a_2226_, v_a_2227_, v_a_2228_, v_a_2229_);
v_res_2231_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2231_, 0, _res.v0);
}
lean_dec(v_a_2229_);
lean_dec_ref(v_a_2228_);
lean_dec(v_a_2227_);
lean_dec_ref(v_a_2226_);
lean_dec(v_a_2225_);
lean_dec_ref(v_a_2224_);
return v_res_2231_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem___lam__0(lean_object* v_config_2234_, lean_object* v_item_2235_, lean_object* v___y_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_){
_start:
{
lean_object* v_item_2244_; lean_object* v___x_2248_; lean_object* v___y_2249_; uint8_t v___y_2250_; 
v___x_2248_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___closed__2));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo(v_item_2235_, v___x_2248_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
v___y_2249_ = _res.v0;
v___y_2250_ = _res.v1;
}
if (v___y_2250_ == 0)
{
uint8_t v___x_2251_; 
lean_dec(v___y_2249_);
v___x_2251_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v_item_2235_);
if (v___x_2251_ == 0)
{
lean_object* v___x_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; uint8_t v___x_2255_; 
v___x_2252_ = l_Lean_Elab_ConfigEval_ConfigItem_getRootStr(v_item_2235_);
lean_inc_ref(v_item_2235_);
v___x_2253_ = l_Lean_Elab_ConfigEval_ConfigItem_shift(v_item_2235_);
v___x_2254_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__1));
v___x_2255_ = lean_string_dec_lt(v___x_2252_, v___x_2254_);
if (v___x_2255_ == 0)
{
lean_object* v___x_2256_; uint8_t v___x_2257_; 
v___x_2256_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__2));
v___x_2257_ = lean_string_dec_lt(v___x_2252_, v___x_2256_);
if (v___x_2257_ == 0)
{
uint8_t v___x_2258_; 
v___x_2258_ = lean_string_dec_eq(v___x_2252_, v___x_2256_);
if (v___x_2258_ == 0)
{
lean_object* v___x_2259_; uint8_t v___x_2260_; 
v___x_2259_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__3));
v___x_2260_ = lean_string_dec_eq(v___x_2252_, v___x_2259_);
if (v___x_2260_ == 0)
{
lean_object* v___x_2261_; uint8_t v___x_2262_; 
v___x_2261_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__4));
v___x_2262_ = lean_string_dec_eq(v___x_2252_, v___x_2261_);
lean_dec_ref(v___x_2252_);
if (v___x_2262_ == 0)
{
lean_dec_ref(v_item_2235_);
lean_dec_ref(v_config_2234_);
v_item_2244_ = v___x_2253_;
goto v___jp_2243_;
}
else
{
lean_object* v___x_2263_; lean_object* v___y_2264_; uint8_t v___y_2265_; 
v___x_2263_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__5));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_2235_, v___x_2263_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
v___y_2264_ = _res.v0;
v___y_2265_ = _res.v1;
}
if (v___y_2265_ == 0)
{
uint8_t v___x_2266_; 
lean_dec(v___y_2264_);
v___x_2266_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2253_);
if (v___x_2266_ == 0)
{
lean_dec_ref(v_item_2235_);
lean_dec_ref(v_config_2234_);
v_item_2244_ = v___x_2253_;
goto v___jp_2243_;
}
else
{
lean_object* v___y_2267_; uint8_t v___y_2268_; 
lean_dec_ref(v___x_2253_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_2235_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
v___y_2267_ = _res.v0;
v___y_2268_ = _res.v1;
}
if (v___y_2268_ == 0)
{
uint8_t v_proofs_2269_; uint8_t v_types_2270_; uint8_t v_implicits_2271_; uint8_t v_descend_2272_; uint8_t v_underBinder_2273_; uint8_t v_merge_2274_; uint8_t v_useContext_2275_; uint8_t v_onlyGivenNames_2276_; uint8_t v_preserveBinderNames_2277_; uint8_t v_lift_2278_; lean_object* v___x_2280_; uint8_t v_isShared_2281_; uint8_t v_isSharedCheck_2287_; 
v_proofs_2269_ = lean_ctor_get_uint8(v_config_2234_, 0);
v_types_2270_ = lean_ctor_get_uint8(v_config_2234_, 1);
v_implicits_2271_ = lean_ctor_get_uint8(v_config_2234_, 2);
v_descend_2272_ = lean_ctor_get_uint8(v_config_2234_, 3);
v_underBinder_2273_ = lean_ctor_get_uint8(v_config_2234_, 4);
v_merge_2274_ = lean_ctor_get_uint8(v_config_2234_, 6);
v_useContext_2275_ = lean_ctor_get_uint8(v_config_2234_, 7);
v_onlyGivenNames_2276_ = lean_ctor_get_uint8(v_config_2234_, 8);
v_preserveBinderNames_2277_ = lean_ctor_get_uint8(v_config_2234_, 9);
v_lift_2278_ = lean_ctor_get_uint8(v_config_2234_, 10);
v_isSharedCheck_2287_ = !lean_is_exclusive(v_config_2234_);
if (v_isSharedCheck_2287_ == 0)
{
v___x_2280_ = v_config_2234_;
v_isShared_2281_ = v_isSharedCheck_2287_;
goto v_resetjp_2279_;
}
else
{
lean_dec(v_config_2234_);
v___x_2280_ = lean_box(0);
v_isShared_2281_ = v_isSharedCheck_2287_;
goto v_resetjp_2279_;
}
v_resetjp_2279_:
{
lean_object* v___x_2283_; 
if (v_isShared_2281_ == 0)
{
v___x_2283_ = v___x_2280_;
goto v_reusejp_2282_;
}
else
{
lean_object* v_reuseFailAlloc_2286_; 
v_reuseFailAlloc_2286_ = lean_alloc_ctor(0, 0, 11);
lean_ctor_set_uint8(v_reuseFailAlloc_2286_, 0, v_proofs_2269_);
lean_ctor_set_uint8(v_reuseFailAlloc_2286_, 1, v_types_2270_);
lean_ctor_set_uint8(v_reuseFailAlloc_2286_, 2, v_implicits_2271_);
lean_ctor_set_uint8(v_reuseFailAlloc_2286_, 3, v_descend_2272_);
lean_ctor_set_uint8(v_reuseFailAlloc_2286_, 4, v_underBinder_2273_);
v___x_2283_ = v_reuseFailAlloc_2286_;
goto v_reusejp_2282_;
}
v_reusejp_2282_:
{
uint8_t v___x_2284_; uint8_t v_tag_2285_; 
v___x_2284_ = lean_unbox(v___y_2267_);
lean_dec(v___y_2267_);
lean_ctor_set_uint8(v___x_2283_, 5, v___x_2284_);
lean_ctor_set_uint8(v___x_2283_, 6, v_merge_2274_);
lean_ctor_set_uint8(v___x_2283_, 7, v_useContext_2275_);
lean_ctor_set_uint8(v___x_2283_, 8, v_onlyGivenNames_2276_);
lean_ctor_set_uint8(v___x_2283_, 9, v_preserveBinderNames_2277_);
lean_ctor_set_uint8(v___x_2283_, 10, v_lift_2278_);
v_tag_2285_ = 0;
struct lean_results_1 _res = {v___x_2283_, v_tag_2285_};
return _res;
}
}
}
else
{
uint8_t v_tag_2288_; 
lean_dec_ref(v_config_2234_);
v_tag_2288_ = 1;
struct lean_results_1 _res = {v___y_2267_, v_tag_2288_};
return _res;
}
}
}
else
{
uint8_t v_tag_2289_; 
lean_dec_ref(v___x_2253_);
lean_dec_ref(v_item_2235_);
lean_dec_ref(v_config_2234_);
v_tag_2289_ = 1;
struct lean_results_1 _res = {v___y_2264_, v_tag_2289_};
return _res;
}
}
}
else
{
lean_object* v___x_2290_; lean_object* v___y_2291_; uint8_t v___y_2292_; 
lean_dec_ref(v___x_2252_);
v___x_2290_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__6));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_2235_, v___x_2290_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
v___y_2291_ = _res.v0;
v___y_2292_ = _res.v1;
}
if (v___y_2292_ == 0)
{
uint8_t v___x_2293_; 
lean_dec(v___y_2291_);
v___x_2293_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2253_);
if (v___x_2293_ == 0)
{
lean_dec_ref(v_item_2235_);
lean_dec_ref(v_config_2234_);
v_item_2244_ = v___x_2253_;
goto v___jp_2243_;
}
else
{
lean_object* v___y_2294_; uint8_t v___y_2295_; 
lean_dec_ref(v___x_2253_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_2235_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
v___y_2294_ = _res.v0;
v___y_2295_ = _res.v1;
}
if (v___y_2295_ == 0)
{
uint8_t v_proofs_2296_; uint8_t v_types_2297_; uint8_t v_implicits_2298_; uint8_t v_descend_2299_; uint8_t v_underBinder_2300_; uint8_t v_usedOnly_2301_; uint8_t v_merge_2302_; uint8_t v_onlyGivenNames_2303_; uint8_t v_preserveBinderNames_2304_; uint8_t v_lift_2305_; lean_object* v___x_2307_; uint8_t v_isShared_2308_; uint8_t v_isSharedCheck_2314_; 
v_proofs_2296_ = lean_ctor_get_uint8(v_config_2234_, 0);
v_types_2297_ = lean_ctor_get_uint8(v_config_2234_, 1);
v_implicits_2298_ = lean_ctor_get_uint8(v_config_2234_, 2);
v_descend_2299_ = lean_ctor_get_uint8(v_config_2234_, 3);
v_underBinder_2300_ = lean_ctor_get_uint8(v_config_2234_, 4);
v_usedOnly_2301_ = lean_ctor_get_uint8(v_config_2234_, 5);
v_merge_2302_ = lean_ctor_get_uint8(v_config_2234_, 6);
v_onlyGivenNames_2303_ = lean_ctor_get_uint8(v_config_2234_, 8);
v_preserveBinderNames_2304_ = lean_ctor_get_uint8(v_config_2234_, 9);
v_lift_2305_ = lean_ctor_get_uint8(v_config_2234_, 10);
v_isSharedCheck_2314_ = !lean_is_exclusive(v_config_2234_);
if (v_isSharedCheck_2314_ == 0)
{
v___x_2307_ = v_config_2234_;
v_isShared_2308_ = v_isSharedCheck_2314_;
goto v_resetjp_2306_;
}
else
{
lean_dec(v_config_2234_);
v___x_2307_ = lean_box(0);
v_isShared_2308_ = v_isSharedCheck_2314_;
goto v_resetjp_2306_;
}
v_resetjp_2306_:
{
lean_object* v___x_2310_; 
if (v_isShared_2308_ == 0)
{
v___x_2310_ = v___x_2307_;
goto v_reusejp_2309_;
}
else
{
lean_object* v_reuseFailAlloc_2313_; 
v_reuseFailAlloc_2313_ = lean_alloc_ctor(0, 0, 11);
lean_ctor_set_uint8(v_reuseFailAlloc_2313_, 0, v_proofs_2296_);
lean_ctor_set_uint8(v_reuseFailAlloc_2313_, 1, v_types_2297_);
lean_ctor_set_uint8(v_reuseFailAlloc_2313_, 2, v_implicits_2298_);
lean_ctor_set_uint8(v_reuseFailAlloc_2313_, 3, v_descend_2299_);
lean_ctor_set_uint8(v_reuseFailAlloc_2313_, 4, v_underBinder_2300_);
lean_ctor_set_uint8(v_reuseFailAlloc_2313_, 5, v_usedOnly_2301_);
lean_ctor_set_uint8(v_reuseFailAlloc_2313_, 6, v_merge_2302_);
v___x_2310_ = v_reuseFailAlloc_2313_;
goto v_reusejp_2309_;
}
v_reusejp_2309_:
{
uint8_t v___x_2311_; uint8_t v_tag_2312_; 
v___x_2311_ = lean_unbox(v___y_2294_);
lean_dec(v___y_2294_);
lean_ctor_set_uint8(v___x_2310_, 7, v___x_2311_);
lean_ctor_set_uint8(v___x_2310_, 8, v_onlyGivenNames_2303_);
lean_ctor_set_uint8(v___x_2310_, 9, v_preserveBinderNames_2304_);
lean_ctor_set_uint8(v___x_2310_, 10, v_lift_2305_);
v_tag_2312_ = 0;
struct lean_results_1 _res = {v___x_2310_, v_tag_2312_};
return _res;
}
}
}
else
{
uint8_t v_tag_2315_; 
lean_dec_ref(v_config_2234_);
v_tag_2315_ = 1;
struct lean_results_1 _res = {v___y_2294_, v_tag_2315_};
return _res;
}
}
}
else
{
uint8_t v_tag_2316_; 
lean_dec_ref(v___x_2253_);
lean_dec_ref(v_item_2235_);
lean_dec_ref(v_config_2234_);
v_tag_2316_ = 1;
struct lean_results_1 _res = {v___y_2291_, v_tag_2316_};
return _res;
}
}
}
else
{
lean_object* v___x_2317_; lean_object* v___y_2318_; uint8_t v___y_2319_; 
lean_dec_ref(v___x_2252_);
v___x_2317_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__7));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_2235_, v___x_2317_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
v___y_2318_ = _res.v0;
v___y_2319_ = _res.v1;
}
if (v___y_2319_ == 0)
{
uint8_t v___x_2320_; 
lean_dec(v___y_2318_);
v___x_2320_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2253_);
if (v___x_2320_ == 0)
{
lean_dec_ref(v_item_2235_);
lean_dec_ref(v_config_2234_);
v_item_2244_ = v___x_2253_;
goto v___jp_2243_;
}
else
{
lean_object* v___y_2321_; uint8_t v___y_2322_; 
lean_dec_ref(v___x_2253_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_2235_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
v___y_2321_ = _res.v0;
v___y_2322_ = _res.v1;
}
if (v___y_2322_ == 0)
{
uint8_t v_proofs_2323_; uint8_t v_types_2324_; uint8_t v_implicits_2325_; uint8_t v_descend_2326_; uint8_t v_usedOnly_2327_; uint8_t v_merge_2328_; uint8_t v_useContext_2329_; uint8_t v_onlyGivenNames_2330_; uint8_t v_preserveBinderNames_2331_; uint8_t v_lift_2332_; lean_object* v___x_2334_; uint8_t v_isShared_2335_; uint8_t v_isSharedCheck_2341_; 
v_proofs_2323_ = lean_ctor_get_uint8(v_config_2234_, 0);
v_types_2324_ = lean_ctor_get_uint8(v_config_2234_, 1);
v_implicits_2325_ = lean_ctor_get_uint8(v_config_2234_, 2);
v_descend_2326_ = lean_ctor_get_uint8(v_config_2234_, 3);
v_usedOnly_2327_ = lean_ctor_get_uint8(v_config_2234_, 5);
v_merge_2328_ = lean_ctor_get_uint8(v_config_2234_, 6);
v_useContext_2329_ = lean_ctor_get_uint8(v_config_2234_, 7);
v_onlyGivenNames_2330_ = lean_ctor_get_uint8(v_config_2234_, 8);
v_preserveBinderNames_2331_ = lean_ctor_get_uint8(v_config_2234_, 9);
v_lift_2332_ = lean_ctor_get_uint8(v_config_2234_, 10);
v_isSharedCheck_2341_ = !lean_is_exclusive(v_config_2234_);
if (v_isSharedCheck_2341_ == 0)
{
v___x_2334_ = v_config_2234_;
v_isShared_2335_ = v_isSharedCheck_2341_;
goto v_resetjp_2333_;
}
else
{
lean_dec(v_config_2234_);
v___x_2334_ = lean_box(0);
v_isShared_2335_ = v_isSharedCheck_2341_;
goto v_resetjp_2333_;
}
v_resetjp_2333_:
{
lean_object* v___x_2337_; 
if (v_isShared_2335_ == 0)
{
v___x_2337_ = v___x_2334_;
goto v_reusejp_2336_;
}
else
{
lean_object* v_reuseFailAlloc_2340_; 
v_reuseFailAlloc_2340_ = lean_alloc_ctor(0, 0, 11);
lean_ctor_set_uint8(v_reuseFailAlloc_2340_, 0, v_proofs_2323_);
lean_ctor_set_uint8(v_reuseFailAlloc_2340_, 1, v_types_2324_);
lean_ctor_set_uint8(v_reuseFailAlloc_2340_, 2, v_implicits_2325_);
lean_ctor_set_uint8(v_reuseFailAlloc_2340_, 3, v_descend_2326_);
v___x_2337_ = v_reuseFailAlloc_2340_;
goto v_reusejp_2336_;
}
v_reusejp_2336_:
{
uint8_t v___x_2338_; uint8_t v_tag_2339_; 
v___x_2338_ = lean_unbox(v___y_2321_);
lean_dec(v___y_2321_);
lean_ctor_set_uint8(v___x_2337_, 4, v___x_2338_);
lean_ctor_set_uint8(v___x_2337_, 5, v_usedOnly_2327_);
lean_ctor_set_uint8(v___x_2337_, 6, v_merge_2328_);
lean_ctor_set_uint8(v___x_2337_, 7, v_useContext_2329_);
lean_ctor_set_uint8(v___x_2337_, 8, v_onlyGivenNames_2330_);
lean_ctor_set_uint8(v___x_2337_, 9, v_preserveBinderNames_2331_);
lean_ctor_set_uint8(v___x_2337_, 10, v_lift_2332_);
v_tag_2339_ = 0;
struct lean_results_1 _res = {v___x_2337_, v_tag_2339_};
return _res;
}
}
}
else
{
uint8_t v_tag_2342_; 
lean_dec_ref(v_config_2234_);
v_tag_2342_ = 1;
struct lean_results_1 _res = {v___y_2321_, v_tag_2342_};
return _res;
}
}
}
else
{
uint8_t v_tag_2343_; 
lean_dec_ref(v___x_2253_);
lean_dec_ref(v_item_2235_);
lean_dec_ref(v_config_2234_);
v_tag_2343_ = 1;
struct lean_results_1 _res = {v___y_2318_, v_tag_2343_};
return _res;
}
}
}
else
{
uint8_t v___x_2344_; 
v___x_2344_ = lean_string_dec_eq(v___x_2252_, v___x_2254_);
if (v___x_2344_ == 0)
{
lean_object* v___x_2345_; uint8_t v___x_2346_; 
v___x_2345_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__8));
v___x_2346_ = lean_string_dec_eq(v___x_2252_, v___x_2345_);
if (v___x_2346_ == 0)
{
lean_object* v___x_2347_; uint8_t v___x_2348_; 
v___x_2347_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__9));
v___x_2348_ = lean_string_dec_eq(v___x_2252_, v___x_2347_);
lean_dec_ref(v___x_2252_);
if (v___x_2348_ == 0)
{
lean_dec_ref(v_item_2235_);
lean_dec_ref(v_config_2234_);
v_item_2244_ = v___x_2253_;
goto v___jp_2243_;
}
else
{
lean_object* v___x_2349_; lean_object* v___y_2350_; uint8_t v___y_2351_; 
v___x_2349_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__10));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_2235_, v___x_2349_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
v___y_2350_ = _res.v0;
v___y_2351_ = _res.v1;
}
if (v___y_2351_ == 0)
{
uint8_t v___x_2352_; 
lean_dec(v___y_2350_);
v___x_2352_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2253_);
if (v___x_2352_ == 0)
{
lean_dec_ref(v_item_2235_);
lean_dec_ref(v_config_2234_);
v_item_2244_ = v___x_2253_;
goto v___jp_2243_;
}
else
{
lean_object* v___y_2353_; uint8_t v___y_2354_; 
lean_dec_ref(v___x_2253_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_2235_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
v___y_2353_ = _res.v0;
v___y_2354_ = _res.v1;
}
if (v___y_2354_ == 0)
{
uint8_t v_proofs_2355_; uint8_t v_implicits_2356_; uint8_t v_descend_2357_; uint8_t v_underBinder_2358_; uint8_t v_usedOnly_2359_; uint8_t v_merge_2360_; uint8_t v_useContext_2361_; uint8_t v_onlyGivenNames_2362_; uint8_t v_preserveBinderNames_2363_; uint8_t v_lift_2364_; lean_object* v___x_2366_; uint8_t v_isShared_2367_; uint8_t v_isSharedCheck_2373_; 
v_proofs_2355_ = lean_ctor_get_uint8(v_config_2234_, 0);
v_implicits_2356_ = lean_ctor_get_uint8(v_config_2234_, 2);
v_descend_2357_ = lean_ctor_get_uint8(v_config_2234_, 3);
v_underBinder_2358_ = lean_ctor_get_uint8(v_config_2234_, 4);
v_usedOnly_2359_ = lean_ctor_get_uint8(v_config_2234_, 5);
v_merge_2360_ = lean_ctor_get_uint8(v_config_2234_, 6);
v_useContext_2361_ = lean_ctor_get_uint8(v_config_2234_, 7);
v_onlyGivenNames_2362_ = lean_ctor_get_uint8(v_config_2234_, 8);
v_preserveBinderNames_2363_ = lean_ctor_get_uint8(v_config_2234_, 9);
v_lift_2364_ = lean_ctor_get_uint8(v_config_2234_, 10);
v_isSharedCheck_2373_ = !lean_is_exclusive(v_config_2234_);
if (v_isSharedCheck_2373_ == 0)
{
v___x_2366_ = v_config_2234_;
v_isShared_2367_ = v_isSharedCheck_2373_;
goto v_resetjp_2365_;
}
else
{
lean_dec(v_config_2234_);
v___x_2366_ = lean_box(0);
v_isShared_2367_ = v_isSharedCheck_2373_;
goto v_resetjp_2365_;
}
v_resetjp_2365_:
{
lean_object* v___x_2369_; 
if (v_isShared_2367_ == 0)
{
v___x_2369_ = v___x_2366_;
goto v_reusejp_2368_;
}
else
{
lean_object* v_reuseFailAlloc_2372_; 
v_reuseFailAlloc_2372_ = lean_alloc_ctor(0, 0, 11);
lean_ctor_set_uint8(v_reuseFailAlloc_2372_, 0, v_proofs_2355_);
v___x_2369_ = v_reuseFailAlloc_2372_;
goto v_reusejp_2368_;
}
v_reusejp_2368_:
{
uint8_t v___x_2370_; uint8_t v_tag_2371_; 
v___x_2370_ = lean_unbox(v___y_2353_);
lean_dec(v___y_2353_);
lean_ctor_set_uint8(v___x_2369_, 1, v___x_2370_);
lean_ctor_set_uint8(v___x_2369_, 2, v_implicits_2356_);
lean_ctor_set_uint8(v___x_2369_, 3, v_descend_2357_);
lean_ctor_set_uint8(v___x_2369_, 4, v_underBinder_2358_);
lean_ctor_set_uint8(v___x_2369_, 5, v_usedOnly_2359_);
lean_ctor_set_uint8(v___x_2369_, 6, v_merge_2360_);
lean_ctor_set_uint8(v___x_2369_, 7, v_useContext_2361_);
lean_ctor_set_uint8(v___x_2369_, 8, v_onlyGivenNames_2362_);
lean_ctor_set_uint8(v___x_2369_, 9, v_preserveBinderNames_2363_);
lean_ctor_set_uint8(v___x_2369_, 10, v_lift_2364_);
v_tag_2371_ = 0;
struct lean_results_1 _res = {v___x_2369_, v_tag_2371_};
return _res;
}
}
}
else
{
uint8_t v_tag_2374_; 
lean_dec_ref(v_config_2234_);
v_tag_2374_ = 1;
struct lean_results_1 _res = {v___y_2353_, v_tag_2374_};
return _res;
}
}
}
else
{
uint8_t v_tag_2375_; 
lean_dec_ref(v___x_2253_);
lean_dec_ref(v_item_2235_);
lean_dec_ref(v_config_2234_);
v_tag_2375_ = 1;
struct lean_results_1 _res = {v___y_2350_, v_tag_2375_};
return _res;
}
}
}
else
{
lean_object* v___x_2376_; lean_object* v___y_2377_; uint8_t v___y_2378_; 
lean_dec_ref(v___x_2252_);
v___x_2376_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__11));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_2235_, v___x_2376_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
v___y_2377_ = _res.v0;
v___y_2378_ = _res.v1;
}
if (v___y_2378_ == 0)
{
uint8_t v___x_2379_; 
lean_dec(v___y_2377_);
v___x_2379_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2253_);
if (v___x_2379_ == 0)
{
lean_dec_ref(v_item_2235_);
lean_dec_ref(v_config_2234_);
v_item_2244_ = v___x_2253_;
goto v___jp_2243_;
}
else
{
lean_object* v___y_2380_; uint8_t v___y_2381_; 
lean_dec_ref(v___x_2253_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_2235_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
v___y_2380_ = _res.v0;
v___y_2381_ = _res.v1;
}
if (v___y_2381_ == 0)
{
uint8_t v_types_2382_; uint8_t v_implicits_2383_; uint8_t v_descend_2384_; uint8_t v_underBinder_2385_; uint8_t v_usedOnly_2386_; uint8_t v_merge_2387_; uint8_t v_useContext_2388_; uint8_t v_onlyGivenNames_2389_; uint8_t v_preserveBinderNames_2390_; uint8_t v_lift_2391_; lean_object* v___x_2393_; uint8_t v_isShared_2394_; uint8_t v_isSharedCheck_2400_; 
v_types_2382_ = lean_ctor_get_uint8(v_config_2234_, 1);
v_implicits_2383_ = lean_ctor_get_uint8(v_config_2234_, 2);
v_descend_2384_ = lean_ctor_get_uint8(v_config_2234_, 3);
v_underBinder_2385_ = lean_ctor_get_uint8(v_config_2234_, 4);
v_usedOnly_2386_ = lean_ctor_get_uint8(v_config_2234_, 5);
v_merge_2387_ = lean_ctor_get_uint8(v_config_2234_, 6);
v_useContext_2388_ = lean_ctor_get_uint8(v_config_2234_, 7);
v_onlyGivenNames_2389_ = lean_ctor_get_uint8(v_config_2234_, 8);
v_preserveBinderNames_2390_ = lean_ctor_get_uint8(v_config_2234_, 9);
v_lift_2391_ = lean_ctor_get_uint8(v_config_2234_, 10);
v_isSharedCheck_2400_ = !lean_is_exclusive(v_config_2234_);
if (v_isSharedCheck_2400_ == 0)
{
v___x_2393_ = v_config_2234_;
v_isShared_2394_ = v_isSharedCheck_2400_;
goto v_resetjp_2392_;
}
else
{
lean_dec(v_config_2234_);
v___x_2393_ = lean_box(0);
v_isShared_2394_ = v_isSharedCheck_2400_;
goto v_resetjp_2392_;
}
v_resetjp_2392_:
{
lean_object* v___x_2396_; 
if (v_isShared_2394_ == 0)
{
v___x_2396_ = v___x_2393_;
goto v_reusejp_2395_;
}
else
{
lean_object* v_reuseFailAlloc_2399_; 
v_reuseFailAlloc_2399_ = lean_alloc_ctor(0, 0, 11);
v___x_2396_ = v_reuseFailAlloc_2399_;
goto v_reusejp_2395_;
}
v_reusejp_2395_:
{
uint8_t v___x_2397_; uint8_t v_tag_2398_; 
v___x_2397_ = lean_unbox(v___y_2380_);
lean_dec(v___y_2380_);
lean_ctor_set_uint8(v___x_2396_, 0, v___x_2397_);
lean_ctor_set_uint8(v___x_2396_, 1, v_types_2382_);
lean_ctor_set_uint8(v___x_2396_, 2, v_implicits_2383_);
lean_ctor_set_uint8(v___x_2396_, 3, v_descend_2384_);
lean_ctor_set_uint8(v___x_2396_, 4, v_underBinder_2385_);
lean_ctor_set_uint8(v___x_2396_, 5, v_usedOnly_2386_);
lean_ctor_set_uint8(v___x_2396_, 6, v_merge_2387_);
lean_ctor_set_uint8(v___x_2396_, 7, v_useContext_2388_);
lean_ctor_set_uint8(v___x_2396_, 8, v_onlyGivenNames_2389_);
lean_ctor_set_uint8(v___x_2396_, 9, v_preserveBinderNames_2390_);
lean_ctor_set_uint8(v___x_2396_, 10, v_lift_2391_);
v_tag_2398_ = 0;
struct lean_results_1 _res = {v___x_2396_, v_tag_2398_};
return _res;
}
}
}
else
{
uint8_t v_tag_2401_; 
lean_dec_ref(v_config_2234_);
v_tag_2401_ = 1;
struct lean_results_1 _res = {v___y_2380_, v_tag_2401_};
return _res;
}
}
}
else
{
uint8_t v_tag_2402_; 
lean_dec_ref(v___x_2253_);
lean_dec_ref(v_item_2235_);
lean_dec_ref(v_config_2234_);
v_tag_2402_ = 1;
struct lean_results_1 _res = {v___y_2377_, v_tag_2402_};
return _res;
}
}
}
else
{
lean_object* v___x_2403_; lean_object* v___y_2404_; uint8_t v___y_2405_; 
lean_dec_ref(v___x_2252_);
v___x_2403_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__12));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_2235_, v___x_2403_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
v___y_2404_ = _res.v0;
v___y_2405_ = _res.v1;
}
if (v___y_2405_ == 0)
{
uint8_t v___x_2406_; 
lean_dec(v___y_2404_);
v___x_2406_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2253_);
if (v___x_2406_ == 0)
{
lean_dec_ref(v_item_2235_);
lean_dec_ref(v_config_2234_);
v_item_2244_ = v___x_2253_;
goto v___jp_2243_;
}
else
{
lean_object* v___y_2407_; uint8_t v___y_2408_; 
lean_dec_ref(v___x_2253_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_2235_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
v___y_2407_ = _res.v0;
v___y_2408_ = _res.v1;
}
if (v___y_2408_ == 0)
{
uint8_t v_proofs_2409_; uint8_t v_types_2410_; uint8_t v_implicits_2411_; uint8_t v_descend_2412_; uint8_t v_underBinder_2413_; uint8_t v_usedOnly_2414_; uint8_t v_merge_2415_; uint8_t v_useContext_2416_; uint8_t v_onlyGivenNames_2417_; uint8_t v_lift_2418_; lean_object* v___x_2420_; uint8_t v_isShared_2421_; uint8_t v_isSharedCheck_2427_; 
v_proofs_2409_ = lean_ctor_get_uint8(v_config_2234_, 0);
v_types_2410_ = lean_ctor_get_uint8(v_config_2234_, 1);
v_implicits_2411_ = lean_ctor_get_uint8(v_config_2234_, 2);
v_descend_2412_ = lean_ctor_get_uint8(v_config_2234_, 3);
v_underBinder_2413_ = lean_ctor_get_uint8(v_config_2234_, 4);
v_usedOnly_2414_ = lean_ctor_get_uint8(v_config_2234_, 5);
v_merge_2415_ = lean_ctor_get_uint8(v_config_2234_, 6);
v_useContext_2416_ = lean_ctor_get_uint8(v_config_2234_, 7);
v_onlyGivenNames_2417_ = lean_ctor_get_uint8(v_config_2234_, 8);
v_lift_2418_ = lean_ctor_get_uint8(v_config_2234_, 10);
v_isSharedCheck_2427_ = !lean_is_exclusive(v_config_2234_);
if (v_isSharedCheck_2427_ == 0)
{
v___x_2420_ = v_config_2234_;
v_isShared_2421_ = v_isSharedCheck_2427_;
goto v_resetjp_2419_;
}
else
{
lean_dec(v_config_2234_);
v___x_2420_ = lean_box(0);
v_isShared_2421_ = v_isSharedCheck_2427_;
goto v_resetjp_2419_;
}
v_resetjp_2419_:
{
lean_object* v___x_2423_; 
if (v_isShared_2421_ == 0)
{
v___x_2423_ = v___x_2420_;
goto v_reusejp_2422_;
}
else
{
lean_object* v_reuseFailAlloc_2426_; 
v_reuseFailAlloc_2426_ = lean_alloc_ctor(0, 0, 11);
lean_ctor_set_uint8(v_reuseFailAlloc_2426_, 0, v_proofs_2409_);
lean_ctor_set_uint8(v_reuseFailAlloc_2426_, 1, v_types_2410_);
lean_ctor_set_uint8(v_reuseFailAlloc_2426_, 2, v_implicits_2411_);
lean_ctor_set_uint8(v_reuseFailAlloc_2426_, 3, v_descend_2412_);
lean_ctor_set_uint8(v_reuseFailAlloc_2426_, 4, v_underBinder_2413_);
lean_ctor_set_uint8(v_reuseFailAlloc_2426_, 5, v_usedOnly_2414_);
lean_ctor_set_uint8(v_reuseFailAlloc_2426_, 6, v_merge_2415_);
lean_ctor_set_uint8(v_reuseFailAlloc_2426_, 7, v_useContext_2416_);
lean_ctor_set_uint8(v_reuseFailAlloc_2426_, 8, v_onlyGivenNames_2417_);
v___x_2423_ = v_reuseFailAlloc_2426_;
goto v_reusejp_2422_;
}
v_reusejp_2422_:
{
uint8_t v___x_2424_; uint8_t v_tag_2425_; 
v___x_2424_ = lean_unbox(v___y_2407_);
lean_dec(v___y_2407_);
lean_ctor_set_uint8(v___x_2423_, 9, v___x_2424_);
lean_ctor_set_uint8(v___x_2423_, 10, v_lift_2418_);
v_tag_2425_ = 0;
struct lean_results_1 _res = {v___x_2423_, v_tag_2425_};
return _res;
}
}
}
else
{
uint8_t v_tag_2428_; 
lean_dec_ref(v_config_2234_);
v_tag_2428_ = 1;
struct lean_results_1 _res = {v___y_2407_, v_tag_2428_};
return _res;
}
}
}
else
{
uint8_t v_tag_2429_; 
lean_dec_ref(v___x_2253_);
lean_dec_ref(v_item_2235_);
lean_dec_ref(v_config_2234_);
v_tag_2429_ = 1;
struct lean_results_1 _res = {v___y_2404_, v_tag_2429_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2430_; uint8_t v___x_2431_; 
v___x_2430_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__13));
v___x_2431_ = lean_string_dec_lt(v___x_2252_, v___x_2430_);
if (v___x_2431_ == 0)
{
uint8_t v___x_2432_; 
v___x_2432_ = lean_string_dec_eq(v___x_2252_, v___x_2430_);
if (v___x_2432_ == 0)
{
lean_object* v___x_2433_; uint8_t v___x_2434_; 
v___x_2433_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__14));
v___x_2434_ = lean_string_dec_eq(v___x_2252_, v___x_2433_);
if (v___x_2434_ == 0)
{
lean_object* v___x_2435_; uint8_t v___x_2436_; 
v___x_2435_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__15));
v___x_2436_ = lean_string_dec_eq(v___x_2252_, v___x_2435_);
lean_dec_ref(v___x_2252_);
if (v___x_2436_ == 0)
{
lean_dec_ref(v_item_2235_);
lean_dec_ref(v_config_2234_);
v_item_2244_ = v___x_2253_;
goto v___jp_2243_;
}
else
{
lean_object* v___x_2437_; lean_object* v___y_2438_; uint8_t v___y_2439_; 
v___x_2437_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__16));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_2235_, v___x_2437_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
v___y_2438_ = _res.v0;
v___y_2439_ = _res.v1;
}
if (v___y_2439_ == 0)
{
uint8_t v___x_2440_; 
lean_dec(v___y_2438_);
v___x_2440_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2253_);
if (v___x_2440_ == 0)
{
lean_dec_ref(v_item_2235_);
lean_dec_ref(v_config_2234_);
v_item_2244_ = v___x_2253_;
goto v___jp_2243_;
}
else
{
lean_object* v___y_2441_; uint8_t v___y_2442_; 
lean_dec_ref(v___x_2253_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_2235_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
v___y_2441_ = _res.v0;
v___y_2442_ = _res.v1;
}
if (v___y_2442_ == 0)
{
uint8_t v_proofs_2443_; uint8_t v_types_2444_; uint8_t v_implicits_2445_; uint8_t v_descend_2446_; uint8_t v_underBinder_2447_; uint8_t v_usedOnly_2448_; uint8_t v_merge_2449_; uint8_t v_useContext_2450_; uint8_t v_preserveBinderNames_2451_; uint8_t v_lift_2452_; lean_object* v___x_2454_; uint8_t v_isShared_2455_; uint8_t v_isSharedCheck_2461_; 
v_proofs_2443_ = lean_ctor_get_uint8(v_config_2234_, 0);
v_types_2444_ = lean_ctor_get_uint8(v_config_2234_, 1);
v_implicits_2445_ = lean_ctor_get_uint8(v_config_2234_, 2);
v_descend_2446_ = lean_ctor_get_uint8(v_config_2234_, 3);
v_underBinder_2447_ = lean_ctor_get_uint8(v_config_2234_, 4);
v_usedOnly_2448_ = lean_ctor_get_uint8(v_config_2234_, 5);
v_merge_2449_ = lean_ctor_get_uint8(v_config_2234_, 6);
v_useContext_2450_ = lean_ctor_get_uint8(v_config_2234_, 7);
v_preserveBinderNames_2451_ = lean_ctor_get_uint8(v_config_2234_, 9);
v_lift_2452_ = lean_ctor_get_uint8(v_config_2234_, 10);
v_isSharedCheck_2461_ = !lean_is_exclusive(v_config_2234_);
if (v_isSharedCheck_2461_ == 0)
{
v___x_2454_ = v_config_2234_;
v_isShared_2455_ = v_isSharedCheck_2461_;
goto v_resetjp_2453_;
}
else
{
lean_dec(v_config_2234_);
v___x_2454_ = lean_box(0);
v_isShared_2455_ = v_isSharedCheck_2461_;
goto v_resetjp_2453_;
}
v_resetjp_2453_:
{
lean_object* v___x_2457_; 
if (v_isShared_2455_ == 0)
{
v___x_2457_ = v___x_2454_;
goto v_reusejp_2456_;
}
else
{
lean_object* v_reuseFailAlloc_2460_; 
v_reuseFailAlloc_2460_ = lean_alloc_ctor(0, 0, 11);
lean_ctor_set_uint8(v_reuseFailAlloc_2460_, 0, v_proofs_2443_);
lean_ctor_set_uint8(v_reuseFailAlloc_2460_, 1, v_types_2444_);
lean_ctor_set_uint8(v_reuseFailAlloc_2460_, 2, v_implicits_2445_);
lean_ctor_set_uint8(v_reuseFailAlloc_2460_, 3, v_descend_2446_);
lean_ctor_set_uint8(v_reuseFailAlloc_2460_, 4, v_underBinder_2447_);
lean_ctor_set_uint8(v_reuseFailAlloc_2460_, 5, v_usedOnly_2448_);
lean_ctor_set_uint8(v_reuseFailAlloc_2460_, 6, v_merge_2449_);
lean_ctor_set_uint8(v_reuseFailAlloc_2460_, 7, v_useContext_2450_);
v___x_2457_ = v_reuseFailAlloc_2460_;
goto v_reusejp_2456_;
}
v_reusejp_2456_:
{
uint8_t v___x_2458_; uint8_t v_tag_2459_; 
v___x_2458_ = lean_unbox(v___y_2441_);
lean_dec(v___y_2441_);
lean_ctor_set_uint8(v___x_2457_, 8, v___x_2458_);
lean_ctor_set_uint8(v___x_2457_, 9, v_preserveBinderNames_2451_);
lean_ctor_set_uint8(v___x_2457_, 10, v_lift_2452_);
v_tag_2459_ = 0;
struct lean_results_1 _res = {v___x_2457_, v_tag_2459_};
return _res;
}
}
}
else
{
uint8_t v_tag_2462_; 
lean_dec_ref(v_config_2234_);
v_tag_2462_ = 1;
struct lean_results_1 _res = {v___y_2441_, v_tag_2462_};
return _res;
}
}
}
else
{
uint8_t v_tag_2463_; 
lean_dec_ref(v___x_2253_);
lean_dec_ref(v_item_2235_);
lean_dec_ref(v_config_2234_);
v_tag_2463_ = 1;
struct lean_results_1 _res = {v___y_2438_, v_tag_2463_};
return _res;
}
}
}
else
{
lean_object* v___x_2464_; lean_object* v___y_2465_; uint8_t v___y_2466_; 
lean_dec_ref(v___x_2252_);
v___x_2464_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__17));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_2235_, v___x_2464_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
v___y_2465_ = _res.v0;
v___y_2466_ = _res.v1;
}
if (v___y_2466_ == 0)
{
uint8_t v___x_2467_; 
lean_dec(v___y_2465_);
v___x_2467_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2253_);
if (v___x_2467_ == 0)
{
lean_dec_ref(v_item_2235_);
lean_dec_ref(v_config_2234_);
v_item_2244_ = v___x_2253_;
goto v___jp_2243_;
}
else
{
lean_object* v___y_2468_; uint8_t v___y_2469_; 
lean_dec_ref(v___x_2253_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_2235_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
v___y_2468_ = _res.v0;
v___y_2469_ = _res.v1;
}
if (v___y_2469_ == 0)
{
uint8_t v_proofs_2470_; uint8_t v_types_2471_; uint8_t v_implicits_2472_; uint8_t v_descend_2473_; uint8_t v_underBinder_2474_; uint8_t v_usedOnly_2475_; uint8_t v_useContext_2476_; uint8_t v_onlyGivenNames_2477_; uint8_t v_preserveBinderNames_2478_; uint8_t v_lift_2479_; lean_object* v___x_2481_; uint8_t v_isShared_2482_; uint8_t v_isSharedCheck_2488_; 
v_proofs_2470_ = lean_ctor_get_uint8(v_config_2234_, 0);
v_types_2471_ = lean_ctor_get_uint8(v_config_2234_, 1);
v_implicits_2472_ = lean_ctor_get_uint8(v_config_2234_, 2);
v_descend_2473_ = lean_ctor_get_uint8(v_config_2234_, 3);
v_underBinder_2474_ = lean_ctor_get_uint8(v_config_2234_, 4);
v_usedOnly_2475_ = lean_ctor_get_uint8(v_config_2234_, 5);
v_useContext_2476_ = lean_ctor_get_uint8(v_config_2234_, 7);
v_onlyGivenNames_2477_ = lean_ctor_get_uint8(v_config_2234_, 8);
v_preserveBinderNames_2478_ = lean_ctor_get_uint8(v_config_2234_, 9);
v_lift_2479_ = lean_ctor_get_uint8(v_config_2234_, 10);
v_isSharedCheck_2488_ = !lean_is_exclusive(v_config_2234_);
if (v_isSharedCheck_2488_ == 0)
{
v___x_2481_ = v_config_2234_;
v_isShared_2482_ = v_isSharedCheck_2488_;
goto v_resetjp_2480_;
}
else
{
lean_dec(v_config_2234_);
v___x_2481_ = lean_box(0);
v_isShared_2482_ = v_isSharedCheck_2488_;
goto v_resetjp_2480_;
}
v_resetjp_2480_:
{
lean_object* v___x_2484_; 
if (v_isShared_2482_ == 0)
{
v___x_2484_ = v___x_2481_;
goto v_reusejp_2483_;
}
else
{
lean_object* v_reuseFailAlloc_2487_; 
v_reuseFailAlloc_2487_ = lean_alloc_ctor(0, 0, 11);
lean_ctor_set_uint8(v_reuseFailAlloc_2487_, 0, v_proofs_2470_);
lean_ctor_set_uint8(v_reuseFailAlloc_2487_, 1, v_types_2471_);
lean_ctor_set_uint8(v_reuseFailAlloc_2487_, 2, v_implicits_2472_);
lean_ctor_set_uint8(v_reuseFailAlloc_2487_, 3, v_descend_2473_);
lean_ctor_set_uint8(v_reuseFailAlloc_2487_, 4, v_underBinder_2474_);
lean_ctor_set_uint8(v_reuseFailAlloc_2487_, 5, v_usedOnly_2475_);
v___x_2484_ = v_reuseFailAlloc_2487_;
goto v_reusejp_2483_;
}
v_reusejp_2483_:
{
uint8_t v___x_2485_; uint8_t v_tag_2486_; 
v___x_2485_ = lean_unbox(v___y_2468_);
lean_dec(v___y_2468_);
lean_ctor_set_uint8(v___x_2484_, 6, v___x_2485_);
lean_ctor_set_uint8(v___x_2484_, 7, v_useContext_2476_);
lean_ctor_set_uint8(v___x_2484_, 8, v_onlyGivenNames_2477_);
lean_ctor_set_uint8(v___x_2484_, 9, v_preserveBinderNames_2478_);
lean_ctor_set_uint8(v___x_2484_, 10, v_lift_2479_);
v_tag_2486_ = 0;
struct lean_results_1 _res = {v___x_2484_, v_tag_2486_};
return _res;
}
}
}
else
{
uint8_t v_tag_2489_; 
lean_dec_ref(v_config_2234_);
v_tag_2489_ = 1;
struct lean_results_1 _res = {v___y_2468_, v_tag_2489_};
return _res;
}
}
}
else
{
uint8_t v_tag_2490_; 
lean_dec_ref(v___x_2253_);
lean_dec_ref(v_item_2235_);
lean_dec_ref(v_config_2234_);
v_tag_2490_ = 1;
struct lean_results_1 _res = {v___y_2465_, v_tag_2490_};
return _res;
}
}
}
else
{
lean_object* v___x_2491_; lean_object* v___y_2492_; uint8_t v___y_2493_; 
lean_dec_ref(v___x_2252_);
v___x_2491_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__18));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_2235_, v___x_2491_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
v___y_2492_ = _res.v0;
v___y_2493_ = _res.v1;
}
if (v___y_2493_ == 0)
{
uint8_t v___x_2494_; 
lean_dec(v___y_2492_);
v___x_2494_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2253_);
if (v___x_2494_ == 0)
{
lean_dec_ref(v_item_2235_);
lean_dec_ref(v_config_2234_);
v_item_2244_ = v___x_2253_;
goto v___jp_2243_;
}
else
{
lean_object* v___y_2495_; uint8_t v___y_2496_; 
lean_dec_ref(v___x_2253_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_2235_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
v___y_2495_ = _res.v0;
v___y_2496_ = _res.v1;
}
if (v___y_2496_ == 0)
{
uint8_t v_proofs_2497_; uint8_t v_types_2498_; uint8_t v_implicits_2499_; uint8_t v_descend_2500_; uint8_t v_underBinder_2501_; uint8_t v_usedOnly_2502_; uint8_t v_merge_2503_; uint8_t v_useContext_2504_; uint8_t v_onlyGivenNames_2505_; uint8_t v_preserveBinderNames_2506_; lean_object* v___x_2508_; uint8_t v_isShared_2509_; uint8_t v_isSharedCheck_2515_; 
v_proofs_2497_ = lean_ctor_get_uint8(v_config_2234_, 0);
v_types_2498_ = lean_ctor_get_uint8(v_config_2234_, 1);
v_implicits_2499_ = lean_ctor_get_uint8(v_config_2234_, 2);
v_descend_2500_ = lean_ctor_get_uint8(v_config_2234_, 3);
v_underBinder_2501_ = lean_ctor_get_uint8(v_config_2234_, 4);
v_usedOnly_2502_ = lean_ctor_get_uint8(v_config_2234_, 5);
v_merge_2503_ = lean_ctor_get_uint8(v_config_2234_, 6);
v_useContext_2504_ = lean_ctor_get_uint8(v_config_2234_, 7);
v_onlyGivenNames_2505_ = lean_ctor_get_uint8(v_config_2234_, 8);
v_preserveBinderNames_2506_ = lean_ctor_get_uint8(v_config_2234_, 9);
v_isSharedCheck_2515_ = !lean_is_exclusive(v_config_2234_);
if (v_isSharedCheck_2515_ == 0)
{
v___x_2508_ = v_config_2234_;
v_isShared_2509_ = v_isSharedCheck_2515_;
goto v_resetjp_2507_;
}
else
{
lean_dec(v_config_2234_);
v___x_2508_ = lean_box(0);
v_isShared_2509_ = v_isSharedCheck_2515_;
goto v_resetjp_2507_;
}
v_resetjp_2507_:
{
lean_object* v___x_2511_; 
if (v_isShared_2509_ == 0)
{
v___x_2511_ = v___x_2508_;
goto v_reusejp_2510_;
}
else
{
lean_object* v_reuseFailAlloc_2514_; 
v_reuseFailAlloc_2514_ = lean_alloc_ctor(0, 0, 11);
lean_ctor_set_uint8(v_reuseFailAlloc_2514_, 0, v_proofs_2497_);
lean_ctor_set_uint8(v_reuseFailAlloc_2514_, 1, v_types_2498_);
lean_ctor_set_uint8(v_reuseFailAlloc_2514_, 2, v_implicits_2499_);
lean_ctor_set_uint8(v_reuseFailAlloc_2514_, 3, v_descend_2500_);
lean_ctor_set_uint8(v_reuseFailAlloc_2514_, 4, v_underBinder_2501_);
lean_ctor_set_uint8(v_reuseFailAlloc_2514_, 5, v_usedOnly_2502_);
lean_ctor_set_uint8(v_reuseFailAlloc_2514_, 6, v_merge_2503_);
lean_ctor_set_uint8(v_reuseFailAlloc_2514_, 7, v_useContext_2504_);
lean_ctor_set_uint8(v_reuseFailAlloc_2514_, 8, v_onlyGivenNames_2505_);
lean_ctor_set_uint8(v_reuseFailAlloc_2514_, 9, v_preserveBinderNames_2506_);
v___x_2511_ = v_reuseFailAlloc_2514_;
goto v_reusejp_2510_;
}
v_reusejp_2510_:
{
uint8_t v___x_2512_; uint8_t v_tag_2513_; 
v___x_2512_ = lean_unbox(v___y_2495_);
lean_dec(v___y_2495_);
lean_ctor_set_uint8(v___x_2511_, 10, v___x_2512_);
v_tag_2513_ = 0;
struct lean_results_1 _res = {v___x_2511_, v_tag_2513_};
return _res;
}
}
}
else
{
uint8_t v_tag_2516_; 
lean_dec_ref(v_config_2234_);
v_tag_2516_ = 1;
struct lean_results_1 _res = {v___y_2495_, v_tag_2516_};
return _res;
}
}
}
else
{
uint8_t v_tag_2517_; 
lean_dec_ref(v___x_2253_);
lean_dec_ref(v_item_2235_);
lean_dec_ref(v_config_2234_);
v_tag_2517_ = 1;
struct lean_results_1 _res = {v___y_2492_, v_tag_2517_};
return _res;
}
}
}
else
{
lean_object* v___x_2518_; uint8_t v___x_2519_; 
v___x_2518_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__19));
v___x_2519_ = lean_string_dec_eq(v___x_2252_, v___x_2518_);
if (v___x_2519_ == 0)
{
lean_object* v___x_2520_; uint8_t v___x_2521_; 
v___x_2520_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__20));
v___x_2521_ = lean_string_dec_eq(v___x_2252_, v___x_2520_);
if (v___x_2521_ == 0)
{
lean_object* v___x_2522_; uint8_t v___x_2523_; 
v___x_2522_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__21));
v___x_2523_ = lean_string_dec_eq(v___x_2252_, v___x_2522_);
lean_dec_ref(v___x_2252_);
if (v___x_2523_ == 0)
{
lean_dec_ref(v_item_2235_);
lean_dec_ref(v_config_2234_);
v_item_2244_ = v___x_2253_;
goto v___jp_2243_;
}
else
{
lean_object* v___x_2524_; lean_object* v___y_2525_; uint8_t v___y_2526_; 
v___x_2524_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__22));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_2235_, v___x_2524_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
v___y_2525_ = _res.v0;
v___y_2526_ = _res.v1;
}
if (v___y_2526_ == 0)
{
uint8_t v___x_2527_; 
lean_dec(v___y_2525_);
v___x_2527_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2253_);
if (v___x_2527_ == 0)
{
lean_dec_ref(v_item_2235_);
lean_dec_ref(v_config_2234_);
v_item_2244_ = v___x_2253_;
goto v___jp_2243_;
}
else
{
lean_object* v___y_2528_; uint8_t v___y_2529_; 
lean_dec_ref(v___x_2253_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_2235_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
v___y_2528_ = _res.v0;
v___y_2529_ = _res.v1;
}
if (v___y_2529_ == 0)
{
uint8_t v_proofs_2530_; uint8_t v_types_2531_; uint8_t v_descend_2532_; uint8_t v_underBinder_2533_; uint8_t v_usedOnly_2534_; uint8_t v_merge_2535_; uint8_t v_useContext_2536_; uint8_t v_onlyGivenNames_2537_; uint8_t v_preserveBinderNames_2538_; uint8_t v_lift_2539_; lean_object* v___x_2541_; uint8_t v_isShared_2542_; uint8_t v_isSharedCheck_2548_; 
v_proofs_2530_ = lean_ctor_get_uint8(v_config_2234_, 0);
v_types_2531_ = lean_ctor_get_uint8(v_config_2234_, 1);
v_descend_2532_ = lean_ctor_get_uint8(v_config_2234_, 3);
v_underBinder_2533_ = lean_ctor_get_uint8(v_config_2234_, 4);
v_usedOnly_2534_ = lean_ctor_get_uint8(v_config_2234_, 5);
v_merge_2535_ = lean_ctor_get_uint8(v_config_2234_, 6);
v_useContext_2536_ = lean_ctor_get_uint8(v_config_2234_, 7);
v_onlyGivenNames_2537_ = lean_ctor_get_uint8(v_config_2234_, 8);
v_preserveBinderNames_2538_ = lean_ctor_get_uint8(v_config_2234_, 9);
v_lift_2539_ = lean_ctor_get_uint8(v_config_2234_, 10);
v_isSharedCheck_2548_ = !lean_is_exclusive(v_config_2234_);
if (v_isSharedCheck_2548_ == 0)
{
v___x_2541_ = v_config_2234_;
v_isShared_2542_ = v_isSharedCheck_2548_;
goto v_resetjp_2540_;
}
else
{
lean_dec(v_config_2234_);
v___x_2541_ = lean_box(0);
v_isShared_2542_ = v_isSharedCheck_2548_;
goto v_resetjp_2540_;
}
v_resetjp_2540_:
{
lean_object* v___x_2544_; 
if (v_isShared_2542_ == 0)
{
v___x_2544_ = v___x_2541_;
goto v_reusejp_2543_;
}
else
{
lean_object* v_reuseFailAlloc_2547_; 
v_reuseFailAlloc_2547_ = lean_alloc_ctor(0, 0, 11);
lean_ctor_set_uint8(v_reuseFailAlloc_2547_, 0, v_proofs_2530_);
lean_ctor_set_uint8(v_reuseFailAlloc_2547_, 1, v_types_2531_);
v___x_2544_ = v_reuseFailAlloc_2547_;
goto v_reusejp_2543_;
}
v_reusejp_2543_:
{
uint8_t v___x_2545_; uint8_t v_tag_2546_; 
v___x_2545_ = lean_unbox(v___y_2528_);
lean_dec(v___y_2528_);
lean_ctor_set_uint8(v___x_2544_, 2, v___x_2545_);
lean_ctor_set_uint8(v___x_2544_, 3, v_descend_2532_);
lean_ctor_set_uint8(v___x_2544_, 4, v_underBinder_2533_);
lean_ctor_set_uint8(v___x_2544_, 5, v_usedOnly_2534_);
lean_ctor_set_uint8(v___x_2544_, 6, v_merge_2535_);
lean_ctor_set_uint8(v___x_2544_, 7, v_useContext_2536_);
lean_ctor_set_uint8(v___x_2544_, 8, v_onlyGivenNames_2537_);
lean_ctor_set_uint8(v___x_2544_, 9, v_preserveBinderNames_2538_);
lean_ctor_set_uint8(v___x_2544_, 10, v_lift_2539_);
v_tag_2546_ = 0;
struct lean_results_1 _res = {v___x_2544_, v_tag_2546_};
return _res;
}
}
}
else
{
uint8_t v_tag_2549_; 
lean_dec_ref(v_config_2234_);
v_tag_2549_ = 1;
struct lean_results_1 _res = {v___y_2528_, v_tag_2549_};
return _res;
}
}
}
else
{
uint8_t v_tag_2550_; 
lean_dec_ref(v___x_2253_);
lean_dec_ref(v_item_2235_);
lean_dec_ref(v_config_2234_);
v_tag_2550_ = 1;
struct lean_results_1 _res = {v___y_2525_, v_tag_2550_};
return _res;
}
}
}
else
{
lean_object* v___x_2551_; lean_object* v___y_2552_; uint8_t v___y_2553_; 
lean_dec_ref(v___x_2252_);
v___x_2551_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabExtractLetsConfig_evalConfigItem___lam__0___closed__23));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_2235_, v___x_2551_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
v___y_2552_ = _res.v0;
v___y_2553_ = _res.v1;
}
if (v___y_2553_ == 0)
{
uint8_t v___x_2554_; 
lean_dec(v___y_2552_);
v___x_2554_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2253_);
if (v___x_2554_ == 0)
{
lean_dec_ref(v_item_2235_);
lean_dec_ref(v_config_2234_);
v_item_2244_ = v___x_2253_;
goto v___jp_2243_;
}
else
{
lean_object* v___y_2555_; uint8_t v___y_2556_; 
lean_dec_ref(v___x_2253_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_2235_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
v___y_2555_ = _res.v0;
v___y_2556_ = _res.v1;
}
if (v___y_2556_ == 0)
{
uint8_t v_proofs_2557_; uint8_t v_types_2558_; uint8_t v_implicits_2559_; uint8_t v_underBinder_2560_; uint8_t v_usedOnly_2561_; uint8_t v_merge_2562_; uint8_t v_useContext_2563_; uint8_t v_onlyGivenNames_2564_; uint8_t v_preserveBinderNames_2565_; uint8_t v_lift_2566_; lean_object* v___x_2568_; uint8_t v_isShared_2569_; uint8_t v_isSharedCheck_2575_; 
v_proofs_2557_ = lean_ctor_get_uint8(v_config_2234_, 0);
v_types_2558_ = lean_ctor_get_uint8(v_config_2234_, 1);
v_implicits_2559_ = lean_ctor_get_uint8(v_config_2234_, 2);
v_underBinder_2560_ = lean_ctor_get_uint8(v_config_2234_, 4);
v_usedOnly_2561_ = lean_ctor_get_uint8(v_config_2234_, 5);
v_merge_2562_ = lean_ctor_get_uint8(v_config_2234_, 6);
v_useContext_2563_ = lean_ctor_get_uint8(v_config_2234_, 7);
v_onlyGivenNames_2564_ = lean_ctor_get_uint8(v_config_2234_, 8);
v_preserveBinderNames_2565_ = lean_ctor_get_uint8(v_config_2234_, 9);
v_lift_2566_ = lean_ctor_get_uint8(v_config_2234_, 10);
v_isSharedCheck_2575_ = !lean_is_exclusive(v_config_2234_);
if (v_isSharedCheck_2575_ == 0)
{
v___x_2568_ = v_config_2234_;
v_isShared_2569_ = v_isSharedCheck_2575_;
goto v_resetjp_2567_;
}
else
{
lean_dec(v_config_2234_);
v___x_2568_ = lean_box(0);
v_isShared_2569_ = v_isSharedCheck_2575_;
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
lean_object* v_reuseFailAlloc_2574_; 
v_reuseFailAlloc_2574_ = lean_alloc_ctor(0, 0, 11);
lean_ctor_set_uint8(v_reuseFailAlloc_2574_, 0, v_proofs_2557_);
lean_ctor_set_uint8(v_reuseFailAlloc_2574_, 1, v_types_2558_);
lean_ctor_set_uint8(v_reuseFailAlloc_2574_, 2, v_implicits_2559_);
v___x_2571_ = v_reuseFailAlloc_2574_;
goto v_reusejp_2570_;
}
v_reusejp_2570_:
{
uint8_t v___x_2572_; uint8_t v_tag_2573_; 
v___x_2572_ = lean_unbox(v___y_2555_);
lean_dec(v___y_2555_);
lean_ctor_set_uint8(v___x_2571_, 3, v___x_2572_);
lean_ctor_set_uint8(v___x_2571_, 4, v_underBinder_2560_);
lean_ctor_set_uint8(v___x_2571_, 5, v_usedOnly_2561_);
lean_ctor_set_uint8(v___x_2571_, 6, v_merge_2562_);
lean_ctor_set_uint8(v___x_2571_, 7, v_useContext_2563_);
lean_ctor_set_uint8(v___x_2571_, 8, v_onlyGivenNames_2564_);
lean_ctor_set_uint8(v___x_2571_, 9, v_preserveBinderNames_2565_);
lean_ctor_set_uint8(v___x_2571_, 10, v_lift_2566_);
v_tag_2573_ = 0;
struct lean_results_1 _res = {v___x_2571_, v_tag_2573_};
return _res;
}
}
}
else
{
uint8_t v_tag_2576_; 
lean_dec_ref(v_config_2234_);
v_tag_2576_ = 1;
struct lean_results_1 _res = {v___y_2555_, v_tag_2576_};
return _res;
}
}
}
else
{
uint8_t v_tag_2577_; 
lean_dec_ref(v___x_2253_);
lean_dec_ref(v_item_2235_);
lean_dec_ref(v_config_2234_);
v_tag_2577_ = 1;
struct lean_results_1 _res = {v___y_2552_, v_tag_2577_};
return _res;
}
}
}
else
{
uint8_t v___x_2578_; 
lean_dec_ref(v___x_2252_);
lean_dec_ref(v_config_2234_);
v___x_2578_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2253_);
if (v___x_2578_ == 0)
{
lean_dec_ref(v_item_2235_);
v_item_2244_ = v___x_2253_;
goto v___jp_2243_;
}
else
{
lean_object* v_value_2579_; 
lean_dec_ref(v___x_2253_);
v_value_2579_ = lean_ctor_get(v_item_2235_, 2);
lean_inc(v_value_2579_);
lean_dec_ref(v_item_2235_);
return l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem_spec__0(v_value_2579_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
}
}
}
}
}
else
{
lean_dec_ref(v_config_2234_);
v_item_2244_ = v_item_2235_;
goto v___jp_2243_;
}
}
else
{
uint8_t v_tag_2582_; 
lean_dec_ref(v_item_2235_);
lean_dec_ref(v_config_2234_);
v_tag_2582_ = 1;
struct lean_results_1 _res = {v___y_2249_, v_tag_2582_};
return _res;
}
v___jp_2243_:
{
lean_object* v___x_2245_; 
v___x_2245_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem___lam__0___closed__0));
return l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg(v_item_2244_, v___x_2245_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem___lam__0___boxed(lean_object* v_config_2583_, lean_object* v_item_2584_, lean_object* v___y_2585_, lean_object* v___y_2586_, lean_object* v___y_2587_, lean_object* v___y_2588_, lean_object* v___y_2589_, lean_object* v___y_2590_, lean_object* v___y_2591_){
_start:
{
lean_object* v_res_2592_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem___lam__0(v_config_2583_, v_item_2584_, v___y_2585_, v___y_2586_, v___y_2587_, v___y_2588_, v___y_2589_, v___y_2590_);
v_res_2592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2592_, 0, _res.v0);
}
lean_dec(v___y_2590_);
lean_dec_ref(v___y_2589_);
lean_dec(v___y_2588_);
lean_dec_ref(v___y_2587_);
lean_dec(v___y_2586_);
lean_dec_ref(v___y_2585_);
return v_res_2592_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_elabLiftLetsConfig___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_2595_; lean_object* v___x_2596_; lean_object* v___x_2597_; 
v___x_2595_ = lean_box(0);
v___x_2596_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___closed__2));
v___x_2597_ = l_Lean_mkConst(v___x_2596_, v___x_2595_);
return v___x_2597_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_elabLiftLetsConfig___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2598_; lean_object* v___x_2599_; 
v___x_2598_ = lean_obj_once(&l_Lean_Elab_Tactic_elabLiftLetsConfig___redArg___lam__0___closed__0, &l_Lean_Elab_Tactic_elabLiftLetsConfig___redArg___lam__0___closed__0_once, _init_l_Lean_Elab_Tactic_elabLiftLetsConfig___redArg___lam__0___closed__0);
v___x_2599_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2599_, 0, v___x_2598_);
return v___x_2599_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabLiftLetsConfig___redArg___lam__0(lean_object* v_cfg_2600_, lean_object* v_cfgItem_2601_, lean_object* v___y_2602_, lean_object* v___y_2603_, lean_object* v___y_2604_, lean_object* v___y_2605_, lean_object* v___y_2606_, lean_object* v___y_2607_){
_start:
{
lean_object* v___x_2609_; 
v___x_2609_ = lean_obj_once(&l_Lean_Elab_Tactic_elabLiftLetsConfig___redArg___lam__0___closed__1, &l_Lean_Elab_Tactic_elabLiftLetsConfig___redArg___lam__0___closed__1_once, _init_l_Lean_Elab_Tactic_elabLiftLetsConfig___redArg___lam__0___closed__1);
return l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg(v_cfg_2600_, v_cfgItem_2601_, v___x_2609_, v___y_2602_, v___y_2603_, v___y_2604_, v___y_2605_, v___y_2606_, v___y_2607_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabLiftLetsConfig___redArg___lam__0___boxed(lean_object* v_cfg_2612_, lean_object* v_cfgItem_2613_, lean_object* v___y_2614_, lean_object* v___y_2615_, lean_object* v___y_2616_, lean_object* v___y_2617_, lean_object* v___y_2618_, lean_object* v___y_2619_, lean_object* v___y_2620_){
_start:
{
lean_object* v_res_2621_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabLiftLetsConfig___redArg___lam__0(v_cfg_2612_, v_cfgItem_2613_, v___y_2614_, v___y_2615_, v___y_2616_, v___y_2617_, v___y_2618_, v___y_2619_);
v_res_2621_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2621_, 0, _res.v0);
}
lean_dec(v___y_2619_);
lean_dec_ref(v___y_2618_);
lean_dec(v___y_2617_);
lean_dec_ref(v___y_2616_);
lean_dec(v___y_2615_);
lean_dec_ref(v___y_2614_);
lean_dec(v_cfgItem_2613_);
return v_res_2621_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabLiftLetsConfig___redArg(lean_object* v_cfg_2623_, lean_object* v_init_2624_, uint8_t v_logExceptions_2625_, lean_object* v_a_2626_, lean_object* v_a_2627_, lean_object* v_a_2628_){
_start:
{
lean_object* v_onErr_2630_; lean_object* v_eval_2631_; 
v_onErr_2630_ = ((lean_object*)(l_Lean_Elab_Tactic_elabLiftLetsConfig___redArg___closed__0));
v_eval_2631_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_elabLiftLetsConfig_evalConfigItem___closed__0));
if (v_logExceptions_2625_ == 0)
{
return l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27___redArg(v_eval_2631_, v_init_2624_, v_cfg_2623_, v_onErr_2630_, v_logExceptions_2625_, v_a_2627_, v_a_2628_);
}
else
{
uint8_t v_recover_2634_; 
v_recover_2634_ = lean_ctor_get_uint8(v_a_2626_, sizeof(void*)*1);
return l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27___redArg(v_eval_2631_, v_init_2624_, v_cfg_2623_, v_onErr_2630_, v_recover_2634_, v_a_2627_, v_a_2628_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabLiftLetsConfig___redArg___boxed(lean_object* v_cfg_2637_, lean_object* v_init_2638_, lean_object* v_logExceptions_2639_, lean_object* v_a_2640_, lean_object* v_a_2641_, lean_object* v_a_2642_, lean_object* v_a_2643_){
_start:
{
uint8_t v_logExceptions_boxed_2644_; lean_object* v_res_2645_; 
v_logExceptions_boxed_2644_ = lean_unbox(v_logExceptions_2639_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabLiftLetsConfig___redArg(v_cfg_2637_, v_init_2638_, v_logExceptions_boxed_2644_, v_a_2640_, v_a_2641_, v_a_2642_);
v_res_2645_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2645_, 0, _res.v0);
}
lean_dec(v_a_2642_);
lean_dec_ref(v_a_2641_);
lean_dec_ref(v_a_2640_);
return v_res_2645_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabLiftLetsConfig(lean_object* v_cfg_2646_, lean_object* v_init_2647_, uint8_t v_logExceptions_2648_, lean_object* v_a_2649_, lean_object* v_a_2650_, lean_object* v_a_2651_, lean_object* v_a_2652_, lean_object* v_a_2653_, lean_object* v_a_2654_, lean_object* v_a_2655_, lean_object* v_a_2656_){
_start:
{
return l_Lean_Elab_Tactic_elabLiftLetsConfig___redArg(v_cfg_2646_, v_init_2647_, v_logExceptions_2648_, v_a_2649_, v_a_2655_, v_a_2656_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabLiftLetsConfig___boxed(lean_object* v_cfg_2660_, lean_object* v_init_2661_, lean_object* v_logExceptions_2662_, lean_object* v_a_2663_, lean_object* v_a_2664_, lean_object* v_a_2665_, lean_object* v_a_2666_, lean_object* v_a_2667_, lean_object* v_a_2668_, lean_object* v_a_2669_, lean_object* v_a_2670_, lean_object* v_a_2671_){
_start:
{
uint8_t v_logExceptions_boxed_2672_; lean_object* v_res_2673_; 
v_logExceptions_boxed_2672_ = lean_unbox(v_logExceptions_2662_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabLiftLetsConfig(v_cfg_2660_, v_init_2661_, v_logExceptions_boxed_2672_, v_a_2663_, v_a_2664_, v_a_2665_, v_a_2666_, v_a_2667_, v_a_2668_, v_a_2669_, v_a_2670_);
v_res_2673_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2673_, 0, _res.v0);
}
lean_dec(v_a_2670_);
lean_dec_ref(v_a_2669_);
lean_dec(v_a_2668_);
lean_dec_ref(v_a_2667_);
lean_dec(v_a_2666_);
lean_dec_ref(v_a_2665_);
lean_dec(v_a_2664_);
lean_dec_ref(v_a_2663_);
return v_res_2673_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_evalLiftLets___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2675_; lean_object* v___x_2676_; 
v___x_2675_ = ((lean_object*)(l_Lean_Elab_Tactic_evalLiftLets___lam__0___closed__0));
v___x_2676_ = l_Lean_stringToMessageData(v___x_2675_);
return v___x_2676_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalLiftLets___lam__0(lean_object* v_x_2677_, lean_object* v___y_2678_, lean_object* v___y_2679_, lean_object* v___y_2680_, lean_object* v___y_2681_, lean_object* v___y_2682_, lean_object* v___y_2683_, lean_object* v___y_2684_, lean_object* v___y_2685_){
_start:
{
lean_object* v___x_2687_; 
v___x_2687_ = lean_obj_once(&l_Lean_Elab_Tactic_evalLiftLets___lam__0___closed__1, &l_Lean_Elab_Tactic_evalLiftLets___lam__0___closed__1_once, _init_l_Lean_Elab_Tactic_evalLiftLets___lam__0___closed__1);
return l_Lean_throwError___at___00Lean_Elab_Tactic_evalExtractLets_spec__0___redArg(v___x_2687_, v___y_2682_, v___y_2683_, v___y_2684_, v___y_2685_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalLiftLets___lam__0___boxed(lean_object* v_x_2690_, lean_object* v___y_2691_, lean_object* v___y_2692_, lean_object* v___y_2693_, lean_object* v___y_2694_, lean_object* v___y_2695_, lean_object* v___y_2696_, lean_object* v___y_2697_, lean_object* v___y_2698_, lean_object* v___y_2699_){
_start:
{
lean_object* v_res_2700_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalLiftLets___lam__0(v_x_2690_, v___y_2691_, v___y_2692_, v___y_2693_, v___y_2694_, v___y_2695_, v___y_2696_, v___y_2697_, v___y_2698_);
v_res_2700_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2700_, 0, _res.v0);
}
lean_dec(v___y_2698_);
lean_dec_ref(v___y_2697_);
lean_dec(v___y_2696_);
lean_dec_ref(v___y_2695_);
lean_dec(v___y_2694_);
lean_dec_ref(v___y_2693_);
lean_dec(v___y_2692_);
lean_dec_ref(v___y_2691_);
lean_dec(v_x_2690_);
return v_res_2700_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalLiftLets___lam__1(lean_object* v_a_2701_, lean_object* v___y_2702_, lean_object* v___y_2703_, lean_object* v___y_2704_, lean_object* v___y_2705_, lean_object* v___y_2706_, lean_object* v___y_2707_, lean_object* v___y_2708_, lean_object* v___y_2709_){
_start:
{
lean_object* v___y_2711_; uint8_t v___y_2712_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_2703_, v___y_2706_, v___y_2707_, v___y_2708_, v___y_2709_);
v___y_2711_ = _res.v0;
v___y_2712_ = _res.v1;
}
if (v___y_2712_ == 0)
{
lean_object* v___y_2713_; uint8_t v___y_2714_; 
{
struct lean_results_1 _res = l_Lean_MVarId_liftLets(v___y_2711_, v_a_2701_, v___y_2706_, v___y_2707_, v___y_2708_, v___y_2709_);
v___y_2713_ = _res.v0;
v___y_2714_ = _res.v1;
}
if (v___y_2714_ == 0)
{
lean_object* v___x_2715_; lean_object* v___x_2716_; 
v___x_2715_ = lean_box(0);
v___x_2716_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2716_, 0, v___y_2713_);
lean_ctor_set(v___x_2716_, 1, v___x_2715_);
return l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_2716_, v___y_2703_, v___y_2706_, v___y_2707_, v___y_2708_, v___y_2709_);
}
else
{
uint8_t v_tag_2719_; 
v_tag_2719_ = 1;
struct lean_results_1 _res = {v___y_2713_, v_tag_2719_};
return _res;
}
}
else
{
uint8_t v_tag_2720_; 
lean_dec_ref(v_a_2701_);
v_tag_2720_ = 1;
struct lean_results_1 _res = {v___y_2711_, v_tag_2720_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalLiftLets___lam__1___boxed(lean_object* v_a_2721_, lean_object* v___y_2722_, lean_object* v___y_2723_, lean_object* v___y_2724_, lean_object* v___y_2725_, lean_object* v___y_2726_, lean_object* v___y_2727_, lean_object* v___y_2728_, lean_object* v___y_2729_, lean_object* v___y_2730_){
_start:
{
lean_object* v_res_2731_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalLiftLets___lam__1(v_a_2721_, v___y_2722_, v___y_2723_, v___y_2724_, v___y_2725_, v___y_2726_, v___y_2727_, v___y_2728_, v___y_2729_);
v_res_2731_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2731_, 0, _res.v0);
}
lean_dec(v___y_2729_);
lean_dec_ref(v___y_2728_);
lean_dec(v___y_2727_);
lean_dec_ref(v___y_2726_);
lean_dec(v___y_2725_);
lean_dec_ref(v___y_2724_);
lean_dec(v___y_2723_);
lean_dec_ref(v___y_2722_);
return v_res_2731_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalLiftLets___lam__2(lean_object* v___f_2732_, lean_object* v___y_2733_, lean_object* v___y_2734_, lean_object* v___y_2735_, lean_object* v___y_2736_, lean_object* v___y_2737_, lean_object* v___y_2738_, lean_object* v___y_2739_, lean_object* v___y_2740_){
_start:
{
return l_Lean_Elab_Tactic_withMainContext___redArg(v___f_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_, v___y_2737_, v___y_2738_, v___y_2739_, v___y_2740_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalLiftLets___lam__2___boxed(lean_object* v___f_2744_, lean_object* v___y_2745_, lean_object* v___y_2746_, lean_object* v___y_2747_, lean_object* v___y_2748_, lean_object* v___y_2749_, lean_object* v___y_2750_, lean_object* v___y_2751_, lean_object* v___y_2752_, lean_object* v___y_2753_){
_start:
{
lean_object* v_res_2754_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalLiftLets___lam__2(v___f_2744_, v___y_2745_, v___y_2746_, v___y_2747_, v___y_2748_, v___y_2749_, v___y_2750_, v___y_2751_, v___y_2752_);
v_res_2754_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2754_, 0, _res.v0);
}
lean_dec(v___y_2752_);
lean_dec_ref(v___y_2751_);
lean_dec(v___y_2750_);
lean_dec_ref(v___y_2749_);
lean_dec(v___y_2748_);
lean_dec_ref(v___y_2747_);
lean_dec(v___y_2746_);
lean_dec_ref(v___y_2745_);
return v_res_2754_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalLiftLets___lam__3(lean_object* v_h_2755_, lean_object* v_a_2756_, lean_object* v___y_2757_, lean_object* v___y_2758_, lean_object* v___y_2759_, lean_object* v___y_2760_, lean_object* v___y_2761_, lean_object* v___y_2762_, lean_object* v___y_2763_, lean_object* v___y_2764_){
_start:
{
lean_object* v___y_2766_; uint8_t v___y_2767_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_2758_, v___y_2761_, v___y_2762_, v___y_2763_, v___y_2764_);
v___y_2766_ = _res.v0;
v___y_2767_ = _res.v1;
}
if (v___y_2767_ == 0)
{
lean_object* v___y_2768_; uint8_t v___y_2769_; 
{
struct lean_results_1 _res = l_Lean_MVarId_liftLetsLocalDecl(v___y_2766_, v_h_2755_, v_a_2756_, v___y_2761_, v___y_2762_, v___y_2763_, v___y_2764_);
v___y_2768_ = _res.v0;
v___y_2769_ = _res.v1;
}
if (v___y_2769_ == 0)
{
lean_object* v___x_2770_; lean_object* v___x_2771_; 
v___x_2770_ = lean_box(0);
v___x_2771_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2771_, 0, v___y_2768_);
lean_ctor_set(v___x_2771_, 1, v___x_2770_);
return l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_2771_, v___y_2758_, v___y_2761_, v___y_2762_, v___y_2763_, v___y_2764_);
}
else
{
uint8_t v_tag_2774_; 
v_tag_2774_ = 1;
struct lean_results_1 _res = {v___y_2768_, v_tag_2774_};
return _res;
}
}
else
{
uint8_t v_tag_2775_; 
lean_dec_ref(v_a_2756_);
lean_dec(v_h_2755_);
v_tag_2775_ = 1;
struct lean_results_1 _res = {v___y_2766_, v_tag_2775_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalLiftLets___lam__3___boxed(lean_object* v_h_2776_, lean_object* v_a_2777_, lean_object* v___y_2778_, lean_object* v___y_2779_, lean_object* v___y_2780_, lean_object* v___y_2781_, lean_object* v___y_2782_, lean_object* v___y_2783_, lean_object* v___y_2784_, lean_object* v___y_2785_, lean_object* v___y_2786_){
_start:
{
lean_object* v_res_2787_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalLiftLets___lam__3(v_h_2776_, v_a_2777_, v___y_2778_, v___y_2779_, v___y_2780_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_, v___y_2785_);
v_res_2787_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2787_, 0, _res.v0);
}
lean_dec(v___y_2785_);
lean_dec_ref(v___y_2784_);
lean_dec(v___y_2783_);
lean_dec_ref(v___y_2782_);
lean_dec(v___y_2781_);
lean_dec_ref(v___y_2780_);
lean_dec(v___y_2779_);
lean_dec_ref(v___y_2778_);
return v_res_2787_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalLiftLets___lam__4(lean_object* v_a_2788_, lean_object* v_h_2789_, lean_object* v___y_2790_, lean_object* v___y_2791_, lean_object* v___y_2792_, lean_object* v___y_2793_, lean_object* v___y_2794_, lean_object* v___y_2795_, lean_object* v___y_2796_, lean_object* v___y_2797_){
_start:
{
lean_object* v___f_2799_; 
v___f_2799_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalLiftLets___lam__3___boxed), 11, 2);
lean_closure_set(v___f_2799_, 0, v_h_2789_);
lean_closure_set(v___f_2799_, 1, v_a_2788_);
return l_Lean_Elab_Tactic_withMainContext___redArg(v___f_2799_, v___y_2790_, v___y_2791_, v___y_2792_, v___y_2793_, v___y_2794_, v___y_2795_, v___y_2796_, v___y_2797_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalLiftLets___lam__4___boxed(lean_object* v_a_2802_, lean_object* v_h_2803_, lean_object* v___y_2804_, lean_object* v___y_2805_, lean_object* v___y_2806_, lean_object* v___y_2807_, lean_object* v___y_2808_, lean_object* v___y_2809_, lean_object* v___y_2810_, lean_object* v___y_2811_, lean_object* v___y_2812_){
_start:
{
lean_object* v_res_2813_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalLiftLets___lam__4(v_a_2802_, v_h_2803_, v___y_2804_, v___y_2805_, v___y_2806_, v___y_2807_, v___y_2808_, v___y_2809_, v___y_2810_, v___y_2811_);
v_res_2813_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2813_, 0, _res.v0);
}
lean_dec(v___y_2811_);
lean_dec_ref(v___y_2810_);
lean_dec(v___y_2809_);
lean_dec_ref(v___y_2808_);
lean_dec(v___y_2807_);
lean_dec_ref(v___y_2806_);
lean_dec(v___y_2805_);
lean_dec_ref(v___y_2804_);
return v_res_2813_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalLiftLets(lean_object* v_x_2821_, lean_object* v_a_2822_, lean_object* v_a_2823_, lean_object* v_a_2824_, lean_object* v_a_2825_, lean_object* v_a_2826_, lean_object* v_a_2827_, lean_object* v_a_2828_, lean_object* v_a_2829_){
_start:
{
lean_object* v___x_2831_; uint8_t v___x_2832_; 
v___x_2831_ = ((lean_object*)(l_Lean_Elab_Tactic_evalLiftLets___closed__1));
lean_inc(v_x_2821_);
v___x_2832_ = l_Lean_Syntax_isOfKind(v_x_2821_, v___x_2831_);
if (v___x_2832_ == 0)
{
lean_dec(v_x_2821_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalExtractLets_spec__1___redArg();
}
else
{
lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; uint8_t v___x_2838_; 
v___x_2835_ = lean_unsigned_to_nat(1u);
v___x_2836_ = l_Lean_Syntax_getArg(v_x_2821_, v___x_2835_);
v___x_2837_ = ((lean_object*)(l_Lean_Elab_Tactic_evalExtractLets___closed__4));
lean_inc(v___x_2836_);
v___x_2838_ = l_Lean_Syntax_isOfKind(v___x_2836_, v___x_2837_);
if (v___x_2838_ == 0)
{
lean_dec(v___x_2836_);
lean_dec(v_x_2821_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalExtractLets_spec__1___redArg();
}
else
{
lean_object* v___f_2841_; lean_object* v___y_2843_; lean_object* v___y_2844_; lean_object* v___y_2845_; lean_object* v___y_2846_; lean_object* v___y_2847_; lean_object* v___y_2848_; lean_object* v___y_2849_; lean_object* v___y_2850_; lean_object* v___y_2851_; lean_object* v___y_2852_; lean_object* v___y_2853_; lean_object* v_loc_x3f_2859_; lean_object* v___y_2860_; lean_object* v___y_2861_; lean_object* v___y_2862_; lean_object* v___y_2863_; lean_object* v___y_2864_; lean_object* v___y_2865_; lean_object* v___y_2866_; lean_object* v___y_2867_; lean_object* v___x_2885_; lean_object* v___x_2886_; uint8_t v___x_2887_; 
v___f_2841_ = ((lean_object*)(l_Lean_Elab_Tactic_evalLiftLets___closed__2));
v___x_2885_ = lean_unsigned_to_nat(2u);
v___x_2886_ = l_Lean_Syntax_getArg(v_x_2821_, v___x_2885_);
lean_dec(v_x_2821_);
v___x_2887_ = l_Lean_Syntax_isNone(v___x_2886_);
if (v___x_2887_ == 0)
{
uint8_t v___x_2888_; 
lean_inc(v___x_2886_);
v___x_2888_ = l_Lean_Syntax_matchesNull(v___x_2886_, v___x_2835_);
if (v___x_2888_ == 0)
{
lean_dec(v___x_2886_);
lean_dec(v___x_2836_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalExtractLets_spec__1___redArg();
}
else
{
lean_object* v___x_2891_; lean_object* v_loc_x3f_2892_; lean_object* v___x_2893_; uint8_t v___x_2894_; 
v___x_2891_ = lean_unsigned_to_nat(0u);
v_loc_x3f_2892_ = l_Lean_Syntax_getArg(v___x_2886_, v___x_2891_);
lean_dec(v___x_2886_);
v___x_2893_ = ((lean_object*)(l_Lean_Elab_Tactic_evalExtractLets___closed__7));
lean_inc(v_loc_x3f_2892_);
v___x_2894_ = l_Lean_Syntax_isOfKind(v_loc_x3f_2892_, v___x_2893_);
if (v___x_2894_ == 0)
{
lean_dec(v_loc_x3f_2892_);
lean_dec(v___x_2836_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalExtractLets_spec__1___redArg();
}
else
{
lean_object* v___x_2897_; 
v___x_2897_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2897_, 0, v_loc_x3f_2892_);
v_loc_x3f_2859_ = v___x_2897_;
v___y_2860_ = v_a_2822_;
v___y_2861_ = v_a_2823_;
v___y_2862_ = v_a_2824_;
v___y_2863_ = v_a_2825_;
v___y_2864_ = v_a_2826_;
v___y_2865_ = v_a_2827_;
v___y_2866_ = v_a_2828_;
v___y_2867_ = v_a_2829_;
goto v___jp_2858_;
}
}
}
else
{
lean_object* v___x_2898_; 
lean_dec(v___x_2886_);
v___x_2898_ = lean_box(0);
v_loc_x3f_2859_ = v___x_2898_;
v___y_2860_ = v_a_2822_;
v___y_2861_ = v_a_2823_;
v___y_2862_ = v_a_2824_;
v___y_2863_ = v_a_2825_;
v___y_2864_ = v_a_2826_;
v___y_2865_ = v_a_2827_;
v___y_2866_ = v_a_2828_;
v___y_2867_ = v_a_2829_;
goto v___jp_2858_;
}
v___jp_2842_:
{
lean_object* v___x_2854_; lean_object* v___x_2855_; lean_object* v___y_2856_; uint8_t v___y_2857_; 
v___x_2854_ = l_Lean_mkOptionalNode(v___y_2853_);
v___x_2855_ = l_Lean_Elab_Tactic_expandOptLocation(v___x_2854_);
lean_dec(v___x_2854_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_withLocation(v___x_2855_, v___y_2845_, v___y_2843_, v___f_2841_, v___y_2849_, v___y_2850_, v___y_2852_, v___y_2846_, v___y_2851_, v___y_2844_, v___y_2847_, v___y_2848_);
v___y_2856_ = _res.v0;
v___y_2857_ = _res.v1;
}
lean_dec(v___x_2855_);
struct lean_results_1 _res = {v___y_2856_, v___y_2857_};
return _res;
}
v___jp_2858_:
{
uint8_t v___x_2868_; lean_object* v___x_2869_; lean_object* v___y_2870_; uint8_t v___y_2871_; 
v___x_2868_ = 0;
v___x_2869_ = lean_alloc_ctor(0, 0, 11);
lean_ctor_set_uint8(v___x_2869_, 0, v___x_2868_);
lean_ctor_set_uint8(v___x_2869_, 1, v___x_2838_);
lean_ctor_set_uint8(v___x_2869_, 2, v___x_2868_);
lean_ctor_set_uint8(v___x_2869_, 3, v___x_2838_);
lean_ctor_set_uint8(v___x_2869_, 4, v___x_2838_);
lean_ctor_set_uint8(v___x_2869_, 5, v___x_2868_);
lean_ctor_set_uint8(v___x_2869_, 6, v___x_2838_);
lean_ctor_set_uint8(v___x_2869_, 7, v___x_2838_);
lean_ctor_set_uint8(v___x_2869_, 8, v___x_2868_);
lean_ctor_set_uint8(v___x_2869_, 9, v___x_2838_);
lean_ctor_set_uint8(v___x_2869_, 10, v___x_2838_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabLiftLetsConfig___redArg(v___x_2836_, v___x_2869_, v___x_2838_, v___y_2860_, v___y_2866_, v___y_2867_);
v___y_2870_ = _res.v0;
v___y_2871_ = _res.v1;
}
if (v___y_2871_ == 0)
{
lean_object* v___f_2872_; lean_object* v___f_2873_; lean_object* v___f_2874_; 
lean_inc(v___y_2870_);
v___f_2872_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalLiftLets___lam__1___boxed), 10, 1);
lean_closure_set(v___f_2872_, 0, v___y_2870_);
v___f_2873_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalLiftLets___lam__2___boxed), 10, 1);
lean_closure_set(v___f_2873_, 0, v___f_2872_);
v___f_2874_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalLiftLets___lam__4___boxed), 11, 1);
lean_closure_set(v___f_2874_, 0, v___y_2870_);
if (!lean_is_scalar(v_loc_x3f_2859_))
{
lean_object* v_val_2876_; lean_object* v___x_2878_; uint8_t v_isShared_2879_; uint8_t v_isSharedCheck_2883_; 
v_val_2876_ = lean_ctor_get(v_loc_x3f_2859_, 0);
v_isSharedCheck_2883_ = !lean_is_exclusive(v_loc_x3f_2859_);
if (v_isSharedCheck_2883_ == 0)
{
v___x_2878_ = v_loc_x3f_2859_;
v_isShared_2879_ = v_isSharedCheck_2883_;
goto v_resetjp_2877_;
}
else
{
lean_inc(v_val_2876_);
lean_dec(v_loc_x3f_2859_);
v___x_2878_ = lean_box(0);
v_isShared_2879_ = v_isSharedCheck_2883_;
goto v_resetjp_2877_;
}
v_resetjp_2877_:
{
lean_object* v___x_2881_; 
if (v_isShared_2879_ == 0)
{
v___x_2881_ = v___x_2878_;
goto v_reusejp_2880_;
}
else
{
lean_object* v_reuseFailAlloc_2882_; 
v_reuseFailAlloc_2882_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2882_, 0, v_val_2876_);
v___x_2881_ = v_reuseFailAlloc_2882_;
goto v_reusejp_2880_;
}
v_reusejp_2880_:
{
v___y_2843_ = v___f_2873_;
v___y_2844_ = v___y_2865_;
v___y_2845_ = v___f_2874_;
v___y_2846_ = v___y_2863_;
v___y_2847_ = v___y_2866_;
v___y_2848_ = v___y_2867_;
v___y_2849_ = v___y_2860_;
v___y_2850_ = v___y_2861_;
v___y_2851_ = v___y_2864_;
v___y_2852_ = v___y_2862_;
v___y_2853_ = v___x_2881_;
goto v___jp_2842_;
}
}
}
else
{
lean_object* v___x_2875_; 
v___x_2875_ = lean_box(0);
v___y_2843_ = v___f_2873_;
v___y_2844_ = v___y_2865_;
v___y_2845_ = v___f_2874_;
v___y_2846_ = v___y_2863_;
v___y_2847_ = v___y_2866_;
v___y_2848_ = v___y_2867_;
v___y_2849_ = v___y_2860_;
v___y_2850_ = v___y_2861_;
v___y_2851_ = v___y_2864_;
v___y_2852_ = v___y_2862_;
v___y_2853_ = v___x_2875_;
goto v___jp_2842_;
}
}
else
{
uint8_t v_tag_2884_; 
lean_dec(v_loc_x3f_2859_);
v_tag_2884_ = 1;
struct lean_results_1 _res = {v___y_2870_, v_tag_2884_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalLiftLets___boxed(lean_object* v_x_2899_, lean_object* v_a_2900_, lean_object* v_a_2901_, lean_object* v_a_2902_, lean_object* v_a_2903_, lean_object* v_a_2904_, lean_object* v_a_2905_, lean_object* v_a_2906_, lean_object* v_a_2907_, lean_object* v_a_2908_){
_start:
{
lean_object* v_res_2909_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalLiftLets(v_x_2899_, v_a_2900_, v_a_2901_, v_a_2902_, v_a_2903_, v_a_2904_, v_a_2905_, v_a_2906_, v_a_2907_);
v_res_2909_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2909_, 0, _res.v0);
}
lean_dec(v_a_2907_);
lean_dec_ref(v_a_2906_);
lean_dec(v_a_2905_);
lean_dec_ref(v_a_2904_);
lean_dec(v_a_2903_);
lean_dec_ref(v_a_2902_);
lean_dec(v_a_2901_);
lean_dec_ref(v_a_2900_);
return v_res_2909_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLiftLets___regBuiltin_Lean_Elab_Tactic_evalLiftLets__1(){
_start:
{
lean_object* v___x_2917_; lean_object* v___x_2918_; lean_object* v___x_2919_; lean_object* v___x_2920_; 
v___x_2917_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_2918_ = ((lean_object*)(l_Lean_Elab_Tactic_evalLiftLets___closed__1));
v___x_2919_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLiftLets___regBuiltin_Lean_Elab_Tactic_evalLiftLets__1___closed__1));
v___x_2920_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalLiftLets___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2917_, v___x_2918_, v___x_2919_, v___x_2920_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLiftLets___regBuiltin_Lean_Elab_Tactic_evalLiftLets__1___boxed(lean_object* v_a_2923_){
_start:
{
lean_object* v_res_2924_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLiftLets___regBuiltin_Lean_Elab_Tactic_evalLiftLets__1();
v_res_2924_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2924_, 0, _res.v0);
}
return v_res_2924_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_evalLetToHave___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2926_; lean_object* v___x_2927_; 
v___x_2926_ = ((lean_object*)(l_Lean_Elab_Tactic_evalLetToHave___lam__0___closed__0));
v___x_2927_ = l_Lean_stringToMessageData(v___x_2926_);
return v___x_2927_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalLetToHave___lam__0(lean_object* v_x_2928_, lean_object* v___y_2929_, lean_object* v___y_2930_, lean_object* v___y_2931_, lean_object* v___y_2932_, lean_object* v___y_2933_, lean_object* v___y_2934_, lean_object* v___y_2935_, lean_object* v___y_2936_){
_start:
{
lean_object* v___x_2938_; 
v___x_2938_ = lean_obj_once(&l_Lean_Elab_Tactic_evalLetToHave___lam__0___closed__1, &l_Lean_Elab_Tactic_evalLetToHave___lam__0___closed__1_once, _init_l_Lean_Elab_Tactic_evalLetToHave___lam__0___closed__1);
return l_Lean_throwError___at___00Lean_Elab_Tactic_evalExtractLets_spec__0___redArg(v___x_2938_, v___y_2933_, v___y_2934_, v___y_2935_, v___y_2936_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalLetToHave___lam__0___boxed(lean_object* v_x_2941_, lean_object* v___y_2942_, lean_object* v___y_2943_, lean_object* v___y_2944_, lean_object* v___y_2945_, lean_object* v___y_2946_, lean_object* v___y_2947_, lean_object* v___y_2948_, lean_object* v___y_2949_, lean_object* v___y_2950_){
_start:
{
lean_object* v_res_2951_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalLetToHave___lam__0(v_x_2941_, v___y_2942_, v___y_2943_, v___y_2944_, v___y_2945_, v___y_2946_, v___y_2947_, v___y_2948_, v___y_2949_);
v_res_2951_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2951_, 0, _res.v0);
}
lean_dec(v___y_2949_);
lean_dec_ref(v___y_2948_);
lean_dec(v___y_2947_);
lean_dec_ref(v___y_2946_);
lean_dec(v___y_2945_);
lean_dec_ref(v___y_2944_);
lean_dec(v___y_2943_);
lean_dec_ref(v___y_2942_);
lean_dec(v_x_2941_);
return v_res_2951_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalLetToHave___lam__1(uint8_t v___x_2952_, lean_object* v___y_2953_, lean_object* v___y_2954_, lean_object* v___y_2955_, lean_object* v___y_2956_, lean_object* v___y_2957_, lean_object* v___y_2958_, lean_object* v___y_2959_, lean_object* v___y_2960_){
_start:
{
lean_object* v___y_2962_; uint8_t v___y_2963_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_2954_, v___y_2957_, v___y_2958_, v___y_2959_, v___y_2960_);
v___y_2962_ = _res.v0;
v___y_2963_ = _res.v1;
}
if (v___y_2963_ == 0)
{
lean_object* v___y_2964_; uint8_t v___y_2965_; 
{
struct lean_results_1 _res = l_Lean_MVarId_letToHave(v___y_2962_, v___x_2952_, v___y_2957_, v___y_2958_, v___y_2959_, v___y_2960_);
v___y_2964_ = _res.v0;
v___y_2965_ = _res.v1;
}
if (v___y_2965_ == 0)
{
lean_object* v___x_2966_; lean_object* v___x_2967_; 
v___x_2966_ = lean_box(0);
v___x_2967_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2967_, 0, v___y_2964_);
lean_ctor_set(v___x_2967_, 1, v___x_2966_);
return l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_2967_, v___y_2954_, v___y_2957_, v___y_2958_, v___y_2959_, v___y_2960_);
}
else
{
uint8_t v_tag_2970_; 
v_tag_2970_ = 1;
struct lean_results_1 _res = {v___y_2964_, v_tag_2970_};
return _res;
}
}
else
{
uint8_t v_tag_2971_; 
v_tag_2971_ = 1;
struct lean_results_1 _res = {v___y_2962_, v_tag_2971_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalLetToHave___lam__1___boxed(lean_object* v___x_2972_, lean_object* v___y_2973_, lean_object* v___y_2974_, lean_object* v___y_2975_, lean_object* v___y_2976_, lean_object* v___y_2977_, lean_object* v___y_2978_, lean_object* v___y_2979_, lean_object* v___y_2980_, lean_object* v___y_2981_){
_start:
{
uint8_t v___x_894__boxed_2982_; lean_object* v_res_2983_; 
v___x_894__boxed_2982_ = lean_unbox(v___x_2972_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalLetToHave___lam__1(v___x_894__boxed_2982_, v___y_2973_, v___y_2974_, v___y_2975_, v___y_2976_, v___y_2977_, v___y_2978_, v___y_2979_, v___y_2980_);
v_res_2983_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2983_, 0, _res.v0);
}
lean_dec(v___y_2980_);
lean_dec_ref(v___y_2979_);
lean_dec(v___y_2978_);
lean_dec_ref(v___y_2977_);
lean_dec(v___y_2976_);
lean_dec_ref(v___y_2975_);
lean_dec(v___y_2974_);
lean_dec_ref(v___y_2973_);
return v_res_2983_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalLetToHave___lam__3(lean_object* v_h_2984_, uint8_t v___x_2985_, lean_object* v___y_2986_, lean_object* v___y_2987_, lean_object* v___y_2988_, lean_object* v___y_2989_, lean_object* v___y_2990_, lean_object* v___y_2991_, lean_object* v___y_2992_, lean_object* v___y_2993_){
_start:
{
lean_object* v___y_2995_; uint8_t v___y_2996_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_2987_, v___y_2990_, v___y_2991_, v___y_2992_, v___y_2993_);
v___y_2995_ = _res.v0;
v___y_2996_ = _res.v1;
}
if (v___y_2996_ == 0)
{
lean_object* v___y_2997_; uint8_t v___y_2998_; 
{
struct lean_results_1 _res = l_Lean_MVarId_letToHaveLocalDecl(v___y_2995_, v_h_2984_, v___x_2985_, v___y_2990_, v___y_2991_, v___y_2992_, v___y_2993_);
v___y_2997_ = _res.v0;
v___y_2998_ = _res.v1;
}
if (v___y_2998_ == 0)
{
lean_object* v___x_2999_; lean_object* v___x_3000_; 
v___x_2999_ = lean_box(0);
v___x_3000_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3000_, 0, v___y_2997_);
lean_ctor_set(v___x_3000_, 1, v___x_2999_);
return l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_3000_, v___y_2987_, v___y_2990_, v___y_2991_, v___y_2992_, v___y_2993_);
}
else
{
uint8_t v_tag_3003_; 
v_tag_3003_ = 1;
struct lean_results_1 _res = {v___y_2997_, v_tag_3003_};
return _res;
}
}
else
{
uint8_t v_tag_3004_; 
lean_dec(v_h_2984_);
v_tag_3004_ = 1;
struct lean_results_1 _res = {v___y_2995_, v_tag_3004_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalLetToHave___lam__3___boxed(lean_object* v_h_3005_, lean_object* v___x_3006_, lean_object* v___y_3007_, lean_object* v___y_3008_, lean_object* v___y_3009_, lean_object* v___y_3010_, lean_object* v___y_3011_, lean_object* v___y_3012_, lean_object* v___y_3013_, lean_object* v___y_3014_, lean_object* v___y_3015_){
_start:
{
uint8_t v___x_952__boxed_3016_; lean_object* v_res_3017_; 
v___x_952__boxed_3016_ = lean_unbox(v___x_3006_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalLetToHave___lam__3(v_h_3005_, v___x_952__boxed_3016_, v___y_3007_, v___y_3008_, v___y_3009_, v___y_3010_, v___y_3011_, v___y_3012_, v___y_3013_, v___y_3014_);
v_res_3017_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3017_, 0, _res.v0);
}
lean_dec(v___y_3014_);
lean_dec_ref(v___y_3013_);
lean_dec(v___y_3012_);
lean_dec_ref(v___y_3011_);
lean_dec(v___y_3010_);
lean_dec_ref(v___y_3009_);
lean_dec(v___y_3008_);
lean_dec_ref(v___y_3007_);
return v_res_3017_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalLetToHave___lam__2(uint8_t v___x_3018_, lean_object* v_h_3019_, lean_object* v___y_3020_, lean_object* v___y_3021_, lean_object* v___y_3022_, lean_object* v___y_3023_, lean_object* v___y_3024_, lean_object* v___y_3025_, lean_object* v___y_3026_, lean_object* v___y_3027_){
_start:
{
lean_object* v___x_3029_; lean_object* v___f_3030_; 
v___x_3029_ = lean_box(v___x_3018_);
v___f_3030_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalLetToHave___lam__3___boxed), 11, 2);
lean_closure_set(v___f_3030_, 0, v_h_3019_);
lean_closure_set(v___f_3030_, 1, v___x_3029_);
return l_Lean_Elab_Tactic_withMainContext___redArg(v___f_3030_, v___y_3020_, v___y_3021_, v___y_3022_, v___y_3023_, v___y_3024_, v___y_3025_, v___y_3026_, v___y_3027_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalLetToHave___lam__2___boxed(lean_object* v___x_3033_, lean_object* v_h_3034_, lean_object* v___y_3035_, lean_object* v___y_3036_, lean_object* v___y_3037_, lean_object* v___y_3038_, lean_object* v___y_3039_, lean_object* v___y_3040_, lean_object* v___y_3041_, lean_object* v___y_3042_, lean_object* v___y_3043_){
_start:
{
uint8_t v___x_1004__boxed_3044_; lean_object* v_res_3045_; 
v___x_1004__boxed_3044_ = lean_unbox(v___x_3033_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalLetToHave___lam__2(v___x_1004__boxed_3044_, v_h_3034_, v___y_3035_, v___y_3036_, v___y_3037_, v___y_3038_, v___y_3039_, v___y_3040_, v___y_3041_, v___y_3042_);
v_res_3045_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3045_, 0, _res.v0);
}
lean_dec(v___y_3042_);
lean_dec_ref(v___y_3041_);
lean_dec(v___y_3040_);
lean_dec_ref(v___y_3039_);
lean_dec(v___y_3038_);
lean_dec_ref(v___y_3037_);
lean_dec(v___y_3036_);
lean_dec_ref(v___y_3035_);
return v_res_3045_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalLetToHave(lean_object* v_x_3053_, lean_object* v_a_3054_, lean_object* v_a_3055_, lean_object* v_a_3056_, lean_object* v_a_3057_, lean_object* v_a_3058_, lean_object* v_a_3059_, lean_object* v_a_3060_, lean_object* v_a_3061_){
_start:
{
lean_object* v___x_3063_; uint8_t v___x_3064_; 
v___x_3063_ = ((lean_object*)(l_Lean_Elab_Tactic_evalLetToHave___closed__1));
lean_inc(v_x_3053_);
v___x_3064_ = l_Lean_Syntax_isOfKind(v_x_3053_, v___x_3063_);
if (v___x_3064_ == 0)
{
lean_dec(v_x_3053_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalExtractLets_spec__1___redArg();
}
else
{
lean_object* v___f_3067_; lean_object* v___x_3068_; lean_object* v___f_3069_; lean_object* v___f_3070_; lean_object* v___x_3071_; lean_object* v___f_3072_; lean_object* v___y_3074_; lean_object* v___y_3075_; lean_object* v___y_3076_; lean_object* v___y_3077_; lean_object* v___y_3078_; lean_object* v___y_3079_; lean_object* v___y_3080_; lean_object* v___y_3081_; lean_object* v___y_3082_; lean_object* v___x_3087_; lean_object* v___x_3088_; uint8_t v___x_3089_; 
v___f_3067_ = ((lean_object*)(l_Lean_Elab_Tactic_evalLetToHave___closed__2));
v___x_3068_ = lean_box(v___x_3064_);
v___f_3069_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalLetToHave___lam__1___boxed), 10, 1);
lean_closure_set(v___f_3069_, 0, v___x_3068_);
v___f_3070_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalLiftLets___lam__2___boxed), 10, 1);
lean_closure_set(v___f_3070_, 0, v___f_3069_);
v___x_3071_ = lean_box(v___x_3064_);
v___f_3072_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalLetToHave___lam__2___boxed), 11, 1);
lean_closure_set(v___f_3072_, 0, v___x_3071_);
v___x_3087_ = lean_unsigned_to_nat(1u);
v___x_3088_ = l_Lean_Syntax_getArg(v_x_3053_, v___x_3087_);
lean_dec(v_x_3053_);
v___x_3089_ = l_Lean_Syntax_isNone(v___x_3088_);
if (v___x_3089_ == 0)
{
uint8_t v___x_3090_; 
lean_inc(v___x_3088_);
v___x_3090_ = l_Lean_Syntax_matchesNull(v___x_3088_, v___x_3087_);
if (v___x_3090_ == 0)
{
lean_dec(v___x_3088_);
lean_dec_ref(v___f_3072_);
lean_dec_ref(v___f_3070_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalExtractLets_spec__1___redArg();
}
else
{
lean_object* v___x_3093_; lean_object* v_loc_x3f_3094_; lean_object* v___x_3095_; uint8_t v___x_3096_; 
v___x_3093_ = lean_unsigned_to_nat(0u);
v_loc_x3f_3094_ = l_Lean_Syntax_getArg(v___x_3088_, v___x_3093_);
lean_dec(v___x_3088_);
v___x_3095_ = ((lean_object*)(l_Lean_Elab_Tactic_evalExtractLets___closed__7));
lean_inc(v_loc_x3f_3094_);
v___x_3096_ = l_Lean_Syntax_isOfKind(v_loc_x3f_3094_, v___x_3095_);
if (v___x_3096_ == 0)
{
lean_dec(v_loc_x3f_3094_);
lean_dec_ref(v___f_3072_);
lean_dec_ref(v___f_3070_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalExtractLets_spec__1___redArg();
}
else
{
lean_object* v___x_3099_; 
v___x_3099_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3099_, 0, v_loc_x3f_3094_);
v___y_3074_ = v_a_3061_;
v___y_3075_ = v_a_3055_;
v___y_3076_ = v_a_3054_;
v___y_3077_ = v_a_3059_;
v___y_3078_ = v_a_3056_;
v___y_3079_ = v_a_3058_;
v___y_3080_ = v_a_3057_;
v___y_3081_ = v_a_3060_;
v___y_3082_ = v___x_3099_;
goto v___jp_3073_;
}
}
}
else
{
lean_object* v___x_3100_; 
lean_dec(v___x_3088_);
v___x_3100_ = lean_box(0);
v___y_3074_ = v_a_3061_;
v___y_3075_ = v_a_3055_;
v___y_3076_ = v_a_3054_;
v___y_3077_ = v_a_3059_;
v___y_3078_ = v_a_3056_;
v___y_3079_ = v_a_3058_;
v___y_3080_ = v_a_3057_;
v___y_3081_ = v_a_3060_;
v___y_3082_ = v___x_3100_;
goto v___jp_3073_;
}
v___jp_3073_:
{
lean_object* v___x_3083_; lean_object* v___x_3084_; lean_object* v___y_3085_; uint8_t v___y_3086_; 
v___x_3083_ = l_Lean_mkOptionalNode(v___y_3082_);
v___x_3084_ = l_Lean_Elab_Tactic_expandOptLocation(v___x_3083_);
lean_dec(v___x_3083_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_withLocation(v___x_3084_, v___f_3072_, v___f_3070_, v___f_3067_, v___y_3076_, v___y_3075_, v___y_3078_, v___y_3080_, v___y_3079_, v___y_3077_, v___y_3081_, v___y_3074_);
v___y_3085_ = _res.v0;
v___y_3086_ = _res.v1;
}
lean_dec(v___x_3084_);
struct lean_results_1 _res = {v___y_3085_, v___y_3086_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalLetToHave___boxed(lean_object* v_x_3101_, lean_object* v_a_3102_, lean_object* v_a_3103_, lean_object* v_a_3104_, lean_object* v_a_3105_, lean_object* v_a_3106_, lean_object* v_a_3107_, lean_object* v_a_3108_, lean_object* v_a_3109_, lean_object* v_a_3110_){
_start:
{
lean_object* v_res_3111_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalLetToHave(v_x_3101_, v_a_3102_, v_a_3103_, v_a_3104_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_);
v_res_3111_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3111_, 0, _res.v0);
}
lean_dec(v_a_3109_);
lean_dec_ref(v_a_3108_);
lean_dec(v_a_3107_);
lean_dec_ref(v_a_3106_);
lean_dec(v_a_3105_);
lean_dec_ref(v_a_3104_);
lean_dec(v_a_3103_);
lean_dec_ref(v_a_3102_);
return v_res_3111_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLetToHave___regBuiltin_Lean_Elab_Tactic_evalLetToHave__1(){
_start:
{
lean_object* v___x_3119_; lean_object* v___x_3120_; lean_object* v___x_3121_; lean_object* v___x_3122_; 
v___x_3119_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_3120_ = ((lean_object*)(l_Lean_Elab_Tactic_evalLetToHave___closed__1));
v___x_3121_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLetToHave___regBuiltin_Lean_Elab_Tactic_evalLetToHave__1___closed__1));
v___x_3122_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalLetToHave___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3119_, v___x_3120_, v___x_3121_, v___x_3122_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLetToHave___regBuiltin_Lean_Elab_Tactic_evalLetToHave__1___boxed(lean_object* v_a_3125_){
_start:
{
lean_object* v_res_3126_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLetToHave___regBuiltin_Lean_Elab_Tactic_evalLetToHave__1();
v_res_3126_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3126_, 0, _res.v0);
}
return v_res_3126_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Lets(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_Location(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Binders(uint8_t builtin);
lean_object* runtime_initialize_Lean_Linter_Init(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_ConfigEval(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_Lets(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Lets(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Location(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Binders(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Linter_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_ConfigEval(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_initFn_00___x40_Lean_Elab_Tactic_Lets_363591437____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Elab_Tactic_linter_tactic_unusedName = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Elab_Tactic_linter_tactic_unusedName);
lean_dec_ref(res);
l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig = _init_l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig();
lean_mark_persistent(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig);
res = l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalExtractLets___regBuiltin_Lean_Elab_Tactic_evalExtractLets__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig = _init_l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig();
lean_mark_persistent(l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig);
res = l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLiftLets___regBuiltin_Lean_Elab_Tactic_evalLiftLets__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_evalLetToHave___regBuiltin_Lean_Elab_Tactic_evalLetToHave__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_Lets(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Lets(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_Location(uint8_t builtin);
lean_object* initialize_Lean_Elab_Binders(uint8_t builtin);
lean_object* initialize_Lean_Linter_Init(uint8_t builtin);
lean_object* initialize_Lean_Elab_ConfigEval(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_Lets(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Lets(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_Location(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Binders(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Linter_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_ConfigEval(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Lets(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_Lets(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_Lets(builtin);
}
#ifdef __cplusplus
}
#endif
