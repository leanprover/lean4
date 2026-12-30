// Lean compiler output
// Module: Lean.Elab.Extra
// Imports: public import Lean.Elab.App public import Lean.Elab.BuiltinNotation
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
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Term_elabAppArgs(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFunUnit___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_withTermInfoContext_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_ensureHasType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEqGuarded(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_coerceSimple_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
struct lean_results_1 l_Lean_Elab_Term_mkCoe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Name_getPrefix(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
extern lean_object* l_Lean_Meta_defaultInstanceExtension;
extern lean_object* l_Lean_Meta_instInhabitedDefaultInstances_default;
lean_object* lean_thunk_pure(lean_object*);
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_thunk_get_own(lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_ConstantInfo_type(lean_object*);
lean_object* l_Lean_Expr_getForallBody(lean_object*);
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_trySynthInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
extern lean_object* l_Lean_Elab_Term_termElabAttribute;
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_tryPostponeIfNoneOrMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_elabTerm(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isTypeApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshLevelMVar(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_succ___override(lean_object*);
lean_object* l_Lean_mkSort(lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVar(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_mkConst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_tryPostpone(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_addBuiltinDeclarationRanges(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_expandMacroReportingDeprecated_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_withDeprecationContextForSyntax___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getHygieneInfo(lean_object*);
uint8_t l_Lean_Elab_Term_hasCDot(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_resolveId_x3f(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getId(lean_object*);
struct lean_results_1 l_Lean_Elab_Term_synthesizeSyntheticMVars(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_instantiate_level_mvars(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeLightImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getSepArgs(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_elabTermEnsuringType(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Expr_bvar___override(lean_object*);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkDefault(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkOfNonempty(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
struct lean_results_1 l_Lean_Meta_mkLabeledSorry(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1_spec__3___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1_spec__3___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1_spec__3___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1_spec__3___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1_spec__3___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1_spec__3___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1_spec__3___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1_spec__3___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1_spec__3___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1_spec__3___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 59, .m_capacity = 59, .m_length = 58, .m_data = "invalid 'for_in%' notation, expected type is not available"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn___closed__1;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 66, .m_data = "invalid 'for_in%' notation, expected type is not of the form `M α`"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn___closed__2 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_throwForInFailure___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = "failed to synthesize instance for 'for_in%' notation"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_throwForInFailure___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_throwForInFailure___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Extra_0__Lean_Elab_Term_throwForInFailure___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_throwForInFailure___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_throwForInFailure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_throwForInFailure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_elabForIn_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_elabForIn_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_elabForIn_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_elabForIn_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_elabForIn_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_elabForIn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Term_elabForIn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Elab_Term_elabForIn___closed__0 = (const lean_object*)&l_Lean_Elab_Term_elabForIn___closed__0_value;
static const lean_string_object l_Lean_Elab_Term_elabForIn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Elab_Term_elabForIn___closed__1 = (const lean_object*)&l_Lean_Elab_Term_elabForIn___closed__1_value;
static const lean_string_object l_Lean_Elab_Term_elabForIn___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lean_Elab_Term_elabForIn___closed__2 = (const lean_object*)&l_Lean_Elab_Term_elabForIn___closed__2_value;
static const lean_string_object l_Lean_Elab_Term_elabForIn___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "forInMacro"};
static const lean_object* l_Lean_Elab_Term_elabForIn___closed__3 = (const lean_object*)&l_Lean_Elab_Term_elabForIn___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Term_elabForIn___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Term_elabForIn___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__4_value_aux_0),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Term_elabForIn___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__4_value_aux_1),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Term_elabForIn___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__4_value_aux_2),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__3_value),LEAN_SCALAR_PTR_LITERAL(235, 146, 198, 65, 99, 218, 100, 233)}};
static const lean_object* l_Lean_Elab_Term_elabForIn___closed__4 = (const lean_object*)&l_Lean_Elab_Term_elabForIn___closed__4_value;
static const lean_string_object l_Lean_Elab_Term_elabForIn___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ForIn"};
static const lean_object* l_Lean_Elab_Term_elabForIn___closed__5 = (const lean_object*)&l_Lean_Elab_Term_elabForIn___closed__5_value;
static const lean_string_object l_Lean_Elab_Term_elabForIn___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "forIn"};
static const lean_object* l_Lean_Elab_Term_elabForIn___closed__6 = (const lean_object*)&l_Lean_Elab_Term_elabForIn___closed__6_value;
static const lean_ctor_object l_Lean_Elab_Term_elabForIn___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__5_value),LEAN_SCALAR_PTR_LITERAL(223, 152, 230, 155, 97, 233, 45, 158)}};
static const lean_ctor_object l_Lean_Elab_Term_elabForIn___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__7_value_aux_0),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__6_value),LEAN_SCALAR_PTR_LITERAL(9, 12, 142, 239, 44, 138, 10, 93)}};
static const lean_object* l_Lean_Elab_Term_elabForIn___closed__7 = (const lean_object*)&l_Lean_Elab_Term_elabForIn___closed__7_value;
static const lean_string_object l_Lean_Elab_Term_elabForIn___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "m"};
static const lean_object* l_Lean_Elab_Term_elabForIn___closed__8 = (const lean_object*)&l_Lean_Elab_Term_elabForIn___closed__8_value;
static const lean_ctor_object l_Lean_Elab_Term_elabForIn___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__8_value),LEAN_SCALAR_PTR_LITERAL(165, 239, 73, 172, 230, 126, 139, 134)}};
static const lean_object* l_Lean_Elab_Term_elabForIn___closed__9 = (const lean_object*)&l_Lean_Elab_Term_elabForIn___closed__9_value;
static const lean_string_object l_Lean_Elab_Term_elabForIn___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 1, .m_data = "α"};
static const lean_object* l_Lean_Elab_Term_elabForIn___closed__10 = (const lean_object*)&l_Lean_Elab_Term_elabForIn___closed__10_value;
static const lean_ctor_object l_Lean_Elab_Term_elabForIn___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__10_value),LEAN_SCALAR_PTR_LITERAL(102, 24, 27, 80, 217, 159, 184, 13)}};
static const lean_object* l_Lean_Elab_Term_elabForIn___closed__11 = (const lean_object*)&l_Lean_Elab_Term_elabForIn___closed__11_value;
static const lean_string_object l_Lean_Elab_Term_elabForIn___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "self"};
static const lean_object* l_Lean_Elab_Term_elabForIn___closed__12 = (const lean_object*)&l_Lean_Elab_Term_elabForIn___closed__12_value;
static const lean_ctor_object l_Lean_Elab_Term_elabForIn___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__12_value),LEAN_SCALAR_PTR_LITERAL(120, 226, 111, 209, 39, 160, 197, 219)}};
static const lean_object* l_Lean_Elab_Term_elabForIn___closed__13 = (const lean_object*)&l_Lean_Elab_Term_elabForIn___closed__13_value;
static const lean_ctor_object l_Lean_Elab_Term_elabForIn___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__5_value),LEAN_SCALAR_PTR_LITERAL(223, 152, 230, 155, 97, 233, 45, 158)}};
static const lean_object* l_Lean_Elab_Term_elabForIn___closed__14 = (const lean_object*)&l_Lean_Elab_Term_elabForIn___closed__14_value;
static const lean_string_object l_Lean_Elab_Term_elabForIn___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 52, .m_capacity = 52, .m_length = 51, .m_data = "failed to construct 'ForIn' instance for collection"};
static const lean_object* l_Lean_Elab_Term_elabForIn___closed__15 = (const lean_object*)&l_Lean_Elab_Term_elabForIn___closed__15_value;
static lean_once_cell_t l_Lean_Elab_Term_elabForIn___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Term_elabForIn___closed__16;
static const lean_string_object l_Lean_Elab_Term_elabForIn___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "\nand monad"};
static const lean_object* l_Lean_Elab_Term_elabForIn___closed__17 = (const lean_object*)&l_Lean_Elab_Term_elabForIn___closed__17_value;
static lean_once_cell_t l_Lean_Elab_Term_elabForIn___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Term_elabForIn___closed__18;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_elabForIn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_elabForIn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "elabForIn"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__2_value_aux_1),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__2_value),LEAN_SCALAR_PTR_LITERAL(252, 225, 247, 249, 114, 131, 135, 109)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(227, 34, 236, 223, 176, 152, 238, 124)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(26) << 1) | 1)),((lean_object*)(((size_t)(32) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)(((size_t)(31) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___closed__0_value),((lean_object*)(((size_t)(32) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___closed__1_value),((lean_object*)(((size_t)(31) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(26) << 1) | 1)),((lean_object*)(((size_t)(36) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(26) << 1) | 1)),((lean_object*)(((size_t)(45) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___closed__3_value),((lean_object*)(((size_t)(36) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___closed__4_value),((lean_object*)(((size_t)(45) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___boxed(lean_object*);
static const lean_string_object l_Lean_Elab_Term_elabForIn_x27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "forInMacro'"};
static const lean_object* l_Lean_Elab_Term_elabForIn_x27___closed__0 = (const lean_object*)&l_Lean_Elab_Term_elabForIn_x27___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Term_elabForIn_x27___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Term_elabForIn_x27___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Term_elabForIn_x27___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Term_elabForIn_x27___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Term_elabForIn_x27___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Term_elabForIn_x27___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Term_elabForIn_x27___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Term_elabForIn_x27___closed__0_value),LEAN_SCALAR_PTR_LITERAL(7, 76, 157, 146, 186, 53, 21, 82)}};
static const lean_object* l_Lean_Elab_Term_elabForIn_x27___closed__1 = (const lean_object*)&l_Lean_Elab_Term_elabForIn_x27___closed__1_value;
static const lean_string_object l_Lean_Elab_Term_elabForIn_x27___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "ForIn'"};
static const lean_object* l_Lean_Elab_Term_elabForIn_x27___closed__2 = (const lean_object*)&l_Lean_Elab_Term_elabForIn_x27___closed__2_value;
static const lean_string_object l_Lean_Elab_Term_elabForIn_x27___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "forIn'"};
static const lean_object* l_Lean_Elab_Term_elabForIn_x27___closed__3 = (const lean_object*)&l_Lean_Elab_Term_elabForIn_x27___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Term_elabForIn_x27___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn_x27___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 251, 229, 162, 252, 35, 196, 120)}};
static const lean_ctor_object l_Lean_Elab_Term_elabForIn_x27___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Term_elabForIn_x27___closed__4_value_aux_0),((lean_object*)&l_Lean_Elab_Term_elabForIn_x27___closed__3_value),LEAN_SCALAR_PTR_LITERAL(10, 254, 232, 131, 195, 189, 138, 93)}};
static const lean_object* l_Lean_Elab_Term_elabForIn_x27___closed__4 = (const lean_object*)&l_Lean_Elab_Term_elabForIn_x27___closed__4_value;
static const lean_string_object l_Lean_Elab_Term_elabForIn_x27___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = "failed to construct `ForIn'` instance for collection"};
static const lean_object* l_Lean_Elab_Term_elabForIn_x27___closed__5 = (const lean_object*)&l_Lean_Elab_Term_elabForIn_x27___closed__5_value;
static lean_once_cell_t l_Lean_Elab_Term_elabForIn_x27___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Term_elabForIn_x27___closed__6;
static const lean_string_object l_Lean_Elab_Term_elabForIn_x27___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "Membership"};
static const lean_object* l_Lean_Elab_Term_elabForIn_x27___closed__7 = (const lean_object*)&l_Lean_Elab_Term_elabForIn_x27___closed__7_value;
static const lean_ctor_object l_Lean_Elab_Term_elabForIn_x27___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn_x27___closed__7_value),LEAN_SCALAR_PTR_LITERAL(205, 217, 109, 94, 255, 55, 82, 109)}};
static const lean_object* l_Lean_Elab_Term_elabForIn_x27___closed__8 = (const lean_object*)&l_Lean_Elab_Term_elabForIn_x27___closed__8_value;
static const lean_ctor_object l_Lean_Elab_Term_elabForIn_x27___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn_x27___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 251, 229, 162, 252, 35, 196, 120)}};
static const lean_object* l_Lean_Elab_Term_elabForIn_x27___closed__9 = (const lean_object*)&l_Lean_Elab_Term_elabForIn_x27___closed__9_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_elabForIn_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_elabForIn_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "elabForIn'"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__2_value),LEAN_SCALAR_PTR_LITERAL(252, 225, 247, 249, 114, 131, 135, 109)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 231, 47, 50, 253, 196, 183, 104)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(52) << 1) | 1)),((lean_object*)(((size_t)(33) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(78) << 1) | 1)),((lean_object*)(((size_t)(31) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___closed__0_value),((lean_object*)(((size_t)(33) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___closed__1_value),((lean_object*)(((size_t)(31) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(52) << 1) | 1)),((lean_object*)(((size_t)(37) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(52) << 1) | 1)),((lean_object*)(((size_t)(47) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___closed__3_value),((lean_object*)(((size_t)(37) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___closed__4_value),((lean_object*)(((size_t)(47) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateLevelMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateLevelMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "List"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo___closed__1 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_mkTree_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_mkTree_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_mkTree___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_mkTree___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_mkTree___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_mkTree___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_mkTree___closed__0_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_mkTree___closed__1 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_mkTree___closed__1_value;
static lean_once_cell_t l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_mkTree___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_mkTree___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_mkTree(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_mkTree___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_elabListLitAux_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_elabListLitAux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Term_elabListLitAux___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "nil"};
static const lean_object* l_Lean_Elab_Term_elabListLitAux___closed__0 = (const lean_object*)&l_Lean_Elab_Term_elabListLitAux___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Term_elabListLitAux___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_Lean_Elab_Term_elabListLitAux___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Term_elabListLitAux___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Term_elabListLitAux___closed__0_value),LEAN_SCALAR_PTR_LITERAL(90, 150, 134, 113, 145, 38, 173, 251)}};
static const lean_object* l_Lean_Elab_Term_elabListLitAux___closed__1 = (const lean_object*)&l_Lean_Elab_Term_elabListLitAux___closed__1_value;
static const lean_string_object l_Lean_Elab_Term_elabListLitAux___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cons"};
static const lean_object* l_Lean_Elab_Term_elabListLitAux___closed__2 = (const lean_object*)&l_Lean_Elab_Term_elabListLitAux___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Term_elabListLitAux___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_Lean_Elab_Term_elabListLitAux___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Term_elabListLitAux___closed__3_value_aux_0),((lean_object*)&l_Lean_Elab_Term_elabListLitAux___closed__2_value),LEAN_SCALAR_PTR_LITERAL(98, 170, 59, 223, 79, 132, 139, 119)}};
static const lean_object* l_Lean_Elab_Term_elabListLitAux___closed__3 = (const lean_object*)&l_Lean_Elab_Term_elabListLitAux___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_elabListLitAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_elabListLitAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux___regBuiltin_Lean_Elab_Term_elabListLitAux__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "listTreeLit"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux___regBuiltin_Lean_Elab_Term_elabListLitAux__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux___regBuiltin_Lean_Elab_Term_elabListLitAux__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux___regBuiltin_Lean_Elab_Term_elabListLitAux__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux___regBuiltin_Lean_Elab_Term_elabListLitAux__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(221, 194, 89, 43, 254, 92, 144, 135)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux___regBuiltin_Lean_Elab_Term_elabListLitAux__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux___regBuiltin_Lean_Elab_Term_elabListLitAux__1___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux___regBuiltin_Lean_Elab_Term_elabListLitAux__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "elabListLitAux"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux___regBuiltin_Lean_Elab_Term_elabListLitAux__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux___regBuiltin_Lean_Elab_Term_elabListLitAux__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux___regBuiltin_Lean_Elab_Term_elabListLitAux__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux___regBuiltin_Lean_Elab_Term_elabListLitAux__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux___regBuiltin_Lean_Elab_Term_elabListLitAux__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux___regBuiltin_Lean_Elab_Term_elabListLitAux__1___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux___regBuiltin_Lean_Elab_Term_elabListLitAux__1___closed__3_value_aux_1),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__2_value),LEAN_SCALAR_PTR_LITERAL(252, 225, 247, 249, 114, 131, 135, 109)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux___regBuiltin_Lean_Elab_Term_elabListLitAux__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux___regBuiltin_Lean_Elab_Term_elabListLitAux__1___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux___regBuiltin_Lean_Elab_Term_elabListLitAux__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(59, 133, 140, 29, 244, 240, 116, 227)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux___regBuiltin_Lean_Elab_Term_elabListLitAux__1___closed__3 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux___regBuiltin_Lean_Elab_Term_elabListLitAux__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux___regBuiltin_Lean_Elab_Term_elabListLitAux__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux___regBuiltin_Lean_Elab_Term_elabListLitAux__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_regular_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_regular_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_regular_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_regular_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_lazy_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_lazy_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_lazy_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_lazy_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_leftact_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_leftact_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_leftact_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_leftact_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_rightact_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_rightact_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_rightact_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_rightact_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_instBEqBinOpKind_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_instBEqBinOpKind_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_instBEqBinOpKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_instBEqBinOpKind_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_instBEqBinOpKind___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_instBEqBinOpKind___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_instBEqBinOpKind = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_instBEqBinOpKind___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_term_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_term_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_binop_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_binop_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_unop_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_unop_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_macroExpansion_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_macroExpansion_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf_spec__0___redArg___closed__0;
static lean_once_cell_t l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf_spec__0___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withPushMacroExpansionStack___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withPushMacroExpansionStack___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withPushMacroExpansionStack___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withPushMacroExpansionStack___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__4;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__21;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__22 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__22_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__23;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__24 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__24_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__25;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__26 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__26_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__27;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "binop"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(47, 253, 231, 222, 243, 42, 73, 191)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__1 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "binop_lazy"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__2 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__3_value_aux_0),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__3_value_aux_1),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__2_value),LEAN_SCALAR_PTR_LITERAL(35, 222, 106, 2, 24, 145, 254, 163)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__3 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__3_value;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "unop"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__4 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__5_value_aux_0),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__5_value_aux_1),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__5_value_aux_2),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__4_value),LEAN_SCALAR_PTR_LITERAL(68, 253, 109, 39, 185, 175, 169, 133)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__5 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__5_value;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "leftact"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__6 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__6_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__7_value_aux_0),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__7_value_aux_1),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__7_value_aux_2),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__6_value),LEAN_SCALAR_PTR_LITERAL(235, 190, 22, 58, 115, 190, 112, 107)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__7 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__7_value;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "rightact"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__8 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__8_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__9_value_aux_0),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__9_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__9_value_aux_1),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__9_value_aux_2),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__8_value),LEAN_SCALAR_PTR_LITERAL(147, 6, 66, 125, 81, 188, 156, 70)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__9 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__9_value;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "paren"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__10 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__10_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__11_value_aux_0),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__11_value_aux_1),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__11_value_aux_2),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__10_value),LEAN_SCALAR_PTR_LITERAL(124, 9, 161, 194, 227, 100, 20, 110)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__11 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__11_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "hygienicLParen"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__12 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__12_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__13_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__13_value_aux_0),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__13_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__13_value_aux_1),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__13_value_aux_2),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__12_value),LEAN_SCALAR_PTR_LITERAL(41, 104, 206, 51, 21, 254, 100, 101)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__13 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__13_value;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "hygieneInfo"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__14 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__14_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__14_value),LEAN_SCALAR_PTR_LITERAL(27, 64, 36, 144, 170, 151, 255, 136)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__15 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__15_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processBinOp(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processBinOp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe_spec__0_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe_spec__0_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe_spec__0_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "CoeT"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe___closed__0_value),LEAN_SCALAR_PTR_LITERAL(144, 0, 82, 253, 29, 221, 45, 84)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe___closed__1 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe_spec__0_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_isUnknown(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_isUnknown___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__2___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__2___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__2___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(13, 84, 199, 228, 250, 36, 60, 178)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__0_value_aux_0),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(153, 183, 237, 4, 181, 75, 109, 5)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__1 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__1_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__2 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__3;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "uncomparable types: "};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__4 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__5;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__6 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__6_value;
static lean_once_cell_t l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__7;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_mkBinOp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_mkBinOp___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_mkBinOp___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_mkBinOp(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_mkBinOp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_mkUnOp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_mkUnOp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0_spec__0(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0___redArg___closed__0;
static lean_once_cell_t l_Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0___redArg___closed__1;
static lean_once_cell_t l_Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__6_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__6_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__7_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__7_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__2___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__2___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__2___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__6_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__6_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__7_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHomogeneousInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHomogeneousInstance___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "added coercion: "};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__1;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " : "};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__2 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__3;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " => "};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__4 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__5;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "visiting "};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__6 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__6_value;
static lean_once_cell_t l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__7;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " =\?= "};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__8 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__8_value;
static lean_once_cell_t l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__9;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "result: "};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__1;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = ", maxType: "};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__2 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__3;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "<not-available>"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__4 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__4_value)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__5 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__6 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__6_value;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "hasUncomparable: "};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__7 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__7_value;
static lean_once_cell_t l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__8;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = ", hasUnknown: "};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__9 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__9_value;
static lean_once_cell_t l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__10;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__11 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__11_value;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__12 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__12_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr_spec__2(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_Op_elabOp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_Op_elabOp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_Op_elabBinOp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_Op_elabBinOp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Op"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "elabBinOp"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___closed__2_value_aux_1),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__2_value),LEAN_SCALAR_PTR_LITERAL(252, 225, 247, 249, 114, 131, 135, 109)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___closed__2_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(246, 133, 134, 85, 150, 239, 79, 84)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___closed__2_value_aux_3),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(254, 97, 163, 42, 200, 140, 10, 73)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(475) << 1) | 1)),((lean_object*)(((size_t)(27) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(475) << 1) | 1)),((lean_object*)(((size_t)(61) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___closed__0_value),((lean_object*)(((size_t)(27) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___closed__1_value),((lean_object*)(((size_t)(61) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(475) << 1) | 1)),((lean_object*)(((size_t)(31) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(475) << 1) | 1)),((lean_object*)(((size_t)(40) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___closed__3_value),((lean_object*)(((size_t)(31) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___closed__4_value),((lean_object*)(((size_t)(40) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_Op_elabBinOpLazy(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_Op_elabBinOpLazy___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "elabBinOpLazy"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__2_value),LEAN_SCALAR_PTR_LITERAL(252, 225, 247, 249, 114, 131, 135, 109)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy__1___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(246, 133, 134, 85, 150, 239, 79, 84)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy__1___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(44, 108, 46, 201, 207, 65, 172, 53)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(476) << 1) | 1)),((lean_object*)(((size_t)(32) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(476) << 1) | 1)),((lean_object*)(((size_t)(70) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___closed__0_value),((lean_object*)(((size_t)(32) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___closed__1_value),((lean_object*)(((size_t)(70) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(476) << 1) | 1)),((lean_object*)(((size_t)(36) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(476) << 1) | 1)),((lean_object*)(((size_t)(49) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___closed__3_value),((lean_object*)(((size_t)(36) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___closed__4_value),((lean_object*)(((size_t)(49) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_Op_elabLeftact(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_Op_elabLeftact___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "elabLeftact"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__2_value),LEAN_SCALAR_PTR_LITERAL(252, 225, 247, 249, 114, 131, 135, 109)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact__1___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(246, 133, 134, 85, 150, 239, 79, 84)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact__1___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(244, 112, 240, 137, 172, 217, 159, 78)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(477) << 1) | 1)),((lean_object*)(((size_t)(29) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(477) << 1) | 1)),((lean_object*)(((size_t)(65) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___closed__0_value),((lean_object*)(((size_t)(29) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___closed__1_value),((lean_object*)(((size_t)(65) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(477) << 1) | 1)),((lean_object*)(((size_t)(33) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(477) << 1) | 1)),((lean_object*)(((size_t)(44) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___closed__3_value),((lean_object*)(((size_t)(33) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___closed__4_value),((lean_object*)(((size_t)(44) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_Op_elabRightact(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_Op_elabRightact___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "elabRightact"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__2_value),LEAN_SCALAR_PTR_LITERAL(252, 225, 247, 249, 114, 131, 135, 109)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact__1___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(246, 133, 134, 85, 150, 239, 79, 84)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact__1___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(68, 136, 170, 17, 87, 119, 44, 244)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(478) << 1) | 1)),((lean_object*)(((size_t)(30) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(478) << 1) | 1)),((lean_object*)(((size_t)(67) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___closed__0_value),((lean_object*)(((size_t)(30) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___closed__1_value),((lean_object*)(((size_t)(67) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(478) << 1) | 1)),((lean_object*)(((size_t)(34) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(478) << 1) | 1)),((lean_object*)(((size_t)(46) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___closed__3_value),((lean_object*)(((size_t)(34) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___closed__4_value),((lean_object*)(((size_t)(46) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_Op_elabUnOp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_Op_elabUnOp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "elabUnOp"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__2_value),LEAN_SCALAR_PTR_LITERAL(252, 225, 247, 249, 114, 131, 135, 109)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp__1___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(246, 133, 134, 85, 150, 239, 79, 84)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp__1___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(10, 173, 236, 6, 246, 162, 121, 135)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(479) << 1) | 1)),((lean_object*)(((size_t)(26) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(479) << 1) | 1)),((lean_object*)(((size_t)(59) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___closed__0_value),((lean_object*)(((size_t)(26) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___closed__1_value),((lean_object*)(((size_t)(59) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(479) << 1) | 1)),((lean_object*)(((size_t)(30) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(479) << 1) | 1)),((lean_object*)(((size_t)(38) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___closed__3_value),((lean_object*)(((size_t)(30) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___closed__4_value),((lean_object*)(((size_t)(38) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__0;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__1 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__1_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__2 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__3;
static lean_once_cell_t l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__4;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_Op_elabBinRelCore___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_Op_elabBinRelCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Term_Op_elabBinRelCore___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "binrel"};
static const lean_object* l_Lean_Elab_Term_Op_elabBinRelCore___lam__1___closed__0 = (const lean_object*)&l_Lean_Elab_Term_Op_elabBinRelCore___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Term_Op_elabBinRelCore___lam__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(13, 84, 199, 228, 250, 36, 60, 178)}};
static const lean_ctor_object l_Lean_Elab_Term_Op_elabBinRelCore___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Term_Op_elabBinRelCore___lam__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Term_Op_elabBinRelCore___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(231, 199, 148, 20, 207, 217, 213, 245)}};
static const lean_object* l_Lean_Elab_Term_Op_elabBinRelCore___lam__1___closed__1 = (const lean_object*)&l_Lean_Elab_Term_Op_elabBinRelCore___lam__1___closed__1_value;
static lean_once_cell_t l_Lean_Elab_Term_Op_elabBinRelCore___lam__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Term_Op_elabBinRelCore___lam__1___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_Op_elabBinRelCore___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_Op_elabBinRelCore___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_Op_elabBinRelCore(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_Op_elabBinRelCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_Op_elabBinRel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_Op_elabBinRel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1___closed__0_value_aux_0),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1___closed__0_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1___closed__0_value_aux_1),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1___closed__0_value_aux_2),((lean_object*)&l_Lean_Elab_Term_Op_elabBinRelCore___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(81, 238, 75, 93, 70, 164, 233, 165)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "elabBinRel"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1___closed__2_value_aux_1),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__2_value),LEAN_SCALAR_PTR_LITERAL(252, 225, 247, 249, 114, 131, 135, 109)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1___closed__2_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(246, 133, 134, 85, 150, 239, 79, 84)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1___closed__2_value_aux_3),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(2, 176, 232, 149, 170, 221, 241, 244)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(561) << 1) | 1)),((lean_object*)(((size_t)(28) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(561) << 1) | 1)),((lean_object*)(((size_t)(77) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___closed__0_value),((lean_object*)(((size_t)(28) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___closed__1_value),((lean_object*)(((size_t)(77) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(561) << 1) | 1)),((lean_object*)(((size_t)(32) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(561) << 1) | 1)),((lean_object*)(((size_t)(42) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___closed__3_value),((lean_object*)(((size_t)(32) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___closed__4_value),((lean_object*)(((size_t)(42) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_Op_elabBinRelNoProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_Op_elabBinRelNoProp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "binrel_no_prop"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(90, 122, 90, 92, 171, 187, 176, 37)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "elabBinRelNoProp"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__3_value_aux_1),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__2_value),LEAN_SCALAR_PTR_LITERAL(252, 225, 247, 249, 114, 131, 135, 109)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__3_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(246, 133, 134, 85, 150, 239, 79, 84)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__3_value_aux_3),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(55, 6, 28, 236, 66, 74, 216, 19)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__3 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(563) << 1) | 1)),((lean_object*)(((size_t)(36) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(563) << 1) | 1)),((lean_object*)(((size_t)(90) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___closed__0_value),((lean_object*)(((size_t)(36) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___closed__1_value),((lean_object*)(((size_t)(90) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(563) << 1) | 1)),((lean_object*)(((size_t)(40) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(563) << 1) | 1)),((lean_object*)(((size_t)(56) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___closed__3_value),((lean_object*)(((size_t)(40) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___closed__4_value),((lean_object*)(((size_t)(56) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___boxed(lean_object*);
static const lean_string_object l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 61, .m_capacity = 61, .m_length = 60, .m_data = "invalid 'default_or_ofNonempty%', expected type is not known"};
static const lean_object* l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__0 = (const lean_object*)&l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__1;
static const lean_string_object l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "failed to synthesize '"};
static const lean_object* l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__2 = (const lean_object*)&l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__3;
static const lean_string_object l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Inhabited"};
static const lean_object* l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__4 = (const lean_object*)&l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__4_value;
static const lean_ctor_object l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__4_value),LEAN_SCALAR_PTR_LITERAL(164, 88, 86, 106, 191, 136, 33, 185)}};
static const lean_object* l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__5 = (const lean_object*)&l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__5_value;
static const lean_string_object l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "' or '"};
static const lean_object* l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__6 = (const lean_object*)&l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__6_value;
static lean_once_cell_t l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__7;
static const lean_string_object l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Nonempty"};
static const lean_object* l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__8 = (const lean_object*)&l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__8_value;
static const lean_ctor_object l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__8_value),LEAN_SCALAR_PTR_LITERAL(142, 191, 110, 220, 210, 100, 152, 183)}};
static const lean_object* l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__9 = (const lean_object*)&l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__9_value;
static const lean_string_object l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "' instance for"};
static const lean_object* l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__10 = (const lean_object*)&l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__10_value;
static lean_once_cell_t l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__11;
static const lean_string_object l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 127, .m_capacity = 127, .m_length = 126, .m_data = "\n\nIf this type is defined using the 'structure' or 'inductive' command, you can try adding a 'deriving Nonempty' clause to it."};
static const lean_object* l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__12 = (const lean_object*)&l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__12_value;
static lean_once_cell_t l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__13;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_Op_elabDefaultOrNonempty(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_Op_elabDefaultOrNonempty___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "defaultOrOfNonempty"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 19, 142, 204, 140, 85, 7, 204)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "elabDefaultOrNonempty"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__3_value_aux_1),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__2_value),LEAN_SCALAR_PTR_LITERAL(252, 225, 247, 249, 114, 131, 135, 109)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__3_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(246, 133, 134, 85, 150, 239, 79, 84)}};
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__3_value_aux_3),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(190, 13, 100, 67, 210, 117, 66, 19)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__3 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(566) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(581) << 1) | 1)),((lean_object*)(((size_t)(34) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___closed__1_value),((lean_object*)(((size_t)(34) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(566) << 1) | 1)),((lean_object*)(((size_t)(4) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(566) << 1) | 1)),((lean_object*)(((size_t)(25) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___closed__3_value),((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___closed__4_value),((lean_object*)(((size_t)(25) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___boxed(lean_object*);
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__0_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__0_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__0_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__1_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__0_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__1_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__1_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__2_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__1_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__2_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__2_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__3_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__2_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 59, 67, 7, 118, 215, 141, 75)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__3_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__3_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__4_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Extra"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__4_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__4_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__5_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__3_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__4_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(3, 15, 182, 26, 247, 33, 203, 42)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__5_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__5_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__6_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__5_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(78, 187, 205, 52, 206, 14, 129, 139)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__6_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__6_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__7_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__6_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(247, 94, 85, 34, 130, 97, 241, 93)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__7_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__7_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__8_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__7_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(249, 42, 79, 210, 151, 194, 102, 238)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__8_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__8_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__9_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__8_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__2_value),LEAN_SCALAR_PTR_LITERAL(85, 95, 84, 54, 245, 86, 126, 132)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__9_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__9_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__10_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__9_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(3, 233, 238, 46, 119, 252, 7, 141)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__10_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__10_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__11_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__11_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__11_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__12_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__10_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__11_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(98, 197, 135, 204, 22, 23, 200, 247)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__12_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__12_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__13_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__13_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__13_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__14_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__12_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__13_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(235, 92, 31, 51, 153, 79, 6, 21)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__14_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__14_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__15_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__14_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Elab_Term_elabForIn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 205, 169, 233, 33, 60, 131, 204)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__15_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__15_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__16_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__15_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(4, 175, 208, 212, 31, 237, 230, 118)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__16_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__16_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__17_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__16_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__4_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(199, 111, 29, 176, 220, 248, 251, 189)}};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__17_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__17_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__18_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__18_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__19_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__19_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__19_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__20_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__20_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__21_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__21_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__21_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__22_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__22_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__23_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__23_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1_spec__3(lean_object* v_x_8_, lean_object* v_x_9_){
_start:
{
if (!lean_is_scalar(v_x_9_))
{
lean_object* v_head_10_; lean_object* v_tail_11_; lean_object* v___x_13_; uint8_t v_isShared_14_; uint8_t v_isSharedCheck_33_; 
v_head_10_ = lean_ctor_get(v_x_9_, 0);
v_tail_11_ = lean_ctor_get(v_x_9_, 1);
v_isSharedCheck_33_ = !lean_is_exclusive(v_x_9_);
if (v_isSharedCheck_33_ == 0)
{
v___x_13_ = v_x_9_;
v_isShared_14_ = v_isSharedCheck_33_;
goto v_resetjp_12_;
}
else
{
lean_inc(v_tail_11_);
lean_inc(v_head_10_);
lean_dec(v_x_9_);
v___x_13_ = lean_box(0);
v_isShared_14_ = v_isSharedCheck_33_;
goto v_resetjp_12_;
}
v_resetjp_12_:
{
lean_object* v_before_15_; lean_object* v___x_17_; uint8_t v_isShared_18_; uint8_t v_isSharedCheck_31_; 
v_before_15_ = lean_ctor_get(v_head_10_, 0);
v_isSharedCheck_31_ = !lean_is_exclusive(v_head_10_);
if (v_isSharedCheck_31_ == 0)
{
lean_object* v_unused_32_; 
v_unused_32_ = lean_ctor_get(v_head_10_, 1);
lean_dec(v_unused_32_);
v___x_17_ = v_head_10_;
v_isShared_18_ = v_isSharedCheck_31_;
goto v_resetjp_16_;
}
else
{
lean_inc(v_before_15_);
lean_dec(v_head_10_);
v___x_17_ = lean_box(0);
v_isShared_18_ = v_isSharedCheck_31_;
goto v_resetjp_16_;
}
v_resetjp_16_:
{
lean_object* v___x_19_; lean_object* v___x_21_; 
v___x_19_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1_spec__3___closed__0));
if (v_isShared_18_ == 0)
{
lean_ctor_set_tag(v___x_17_, 8);
lean_ctor_set(v___x_17_, 1, v___x_19_);
lean_ctor_set(v___x_17_, 0, v_x_8_);
v___x_21_ = v___x_17_;
goto v_reusejp_20_;
}
else
{
lean_object* v_reuseFailAlloc_30_; 
v_reuseFailAlloc_30_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_30_, 0, v_x_8_);
lean_ctor_set(v_reuseFailAlloc_30_, 1, v___x_19_);
v___x_21_ = v_reuseFailAlloc_30_;
goto v_reusejp_20_;
}
v_reusejp_20_:
{
lean_object* v___x_22_; lean_object* v___x_24_; 
v___x_22_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1_spec__3___closed__3));
if (v_isShared_14_ == 0)
{
lean_ctor_set_tag(v___x_13_, 8);
lean_ctor_set(v___x_13_, 1, v___x_22_);
lean_ctor_set(v___x_13_, 0, v___x_21_);
v___x_24_ = v___x_13_;
goto v_reusejp_23_;
}
else
{
lean_object* v_reuseFailAlloc_29_; 
v_reuseFailAlloc_29_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_29_, 0, v___x_21_);
lean_ctor_set(v_reuseFailAlloc_29_, 1, v___x_22_);
v___x_24_ = v_reuseFailAlloc_29_;
goto v_reusejp_23_;
}
v_reusejp_23_:
{
lean_object* v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; 
v___x_25_ = l_Lean_MessageData_ofSyntax(v_before_15_);
v___x_26_ = l_Lean_indentD(v___x_25_);
v___x_27_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_27_, 0, v___x_24_);
lean_ctor_set(v___x_27_, 1, v___x_26_);
v_x_8_ = v___x_27_;
v_x_9_ = v_tail_11_;
goto _start;
}
}
}
}
}
else
{
return v_x_8_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1_spec__2(lean_object* v_opts_34_, lean_object* v_opt_35_){
_start:
{
lean_object* v_name_36_; lean_object* v_defValue_37_; lean_object* v_map_38_; lean_object* v___x_39_; 
v_name_36_ = lean_ctor_get(v_opt_35_, 0);
v_defValue_37_ = lean_ctor_get(v_opt_35_, 1);
v_map_38_ = lean_ctor_get(v_opts_34_, 0);
v___x_39_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_38_, v_name_36_);
if (!lean_is_scalar(v___x_39_))
{
lean_object* v_val_41_; 
v_val_41_ = lean_ctor_get(v___x_39_, 0);
lean_inc(v_val_41_);
lean_dec_ref_known(v___x_39_, 1);
if (lean_obj_tag(v_val_41_) == 1)
{
uint8_t v_v_42_; 
v_v_42_ = lean_ctor_get_uint8(v_val_41_, 0);
lean_dec_ref_known(v_val_41_, 0);
return v_v_42_;
}
else
{
uint8_t v___x_43_; 
lean_dec(v_val_41_);
v___x_43_ = lean_unbox(v_defValue_37_);
return v___x_43_;
}
}
else
{
uint8_t v___x_40_; 
v___x_40_ = lean_unbox(v_defValue_37_);
return v___x_40_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1_spec__2___boxed(lean_object* v_opts_44_, lean_object* v_opt_45_){
_start:
{
uint8_t v_res_46_; lean_object* v_r_47_; 
v_res_46_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1_spec__2(v_opts_44_, v_opt_45_);
lean_dec_ref(v_opt_45_);
lean_dec_ref(v_opts_44_);
v_r_47_ = lean_box(v_res_46_);
return v_r_47_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1___redArg(lean_object* v_msgData_53_, lean_object* v_macroStack_54_, lean_object* v___y_55_){
_start:
{
lean_object* v___x_57_; lean_object* v___x_58_; uint8_t v___x_59_; 
v___x_57_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_55_);
v___x_58_ = l_Lean_Elab_pp_macroStack;
v___x_59_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1_spec__2(v___x_57_, v___x_58_);
lean_dec_ref(v___x_57_);
if (v___x_59_ == 0)
{
uint8_t v_tag_60_; 
lean_dec(v_macroStack_54_);
v_tag_60_ = 0;
struct lean_results_1 _res = {v_msgData_53_, v_tag_60_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_54_))
{
lean_object* v_head_62_; lean_object* v_after_63_; lean_object* v___x_65_; uint8_t v_isShared_66_; uint8_t v_isSharedCheck_78_; 
v_head_62_ = lean_ctor_get(v_macroStack_54_, 0);
lean_inc(v_head_62_);
v_after_63_ = lean_ctor_get(v_head_62_, 1);
v_isSharedCheck_78_ = !lean_is_exclusive(v_head_62_);
if (v_isSharedCheck_78_ == 0)
{
lean_object* v_unused_79_; 
v_unused_79_ = lean_ctor_get(v_head_62_, 0);
lean_dec(v_unused_79_);
v___x_65_ = v_head_62_;
v_isShared_66_ = v_isSharedCheck_78_;
goto v_resetjp_64_;
}
else
{
lean_inc(v_after_63_);
lean_dec(v_head_62_);
v___x_65_ = lean_box(0);
v_isShared_66_ = v_isSharedCheck_78_;
goto v_resetjp_64_;
}
v_resetjp_64_:
{
lean_object* v___x_67_; lean_object* v___x_69_; 
v___x_67_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1_spec__3___closed__0));
if (v_isShared_66_ == 0)
{
lean_ctor_set_tag(v___x_65_, 8);
lean_ctor_set(v___x_65_, 1, v___x_67_);
lean_ctor_set(v___x_65_, 0, v_msgData_53_);
v___x_69_ = v___x_65_;
goto v_reusejp_68_;
}
else
{
lean_object* v_reuseFailAlloc_77_; 
v_reuseFailAlloc_77_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_77_, 0, v_msgData_53_);
lean_ctor_set(v_reuseFailAlloc_77_, 1, v___x_67_);
v___x_69_ = v_reuseFailAlloc_77_;
goto v_reusejp_68_;
}
v_reusejp_68_:
{
lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v_msgData_74_; lean_object* v___x_75_; uint8_t v_tag_76_; 
v___x_70_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1___redArg___closed__2));
v___x_71_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_71_, 0, v___x_69_);
lean_ctor_set(v___x_71_, 1, v___x_70_);
v___x_72_ = l_Lean_MessageData_ofSyntax(v_after_63_);
v___x_73_ = l_Lean_indentD(v___x_72_);
v_msgData_74_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_74_, 0, v___x_71_);
lean_ctor_set(v_msgData_74_, 1, v___x_73_);
v___x_75_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1_spec__3(v_msgData_74_, v_macroStack_54_);
v_tag_76_ = 0;
struct lean_results_1 _res = {v___x_75_, v_tag_76_};
return _res;
}
}
}
else
{
uint8_t v_tag_61_; 
v_tag_61_ = 0;
struct lean_results_1 _res = {v_msgData_53_, v_tag_61_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1___redArg___boxed(lean_object* v_msgData_80_, lean_object* v_macroStack_81_, lean_object* v___y_82_, lean_object* v___y_83_){
_start:
{
lean_object* v_res_84_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1___redArg(v_msgData_80_, v_macroStack_81_, v___y_82_);
v_res_84_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_84_, 0, _res.v0);
}
lean_dec_ref(v___y_82_);
return v_res_84_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__0(lean_object* v_msgData_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_){
_start:
{
lean_object* v___x_91_; lean_object* v_env_92_; uint8_t v___x_93_; lean_object* v_env_94_; lean_object* v___x_95_; lean_object* v_toCold_96_; lean_object* v_mctx_97_; lean_object* v_lctx_98_; lean_object* v_options_99_; lean_object* v___x_100_; lean_object* v___x_101_; uint8_t v_tag_102_; 
v___x_91_ = lean_st_ref_get(v___y_89_);
v_env_92_ = lean_ctor_get(v___x_91_, 0);
lean_inc_ref(v_env_92_);
lean_dec(v___x_91_);
v___x_93_ = 0;
v_env_94_ = l_Lean_Environment_setRecordingDeps(v_env_92_, v___x_93_);
v___x_95_ = lean_st_ref_get(v___y_87_);
v_toCold_96_ = lean_ctor_get(v___y_88_, 0);
v_mctx_97_ = lean_ctor_get(v___x_95_, 0);
lean_inc_ref(v_mctx_97_);
lean_dec(v___x_95_);
v_lctx_98_ = lean_ctor_get(v___y_86_, 2);
v_options_99_ = lean_ctor_get(v_toCold_96_, 2);
lean_inc_ref(v_options_99_);
lean_inc_ref(v_lctx_98_);
v___x_100_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_100_, 0, v_env_94_);
lean_ctor_set(v___x_100_, 1, v_mctx_97_);
lean_ctor_set(v___x_100_, 2, v_lctx_98_);
lean_ctor_set(v___x_100_, 3, v_options_99_);
v___x_101_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_101_, 0, v___x_100_);
lean_ctor_set(v___x_101_, 1, v_msgData_85_);
v_tag_102_ = 0;
struct lean_results_1 _res = {v___x_101_, v_tag_102_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__0___boxed(lean_object* v_msgData_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_){
_start:
{
lean_object* v_res_109_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__0(v_msgData_103_, v___y_104_, v___y_105_, v___y_106_, v___y_107_);
v_res_109_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_109_, 0, _res.v0);
}
lean_dec(v___y_107_);
lean_dec_ref(v___y_106_);
lean_dec(v___y_105_);
lean_dec_ref(v___y_104_);
return v_res_109_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0___redArg(lean_object* v_msg_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_, lean_object* v___y_116_){
_start:
{
lean_object* v_ref_118_; lean_object* v_macroStack_119_; lean_object* v___x_120_; lean_object* v___y_121_; uint8_t v___y_122_; lean_object* v___y_123_; uint8_t v___y_124_; lean_object* v___x_125_; uint8_t v_tag_126_; 
v_ref_118_ = lean_ctor_get(v___y_115_, 2);
v_macroStack_119_ = lean_ctor_get(v___y_111_, 1);
v___x_120_ = l_Lean_Elab_getBetterRef(v_ref_118_, v_macroStack_119_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__0(v_msg_110_, v___y_113_, v___y_114_, v___y_115_, v___y_116_);
v___y_121_ = _res.v0;
v___y_122_ = _res.v1;
}
lean_inc(v_macroStack_119_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1___redArg(v___y_121_, v_macroStack_119_, v___y_115_);
v___y_123_ = _res.v0;
v___y_124_ = _res.v1;
}
v___x_125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_125_, 0, v___x_120_);
lean_ctor_set(v___x_125_, 1, v___y_123_);
v_tag_126_ = 1;
struct lean_results_1 _res = {v___x_125_, v_tag_126_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0___redArg___boxed(lean_object* v_msg_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_){
_start:
{
lean_object* v_res_135_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0___redArg(v_msg_127_, v___y_128_, v___y_129_, v___y_130_, v___y_131_, v___y_132_, v___y_133_);
v_res_135_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_135_, 0, _res.v0);
}
lean_dec(v___y_133_);
lean_dec_ref(v___y_132_);
lean_dec(v___y_131_);
lean_dec_ref(v___y_130_);
lean_dec(v___y_129_);
lean_dec_ref(v___y_128_);
return v_res_135_;
}
}
static lean_object* _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn___closed__1(void){
_start:
{
lean_object* v___x_137_; lean_object* v___x_138_; 
v___x_137_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn___closed__0));
v___x_138_ = l_Lean_stringToMessageData(v___x_137_);
return v___x_138_;
}
}
static lean_object* _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn___closed__3(void){
_start:
{
lean_object* v___x_140_; lean_object* v___x_141_; 
v___x_140_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn___closed__2));
v___x_141_ = l_Lean_stringToMessageData(v___x_140_);
return v___x_141_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn(lean_object* v_expectedType_x3f_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_, lean_object* v_a_146_, lean_object* v_a_147_, lean_object* v_a_148_){
_start:
{
if (!lean_is_scalar(v_expectedType_x3f_142_))
{
lean_object* v_val_153_; lean_object* v___y_154_; uint8_t v___y_155_; 
v_val_153_ = lean_ctor_get(v_expectedType_x3f_142_, 0);
lean_inc_n(v_val_153_, 2);
lean_dec_ref_known(v_expectedType_x3f_142_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_isTypeApp_x3f(v_val_153_, v_a_145_, v_a_146_, v_a_147_, v_a_148_);
v___y_154_ = _res.v0;
v___y_155_ = _res.v1;
}
if (v___y_155_ == 0)
{
if (!lean_is_scalar(v___y_154_))
{
lean_object* v_val_161_; lean_object* v_fst_162_; uint8_t v_tag_163_; 
lean_dec(v_val_153_);
v_val_161_ = lean_ctor_get(v___y_154_, 0);
lean_inc(v_val_161_);
lean_dec_ref_known(v___y_154_, 1);
v_fst_162_ = lean_ctor_get(v_val_161_, 0);
lean_inc(v_fst_162_);
lean_dec(v_val_161_);
v_tag_163_ = 0;
struct lean_results_1 _res = {v_fst_162_, v_tag_163_};
return _res;
}
else
{
lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; 
v___x_156_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn___closed__3, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn___closed__3_once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn___closed__3);
v___x_157_ = l_Lean_indentExpr(v_val_153_);
v___x_158_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_158_, 0, v___x_156_);
lean_ctor_set(v___x_158_, 1, v___x_157_);
return l_Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0___redArg(v___x_158_, v_a_143_, v_a_144_, v_a_145_, v_a_146_, v_a_147_, v_a_148_);
}
}
else
{
uint8_t v_tag_164_; 
lean_dec(v_val_153_);
v_tag_164_ = 1;
struct lean_results_1 _res = {v___y_154_, v_tag_164_};
return _res;
}
}
else
{
lean_object* v___x_150_; 
v___x_150_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn___closed__1, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn___closed__1_once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn___closed__1);
return l_Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0___redArg(v___x_150_, v_a_143_, v_a_144_, v_a_145_, v_a_146_, v_a_147_, v_a_148_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn___boxed(lean_object* v_expectedType_x3f_165_, lean_object* v_a_166_, lean_object* v_a_167_, lean_object* v_a_168_, lean_object* v_a_169_, lean_object* v_a_170_, lean_object* v_a_171_, lean_object* v_a_172_){
_start:
{
lean_object* v_res_173_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn(v_expectedType_x3f_165_, v_a_166_, v_a_167_, v_a_168_, v_a_169_, v_a_170_, v_a_171_);
v_res_173_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_173_, 0, _res.v0);
}
lean_dec(v_a_171_);
lean_dec_ref(v_a_170_);
lean_dec(v_a_169_);
lean_dec_ref(v_a_168_);
lean_dec(v_a_167_);
lean_dec_ref(v_a_166_);
return v_res_173_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0(lean_object* v_00_u03b1_174_, lean_object* v_msg_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0___redArg(v_msg_175_, v___y_176_, v___y_177_, v___y_178_, v___y_179_, v___y_180_, v___y_181_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0___boxed(lean_object* v_00_u03b1_185_, lean_object* v_msg_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_){
_start:
{
lean_object* v_res_194_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0(v_00_u03b1_185_, v_msg_186_, v___y_187_, v___y_188_, v___y_189_, v___y_190_, v___y_191_, v___y_192_);
v_res_194_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_194_, 0, _res.v0);
}
lean_dec(v___y_192_);
lean_dec_ref(v___y_191_);
lean_dec(v___y_190_);
lean_dec_ref(v___y_189_);
lean_dec(v___y_188_);
lean_dec_ref(v___y_187_);
return v_res_194_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1(lean_object* v_msgData_195_, lean_object* v_macroStack_196_, lean_object* v___y_197_, lean_object* v___y_198_, lean_object* v___y_199_, lean_object* v___y_200_, lean_object* v___y_201_, lean_object* v___y_202_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1___redArg(v_msgData_195_, v_macroStack_196_, v___y_201_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1___boxed(lean_object* v_msgData_206_, lean_object* v_macroStack_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_){
_start:
{
lean_object* v_res_215_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__1(v_msgData_206_, v_macroStack_207_, v___y_208_, v___y_209_, v___y_210_, v___y_211_, v___y_212_, v___y_213_);
v_res_215_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_215_, 0, _res.v0);
}
lean_dec(v___y_213_);
lean_dec_ref(v___y_212_);
lean_dec(v___y_211_);
lean_dec_ref(v___y_210_);
lean_dec(v___y_209_);
lean_dec_ref(v___y_208_);
return v_res_215_;
}
}
static lean_object* _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_throwForInFailure___closed__1(void){
_start:
{
lean_object* v___x_217_; lean_object* v___x_218_; 
v___x_217_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_throwForInFailure___closed__0));
v___x_218_ = l_Lean_stringToMessageData(v___x_217_);
return v___x_218_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_throwForInFailure(lean_object* v_forInInstance_219_, lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_, lean_object* v_a_223_, lean_object* v_a_224_, lean_object* v_a_225_){
_start:
{
lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; 
v___x_227_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_throwForInFailure___closed__1, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_throwForInFailure___closed__1_once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_throwForInFailure___closed__1);
v___x_228_ = l_Lean_indentExpr(v_forInInstance_219_);
v___x_229_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_229_, 0, v___x_227_);
lean_ctor_set(v___x_229_, 1, v___x_228_);
return l_Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0___redArg(v___x_229_, v_a_220_, v_a_221_, v_a_222_, v_a_223_, v_a_224_, v_a_225_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_throwForInFailure___boxed(lean_object* v_forInInstance_232_, lean_object* v_a_233_, lean_object* v_a_234_, lean_object* v_a_235_, lean_object* v_a_236_, lean_object* v_a_237_, lean_object* v_a_238_, lean_object* v_a_239_){
_start:
{
lean_object* v_res_240_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_throwForInFailure(v_forInInstance_232_, v_a_233_, v_a_234_, v_a_235_, v_a_236_, v_a_237_, v_a_238_);
v_res_240_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_240_, 0, _res.v0);
}
lean_dec(v_a_238_);
lean_dec_ref(v_a_237_);
lean_dec(v_a_236_);
lean_dec_ref(v_a_235_);
lean_dec(v_a_234_);
lean_dec_ref(v_a_233_);
return v_res_240_;
}
}
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_elabForIn_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; 
v___x_241_ = lean_box(0);
v___x_242_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_243_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_243_, 0, v___x_242_);
lean_ctor_set(v___x_243_, 1, v___x_241_);
return v___x_243_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_elabForIn_spec__0___redArg(){
_start:
{
lean_object* v___x_245_; uint8_t v_tag_246_; 
v___x_245_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_elabForIn_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_elabForIn_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_elabForIn_spec__0___redArg___closed__0);
v_tag_246_ = 1;
struct lean_results_1 _res = {v___x_245_, v_tag_246_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_elabForIn_spec__0___redArg___boxed(lean_object* v___y_247_){
_start:
{
lean_object* v_res_248_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_elabForIn_spec__0___redArg();
v_res_248_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_248_, 0, _res.v0);
}
return v_res_248_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_elabForIn_spec__0(lean_object* v_00_u03b1_249_, lean_object* v___y_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_elabForIn_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_elabForIn_spec__0___boxed(lean_object* v_00_u03b1_259_, lean_object* v___y_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_){
_start:
{
lean_object* v_res_267_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_elabForIn_spec__0(v_00_u03b1_259_, v___y_260_, v___y_261_, v___y_262_, v___y_263_, v___y_264_, v___y_265_);
v_res_267_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_267_, 0, _res.v0);
}
lean_dec(v___y_265_);
lean_dec_ref(v___y_264_);
lean_dec(v___y_263_);
lean_dec_ref(v___y_262_);
lean_dec(v___y_261_);
lean_dec_ref(v___y_260_);
return v_res_267_;
}
}
static lean_object* _init_l_Lean_Elab_Term_elabForIn___closed__16(void){
_start:
{
lean_object* v___x_294_; lean_object* v___x_295_; 
v___x_294_ = ((lean_object*)(l_Lean_Elab_Term_elabForIn___closed__15));
v___x_295_ = l_Lean_stringToMessageData(v___x_294_);
return v___x_295_;
}
}
static lean_object* _init_l_Lean_Elab_Term_elabForIn___closed__18(void){
_start:
{
lean_object* v___x_297_; lean_object* v___x_298_; 
v___x_297_ = ((lean_object*)(l_Lean_Elab_Term_elabForIn___closed__17));
v___x_298_ = l_Lean_stringToMessageData(v___x_297_);
return v___x_298_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_elabForIn(lean_object* v_stx_299_, lean_object* v_expectedType_x3f_300_, lean_object* v_a_301_, lean_object* v_a_302_, lean_object* v_a_303_, lean_object* v_a_304_, lean_object* v_a_305_, lean_object* v_a_306_){
_start:
{
lean_object* v___x_308_; uint8_t v___x_309_; 
v___x_308_ = ((lean_object*)(l_Lean_Elab_Term_elabForIn___closed__4));
lean_inc(v_stx_299_);
v___x_309_ = l_Lean_Syntax_isOfKind(v_stx_299_, v___x_308_);
if (v___x_309_ == 0)
{
lean_dec(v_expectedType_x3f_300_);
lean_dec(v_stx_299_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_elabForIn_spec__0___redArg();
}
else
{
lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___y_319_; uint8_t v___y_320_; 
v___x_312_ = lean_unsigned_to_nat(0u);
v___x_313_ = lean_unsigned_to_nat(1u);
v___x_314_ = l_Lean_Syntax_getArg(v_stx_299_, v___x_313_);
v___x_315_ = lean_unsigned_to_nat(2u);
v___x_316_ = l_Lean_Syntax_getArg(v_stx_299_, v___x_315_);
v___x_317_ = lean_unsigned_to_nat(3u);
v___x_318_ = l_Lean_Syntax_getArg(v_stx_299_, v___x_317_);
lean_dec(v_stx_299_);
lean_inc(v_expectedType_x3f_300_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_tryPostponeIfNoneOrMVar(v_expectedType_x3f_300_, v_a_301_, v_a_302_, v_a_303_, v_a_304_, v_a_305_, v_a_306_);
v___y_319_ = _res.v0;
v___y_320_ = _res.v1;
}
if (v___y_320_ == 0)
{
lean_object* v___x_321_; lean_object* v___y_322_; uint8_t v___y_323_; 
lean_dec(v___y_319_);
v___x_321_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_Term_elabTerm(v___x_314_, v___x_321_, v___x_309_, v___x_309_, v_a_301_, v_a_302_, v_a_303_, v_a_304_, v_a_305_, v_a_306_);
v___y_322_ = _res.v0;
v___y_323_ = _res.v1;
}
if (v___y_323_ == 0)
{
lean_object* v___y_324_; uint8_t v___y_325_; 
lean_inc(v_expectedType_x3f_300_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn(v_expectedType_x3f_300_, v_a_301_, v_a_302_, v_a_303_, v_a_304_, v_a_305_, v_a_306_);
v___y_324_ = _res.v0;
v___y_325_ = _res.v1;
}
if (v___y_325_ == 0)
{
lean_object* v___x_326_; 
lean_inc(v___y_322_);
v___x_326_ = lean_infer_type(v___y_322_, v_a_303_, v_a_304_, v_a_305_, v_a_306_);
if (lean_ptr_tag(v___x_326_) == 0)
{
lean_object* v_a_327_; lean_object* v___x_329_; uint8_t v_isShared_330_; uint8_t v_isSharedCheck_410_; 
v_a_327_ = lean_ctor_get(v___x_326_, 0);
v_isSharedCheck_410_ = !lean_is_exclusive(v___x_326_);
if (v_isSharedCheck_410_ == 0)
{
v___x_329_ = v___x_326_;
v_isShared_330_ = v_isSharedCheck_410_;
goto v_resetjp_328_;
}
else
{
lean_inc(v_a_327_);
lean_dec(v___x_326_);
v___x_329_ = lean_box(0);
v_isShared_330_ = v_isSharedCheck_410_;
goto v_resetjp_328_;
}
v_resetjp_328_:
{
lean_object* v___y_331_; uint8_t v___y_332_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshLevelMVar(v_a_303_, v_a_304_, v_a_305_, v_a_306_);
v___y_331_ = _res.v0;
v___y_332_ = _res.v1;
}
if (v___y_332_ == 0)
{
lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_336_; 
v___x_333_ = l_Lean_Level_succ___override(v___y_331_);
v___x_334_ = l_Lean_mkSort(v___x_333_);
if (v_isShared_330_ == 0)
{
lean_ctor_set_tag(v___x_329_, 1);
lean_ctor_set(v___x_329_, 0, v___x_334_);
v___x_336_ = v___x_329_;
goto v_reusejp_335_;
}
else
{
lean_object* v_reuseFailAlloc_408_; 
v_reuseFailAlloc_408_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_408_, 0, v___x_334_);
v___x_336_ = v_reuseFailAlloc_408_;
goto v_reusejp_335_;
}
v_reusejp_335_:
{
uint8_t v___x_337_; lean_object* v___x_338_; lean_object* v___y_339_; uint8_t v___y_340_; 
v___x_337_ = 0;
v___x_338_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_336_, v___x_337_, v___x_338_, v_a_303_, v_a_304_, v_a_305_, v_a_306_);
v___y_339_ = _res.v0;
v___y_340_ = _res.v1;
}
if (v___y_340_ == 0)
{
lean_object* v_a_342_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___y_392_; uint8_t v___y_393_; 
v___x_387_ = ((lean_object*)(l_Lean_Elab_Term_elabForIn___closed__14));
v___x_388_ = lean_mk_empty_array_with_capacity(v___x_317_);
lean_inc(v___y_324_);
v___x_389_ = lean_array_push(v___x_388_, v___y_324_);
lean_inc(v_a_327_);
v___x_390_ = lean_array_push(v___x_389_, v_a_327_);
lean_inc(v___y_339_);
v___x_391_ = lean_array_push(v___x_390_, v___y_339_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v___x_387_, v___x_391_, v_a_303_, v_a_304_, v_a_305_, v_a_306_);
v___y_392_ = _res.v0;
v___y_393_ = _res.v1;
}
if (v___y_393_ == 0)
{
lean_dec(v_a_327_);
v_a_342_ = v___y_392_;
goto v___jp_341_;
}
else
{
uint8_t v___x_394_; 
lean_dec(v___y_339_);
lean_dec(v___y_322_);
lean_dec(v___x_318_);
lean_dec(v___x_316_);
lean_dec(v_expectedType_x3f_300_);
v___x_394_ = l_Lean_Exception_isInterrupt(v___y_392_);
if (v___x_394_ == 0)
{
uint8_t v___x_395_; 
lean_inc(v___y_392_);
v___x_395_ = l_Lean_Exception_isRuntime(v___y_392_);
if (v___x_395_ == 0)
{
lean_object* v___y_396_; uint8_t v___y_397_; 
lean_dec(v___y_392_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_tryPostpone(v_a_301_, v_a_302_, v_a_303_, v_a_304_, v_a_305_, v_a_306_);
v___y_396_ = _res.v0;
v___y_397_ = _res.v1;
}
if (v___y_397_ == 0)
{
lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; 
lean_dec(v___y_396_);
v___x_398_ = lean_obj_once(&l_Lean_Elab_Term_elabForIn___closed__16, &l_Lean_Elab_Term_elabForIn___closed__16_once, _init_l_Lean_Elab_Term_elabForIn___closed__16);
v___x_399_ = l_Lean_indentExpr(v_a_327_);
v___x_400_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_400_, 0, v___x_398_);
lean_ctor_set(v___x_400_, 1, v___x_399_);
v___x_401_ = lean_obj_once(&l_Lean_Elab_Term_elabForIn___closed__18, &l_Lean_Elab_Term_elabForIn___closed__18_once, _init_l_Lean_Elab_Term_elabForIn___closed__18);
v___x_402_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_402_, 0, v___x_400_);
lean_ctor_set(v___x_402_, 1, v___x_401_);
v___x_403_ = l_Lean_indentExpr(v___y_324_);
v___x_404_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_404_, 0, v___x_402_);
lean_ctor_set(v___x_404_, 1, v___x_403_);
return l_Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0___redArg(v___x_404_, v_a_301_, v_a_302_, v_a_303_, v_a_304_, v_a_305_, v_a_306_);
}
else
{
uint8_t v_tag_407_; 
lean_dec(v_a_327_);
lean_dec(v___y_324_);
v_tag_407_ = 1;
struct lean_results_1 _res = {v___y_396_, v_tag_407_};
return _res;
}
}
else
{
lean_dec(v_a_327_);
lean_dec(v___y_324_);
struct lean_results_1 _res = {v___y_392_, v___y_393_};
return _res;
}
}
else
{
lean_dec(v_a_327_);
lean_dec(v___y_324_);
struct lean_results_1 _res = {v___y_392_, v___y_393_};
return _res;
}
}
v___jp_341_:
{
lean_object* v___y_343_; uint8_t v___y_344_; 
lean_inc_ref(v_a_342_);
{
struct lean_results_1 _res = l_Lean_Meta_trySynthInstance(v_a_342_, v___x_321_, v_a_303_, v_a_304_, v_a_305_, v_a_306_);
v___y_343_ = _res.v0;
v___y_344_ = _res.v1;
}
if (v___y_344_ == 0)
{
if (!lean_is_scalar(v___y_343_))
{
lean_object* v_a_347_; lean_object* v___x_349_; uint8_t v_isShared_350_; uint8_t v_isSharedCheck_380_; 
lean_dec_ref(v_a_342_);
v_a_347_ = lean_ctor_get(v___y_343_, 0);
v_isSharedCheck_380_ = !lean_is_exclusive(v___y_343_);
if (v_isSharedCheck_380_ == 0)
{
v___x_349_ = v___y_343_;
v_isShared_350_ = v_isSharedCheck_380_;
goto v_resetjp_348_;
}
else
{
lean_inc(v_a_347_);
lean_dec(v___y_343_);
v___x_349_ = lean_box(0);
v_isShared_350_ = v_isSharedCheck_380_;
goto v_resetjp_348_;
}
v_resetjp_348_:
{
lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___y_353_; uint8_t v___y_354_; 
v___x_351_ = ((lean_object*)(l_Lean_Elab_Term_elabForIn___closed__7));
v___x_352_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_Term_mkConst(v___x_351_, v___x_352_, v_a_301_, v_a_302_, v_a_303_, v_a_304_, v_a_305_, v_a_306_);
v___y_353_ = _res.v0;
v___y_354_ = _res.v1;
}
if (v___y_354_ == 0)
{
lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_358_; 
v___x_355_ = lean_box(0);
v___x_356_ = ((lean_object*)(l_Lean_Elab_Term_elabForIn___closed__9));
if (v_isShared_350_ == 0)
{
lean_ctor_set(v___x_349_, 0, v___y_324_);
v___x_358_ = v___x_349_;
goto v_reusejp_357_;
}
else
{
lean_object* v_reuseFailAlloc_379_; 
v_reuseFailAlloc_379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_379_, 0, v___y_324_);
v___x_358_ = v_reuseFailAlloc_379_;
goto v_reusejp_357_;
}
v_reusejp_357_:
{
lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; uint8_t v___x_376_; 
v___x_359_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_359_, 0, v___x_355_);
lean_ctor_set(v___x_359_, 1, v___x_356_);
lean_ctor_set(v___x_359_, 2, v___x_358_);
lean_ctor_set(v___x_359_, 3, v___x_312_);
v___x_360_ = ((lean_object*)(l_Lean_Elab_Term_elabForIn___closed__11));
v___x_361_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_361_, 0, v___y_339_);
v___x_362_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_362_, 0, v___x_355_);
lean_ctor_set(v___x_362_, 1, v___x_360_);
lean_ctor_set(v___x_362_, 2, v___x_361_);
lean_ctor_set(v___x_362_, 3, v___x_312_);
v___x_363_ = ((lean_object*)(l_Lean_Elab_Term_elabForIn___closed__13));
v___x_364_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_364_, 0, v_a_347_);
v___x_365_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_365_, 0, v___x_355_);
lean_ctor_set(v___x_365_, 1, v___x_363_);
lean_ctor_set(v___x_365_, 2, v___x_364_);
lean_ctor_set(v___x_365_, 3, v___x_312_);
v___x_366_ = lean_mk_empty_array_with_capacity(v___x_317_);
lean_inc_ref(v___x_366_);
v___x_367_ = lean_array_push(v___x_366_, v___x_359_);
v___x_368_ = lean_array_push(v___x_367_, v___x_362_);
v___x_369_ = lean_array_push(v___x_368_, v___x_365_);
v___x_370_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_370_, 0, v___y_322_);
v___x_371_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_371_, 0, v___x_316_);
v___x_372_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_372_, 0, v___x_318_);
v___x_373_ = lean_array_push(v___x_366_, v___x_370_);
v___x_374_ = lean_array_push(v___x_373_, v___x_371_);
v___x_375_ = lean_array_push(v___x_374_, v___x_372_);
v___x_376_ = 0;
return l_Lean_Elab_Term_elabAppArgs(v___y_353_, v___x_369_, v___x_375_, v_expectedType_x3f_300_, v___x_376_, v___x_376_, v___x_376_, v_a_301_, v_a_302_, v_a_303_, v_a_304_, v_a_305_, v_a_306_);
}
}
else
{
lean_del_object(v___x_349_);
lean_dec(v_a_347_);
lean_dec(v___y_339_);
lean_dec(v___y_324_);
lean_dec(v___y_322_);
lean_dec(v___x_318_);
lean_dec(v___x_316_);
lean_dec(v_expectedType_x3f_300_);
struct lean_results_1 _res = {v___y_353_, v___y_354_};
return _res;
}
}
}
else
switch(lean_unbox(v___y_343_))
{
case 0:
{
lean_dec(v___y_339_);
lean_dec(v___y_324_);
lean_dec(v___y_322_);
lean_dec(v___x_318_);
lean_dec(v___x_316_);
lean_dec(v_expectedType_x3f_300_);
return l___private_Lean_Elab_Extra_0__Lean_Elab_Term_throwForInFailure(v_a_342_, v_a_301_, v_a_302_, v_a_303_, v_a_304_, v_a_305_, v_a_306_);
}
case 2:
{
lean_object* v___y_381_; uint8_t v___y_382_; 
lean_dec(v___y_339_);
lean_dec(v___y_324_);
lean_dec(v___y_322_);
lean_dec(v___x_318_);
lean_dec(v___x_316_);
lean_dec(v_expectedType_x3f_300_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_tryPostpone(v_a_301_, v_a_302_, v_a_303_, v_a_304_, v_a_305_, v_a_306_);
v___y_381_ = _res.v0;
v___y_382_ = _res.v1;
}
if (v___y_382_ == 0)
{
lean_dec(v___y_381_);
return l___private_Lean_Elab_Extra_0__Lean_Elab_Term_throwForInFailure(v_a_342_, v_a_301_, v_a_302_, v_a_303_, v_a_304_, v_a_305_, v_a_306_);
}
else
{
uint8_t v_tag_385_; 
lean_dec_ref(v_a_342_);
v_tag_385_ = 1;
struct lean_results_1 _res = {v___y_381_, v_tag_385_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_386_; 
lean_dec_ref(v_a_342_);
lean_dec(v___y_339_);
lean_dec(v___y_324_);
lean_dec(v___y_322_);
lean_dec(v___x_318_);
lean_dec(v___x_316_);
lean_dec(v_expectedType_x3f_300_);
v_tag_386_ = 1;
struct lean_results_1 _res = {v___y_343_, v_tag_386_};
return _res;
}
}
}
else
{
lean_dec(v_a_327_);
lean_dec(v___y_324_);
lean_dec(v___y_322_);
lean_dec(v___x_318_);
lean_dec(v___x_316_);
lean_dec(v_expectedType_x3f_300_);
struct lean_results_1 _res = {v___y_339_, v___y_340_};
return _res;
}
}
}
else
{
uint8_t v_tag_409_; 
lean_del_object(v___x_329_);
lean_dec(v_a_327_);
lean_dec(v___y_324_);
lean_dec(v___y_322_);
lean_dec(v___x_318_);
lean_dec(v___x_316_);
lean_dec(v_expectedType_x3f_300_);
v_tag_409_ = 1;
struct lean_results_1 _res = {v___y_331_, v_tag_409_};
return _res;
}
}
}
else
{
lean_dec(v___y_324_);
lean_dec(v___y_322_);
lean_dec(v___x_318_);
lean_dec(v___x_316_);
lean_dec(v_expectedType_x3f_300_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_326_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_326_);
lean_dec_ref(v___x_326_);
return _res;
}
}
else
{
lean_dec(v___y_322_);
lean_dec(v___x_318_);
lean_dec(v___x_316_);
lean_dec(v_expectedType_x3f_300_);
struct lean_results_1 _res = {v___y_324_, v___y_325_};
return _res;
}
}
else
{
lean_dec(v___x_318_);
lean_dec(v___x_316_);
lean_dec(v_expectedType_x3f_300_);
struct lean_results_1 _res = {v___y_322_, v___y_323_};
return _res;
}
}
else
{
uint8_t v_tag_411_; 
lean_dec(v___x_318_);
lean_dec(v___x_316_);
lean_dec(v___x_314_);
lean_dec(v_expectedType_x3f_300_);
v_tag_411_ = 1;
struct lean_results_1 _res = {v___y_319_, v_tag_411_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_elabForIn___boxed(lean_object* v_stx_412_, lean_object* v_expectedType_x3f_413_, lean_object* v_a_414_, lean_object* v_a_415_, lean_object* v_a_416_, lean_object* v_a_417_, lean_object* v_a_418_, lean_object* v_a_419_, lean_object* v_a_420_){
_start:
{
lean_object* v_res_421_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_elabForIn(v_stx_412_, v_expectedType_x3f_413_, v_a_414_, v_a_415_, v_a_416_, v_a_417_, v_a_418_, v_a_419_);
v_res_421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_421_, 0, _res.v0);
}
lean_dec(v_a_419_);
lean_dec_ref(v_a_418_);
lean_dec(v_a_417_);
lean_dec_ref(v_a_416_);
lean_dec(v_a_415_);
lean_dec_ref(v_a_414_);
return v_res_421_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1(){
_start:
{
lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; 
v___x_430_ = l_Lean_Elab_Term_termElabAttribute;
v___x_431_ = ((lean_object*)(l_Lean_Elab_Term_elabForIn___closed__4));
v___x_432_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__2));
v___x_433_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_elabForIn___boxed), 9, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_430_, v___x_431_, v___x_432_, v___x_433_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___boxed(lean_object* v_a_436_){
_start:
{
lean_object* v_res_437_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1();
v_res_437_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_437_, 0, _res.v0);
}
return v_res_437_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3(){
_start:
{
lean_object* v___x_464_; lean_object* v___x_465_; 
v___x_464_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___closed__2));
v___x_465_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_464_, v___x_465_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___boxed(lean_object* v_a_468_){
_start:
{
lean_object* v_res_469_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3();
v_res_469_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_469_, 0, _res.v0);
}
return v_res_469_;
}
}
static lean_object* _init_l_Lean_Elab_Term_elabForIn_x27___closed__6(void){
_start:
{
lean_object* v___x_482_; lean_object* v___x_483_; 
v___x_482_ = ((lean_object*)(l_Lean_Elab_Term_elabForIn_x27___closed__5));
v___x_483_ = l_Lean_stringToMessageData(v___x_482_);
return v___x_483_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_elabForIn_x27(lean_object* v_stx_489_, lean_object* v_expectedType_x3f_490_, lean_object* v_a_491_, lean_object* v_a_492_, lean_object* v_a_493_, lean_object* v_a_494_, lean_object* v_a_495_, lean_object* v_a_496_){
_start:
{
lean_object* v___x_498_; uint8_t v___x_499_; 
v___x_498_ = ((lean_object*)(l_Lean_Elab_Term_elabForIn_x27___closed__1));
lean_inc(v_stx_489_);
v___x_499_ = l_Lean_Syntax_isOfKind(v_stx_489_, v___x_498_);
if (v___x_499_ == 0)
{
lean_dec(v_expectedType_x3f_490_);
lean_dec(v_stx_489_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_elabForIn_spec__0___redArg();
}
else
{
lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___y_509_; uint8_t v___y_510_; 
v___x_502_ = lean_unsigned_to_nat(0u);
v___x_503_ = lean_unsigned_to_nat(1u);
v___x_504_ = l_Lean_Syntax_getArg(v_stx_489_, v___x_503_);
v___x_505_ = lean_unsigned_to_nat(2u);
v___x_506_ = l_Lean_Syntax_getArg(v_stx_489_, v___x_505_);
v___x_507_ = lean_unsigned_to_nat(3u);
v___x_508_ = l_Lean_Syntax_getArg(v_stx_489_, v___x_507_);
lean_dec(v_stx_489_);
lean_inc(v_expectedType_x3f_490_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_tryPostponeIfNoneOrMVar(v_expectedType_x3f_490_, v_a_491_, v_a_492_, v_a_493_, v_a_494_, v_a_495_, v_a_496_);
v___y_509_ = _res.v0;
v___y_510_ = _res.v1;
}
if (v___y_510_ == 0)
{
lean_object* v___x_511_; lean_object* v___y_512_; uint8_t v___y_513_; 
lean_dec(v___y_509_);
v___x_511_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_Term_elabTerm(v___x_504_, v___x_511_, v___x_499_, v___x_499_, v_a_491_, v_a_492_, v_a_493_, v_a_494_, v_a_495_, v_a_496_);
v___y_512_ = _res.v0;
v___y_513_ = _res.v1;
}
if (v___y_513_ == 0)
{
lean_object* v___y_514_; uint8_t v___y_515_; 
lean_inc(v_expectedType_x3f_490_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn(v_expectedType_x3f_490_, v_a_491_, v_a_492_, v_a_493_, v_a_494_, v_a_495_, v_a_496_);
v___y_514_ = _res.v0;
v___y_515_ = _res.v1;
}
if (v___y_515_ == 0)
{
lean_object* v___x_516_; 
lean_inc(v___y_512_);
v___x_516_ = lean_infer_type(v___y_512_, v_a_493_, v_a_494_, v_a_495_, v_a_496_);
if (lean_ptr_tag(v___x_516_) == 0)
{
lean_object* v_a_517_; lean_object* v___x_519_; uint8_t v_isShared_520_; uint8_t v_isSharedCheck_623_; 
v_a_517_ = lean_ctor_get(v___x_516_, 0);
v_isSharedCheck_623_ = !lean_is_exclusive(v___x_516_);
if (v_isSharedCheck_623_ == 0)
{
v___x_519_ = v___x_516_;
v_isShared_520_ = v_isSharedCheck_623_;
goto v_resetjp_518_;
}
else
{
lean_inc(v_a_517_);
lean_dec(v___x_516_);
v___x_519_ = lean_box(0);
v_isShared_520_ = v_isSharedCheck_623_;
goto v_resetjp_518_;
}
v_resetjp_518_:
{
lean_object* v___y_521_; uint8_t v___y_522_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshLevelMVar(v_a_493_, v_a_494_, v_a_495_, v_a_496_);
v___y_521_ = _res.v0;
v___y_522_ = _res.v1;
}
if (v___y_522_ == 0)
{
lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_526_; 
v___x_523_ = l_Lean_Level_succ___override(v___y_521_);
v___x_524_ = l_Lean_mkSort(v___x_523_);
if (v_isShared_520_ == 0)
{
lean_ctor_set_tag(v___x_519_, 1);
lean_ctor_set(v___x_519_, 0, v___x_524_);
v___x_526_ = v___x_519_;
goto v_reusejp_525_;
}
else
{
lean_object* v_reuseFailAlloc_621_; 
v_reuseFailAlloc_621_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_621_, 0, v___x_524_);
v___x_526_ = v_reuseFailAlloc_621_;
goto v_reusejp_525_;
}
v_reusejp_525_:
{
uint8_t v___x_527_; lean_object* v___x_528_; lean_object* v___y_529_; uint8_t v___y_530_; 
v___x_527_ = 0;
v___x_528_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_526_, v___x_527_, v___x_528_, v_a_493_, v_a_494_, v_a_495_, v_a_496_);
v___y_529_ = _res.v0;
v___y_530_ = _res.v1;
}
if (v___y_530_ == 0)
{
lean_object* v_a_532_; lean_object* v___y_578_; lean_object* v_a_579_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; 
v___x_594_ = ((lean_object*)(l_Lean_Elab_Term_elabForIn_x27___closed__8));
v___x_595_ = lean_mk_empty_array_with_capacity(v___x_505_);
lean_inc(v___y_529_);
v___x_596_ = lean_array_push(v___x_595_, v___y_529_);
lean_inc(v_a_517_);
v___x_597_ = lean_array_push(v___x_596_, v_a_517_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v___x_594_, v___x_597_, v_a_493_, v_a_494_, v_a_495_, v_a_496_);
v___x_598_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_598_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_598_) == 0)
{
lean_object* v_a_599_; lean_object* v___x_601_; uint8_t v_isShared_602_; uint8_t v_isSharedCheck_619_; 
v_a_599_ = lean_ctor_get(v___x_598_, 0);
v_isSharedCheck_619_ = !lean_is_exclusive(v___x_598_);
if (v_isSharedCheck_619_ == 0)
{
v___x_601_ = v___x_598_;
v_isShared_602_ = v_isSharedCheck_619_;
goto v_resetjp_600_;
}
else
{
lean_inc(v_a_599_);
lean_dec(v___x_598_);
v___x_601_ = lean_box(0);
v_isShared_602_ = v_isSharedCheck_619_;
goto v_resetjp_600_;
}
v_resetjp_600_:
{
lean_object* v___x_604_; 
if (v_isShared_602_ == 0)
{
lean_ctor_set_tag(v___x_601_, 1);
v___x_604_ = v___x_601_;
goto v_reusejp_603_;
}
else
{
lean_object* v_reuseFailAlloc_618_; 
v_reuseFailAlloc_618_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_618_, 0, v_a_599_);
v___x_604_ = v_reuseFailAlloc_618_;
goto v_reusejp_603_;
}
v_reusejp_603_:
{
lean_object* v___x_605_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_604_, v___x_527_, v___x_528_, v_a_493_, v_a_494_, v_a_495_, v_a_496_);
v___x_605_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_605_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_605_) == 0)
{
lean_object* v_a_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; 
v_a_606_ = lean_ctor_get(v___x_605_, 0);
lean_inc(v_a_606_);
lean_dec_ref_known(v___x_605_, 1);
v___x_607_ = ((lean_object*)(l_Lean_Elab_Term_elabForIn_x27___closed__9));
v___x_608_ = lean_unsigned_to_nat(4u);
v___x_609_ = lean_mk_empty_array_with_capacity(v___x_608_);
lean_inc(v___y_514_);
v___x_610_ = lean_array_push(v___x_609_, v___y_514_);
lean_inc(v_a_517_);
v___x_611_ = lean_array_push(v___x_610_, v_a_517_);
lean_inc(v___y_529_);
v___x_612_ = lean_array_push(v___x_611_, v___y_529_);
v___x_613_ = lean_array_push(v___x_612_, v_a_606_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v___x_607_, v___x_613_, v_a_493_, v_a_494_, v_a_495_, v_a_496_);
v___x_614_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_614_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_614_) == 0)
{
lean_object* v_a_615_; 
lean_dec(v_a_517_);
v_a_615_ = lean_ctor_get(v___x_614_, 0);
lean_inc(v_a_615_);
lean_dec_ref_known(v___x_614_, 1);
v_a_532_ = v_a_615_;
goto v___jp_531_;
}
else
{
lean_object* v_a_616_; 
lean_dec(v___y_529_);
lean_dec(v___y_512_);
lean_dec(v___x_508_);
lean_dec(v___x_506_);
lean_dec(v_expectedType_x3f_490_);
v_a_616_ = lean_ctor_get(v___x_614_, 0);
lean_inc(v_a_616_);
v___y_578_ = v___x_614_;
v_a_579_ = v_a_616_;
goto v___jp_577_;
}
}
else
{
lean_object* v_a_617_; 
lean_dec(v___y_529_);
lean_dec(v___y_512_);
lean_dec(v___x_508_);
lean_dec(v___x_506_);
lean_dec(v_expectedType_x3f_490_);
v_a_617_ = lean_ctor_get(v___x_605_, 0);
lean_inc(v_a_617_);
v___y_578_ = v___x_605_;
v_a_579_ = v_a_617_;
goto v___jp_577_;
}
}
}
}
else
{
lean_object* v_a_620_; 
lean_dec(v___y_529_);
lean_dec(v___y_512_);
lean_dec(v___x_508_);
lean_dec(v___x_506_);
lean_dec(v_expectedType_x3f_490_);
v_a_620_ = lean_ctor_get(v___x_598_, 0);
lean_inc(v_a_620_);
v___y_578_ = v___x_598_;
v_a_579_ = v_a_620_;
goto v___jp_577_;
}
v___jp_531_:
{
lean_object* v___y_533_; uint8_t v___y_534_; 
lean_inc_ref(v_a_532_);
{
struct lean_results_1 _res = l_Lean_Meta_trySynthInstance(v_a_532_, v___x_511_, v_a_493_, v_a_494_, v_a_495_, v_a_496_);
v___y_533_ = _res.v0;
v___y_534_ = _res.v1;
}
if (v___y_534_ == 0)
{
if (!lean_is_scalar(v___y_533_))
{
lean_object* v_a_537_; lean_object* v___x_539_; uint8_t v_isShared_540_; uint8_t v_isSharedCheck_570_; 
lean_dec_ref(v_a_532_);
v_a_537_ = lean_ctor_get(v___y_533_, 0);
v_isSharedCheck_570_ = !lean_is_exclusive(v___y_533_);
if (v_isSharedCheck_570_ == 0)
{
v___x_539_ = v___y_533_;
v_isShared_540_ = v_isSharedCheck_570_;
goto v_resetjp_538_;
}
else
{
lean_inc(v_a_537_);
lean_dec(v___y_533_);
v___x_539_ = lean_box(0);
v_isShared_540_ = v_isSharedCheck_570_;
goto v_resetjp_538_;
}
v_resetjp_538_:
{
lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___y_543_; uint8_t v___y_544_; 
v___x_541_ = ((lean_object*)(l_Lean_Elab_Term_elabForIn_x27___closed__4));
v___x_542_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_Term_mkConst(v___x_541_, v___x_542_, v_a_491_, v_a_492_, v_a_493_, v_a_494_, v_a_495_, v_a_496_);
v___y_543_ = _res.v0;
v___y_544_ = _res.v1;
}
if (v___y_544_ == 0)
{
lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_548_; 
v___x_545_ = lean_box(0);
v___x_546_ = ((lean_object*)(l_Lean_Elab_Term_elabForIn___closed__9));
if (v_isShared_540_ == 0)
{
lean_ctor_set(v___x_539_, 0, v___y_514_);
v___x_548_ = v___x_539_;
goto v_reusejp_547_;
}
else
{
lean_object* v_reuseFailAlloc_569_; 
v_reuseFailAlloc_569_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_569_, 0, v___y_514_);
v___x_548_ = v_reuseFailAlloc_569_;
goto v_reusejp_547_;
}
v_reusejp_547_:
{
lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; uint8_t v___x_566_; 
v___x_549_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_549_, 0, v___x_545_);
lean_ctor_set(v___x_549_, 1, v___x_546_);
lean_ctor_set(v___x_549_, 2, v___x_548_);
lean_ctor_set(v___x_549_, 3, v___x_502_);
v___x_550_ = ((lean_object*)(l_Lean_Elab_Term_elabForIn___closed__11));
v___x_551_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_551_, 0, v___y_529_);
v___x_552_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_552_, 0, v___x_545_);
lean_ctor_set(v___x_552_, 1, v___x_550_);
lean_ctor_set(v___x_552_, 2, v___x_551_);
lean_ctor_set(v___x_552_, 3, v___x_502_);
v___x_553_ = ((lean_object*)(l_Lean_Elab_Term_elabForIn___closed__13));
v___x_554_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_554_, 0, v_a_537_);
v___x_555_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_555_, 0, v___x_545_);
lean_ctor_set(v___x_555_, 1, v___x_553_);
lean_ctor_set(v___x_555_, 2, v___x_554_);
lean_ctor_set(v___x_555_, 3, v___x_502_);
v___x_556_ = lean_mk_empty_array_with_capacity(v___x_507_);
lean_inc_ref(v___x_556_);
v___x_557_ = lean_array_push(v___x_556_, v___x_549_);
v___x_558_ = lean_array_push(v___x_557_, v___x_552_);
v___x_559_ = lean_array_push(v___x_558_, v___x_555_);
v___x_560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_560_, 0, v___y_512_);
v___x_561_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_561_, 0, v___x_506_);
v___x_562_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_562_, 0, v___x_508_);
v___x_563_ = lean_array_push(v___x_556_, v___x_560_);
v___x_564_ = lean_array_push(v___x_563_, v___x_561_);
v___x_565_ = lean_array_push(v___x_564_, v___x_562_);
v___x_566_ = 0;
return l_Lean_Elab_Term_elabAppArgs(v___y_543_, v___x_559_, v___x_565_, v_expectedType_x3f_490_, v___x_566_, v___x_566_, v___x_566_, v_a_491_, v_a_492_, v_a_493_, v_a_494_, v_a_495_, v_a_496_);
}
}
else
{
lean_del_object(v___x_539_);
lean_dec(v_a_537_);
lean_dec(v___y_529_);
lean_dec(v___y_514_);
lean_dec(v___y_512_);
lean_dec(v___x_508_);
lean_dec(v___x_506_);
lean_dec(v_expectedType_x3f_490_);
struct lean_results_1 _res = {v___y_543_, v___y_544_};
return _res;
}
}
}
else
switch(lean_unbox(v___y_533_))
{
case 0:
{
lean_dec(v___y_529_);
lean_dec(v___y_514_);
lean_dec(v___y_512_);
lean_dec(v___x_508_);
lean_dec(v___x_506_);
lean_dec(v_expectedType_x3f_490_);
return l___private_Lean_Elab_Extra_0__Lean_Elab_Term_throwForInFailure(v_a_532_, v_a_491_, v_a_492_, v_a_493_, v_a_494_, v_a_495_, v_a_496_);
}
case 2:
{
lean_object* v___y_571_; uint8_t v___y_572_; 
lean_dec(v___y_529_);
lean_dec(v___y_514_);
lean_dec(v___y_512_);
lean_dec(v___x_508_);
lean_dec(v___x_506_);
lean_dec(v_expectedType_x3f_490_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_tryPostpone(v_a_491_, v_a_492_, v_a_493_, v_a_494_, v_a_495_, v_a_496_);
v___y_571_ = _res.v0;
v___y_572_ = _res.v1;
}
if (v___y_572_ == 0)
{
lean_dec(v___y_571_);
return l___private_Lean_Elab_Extra_0__Lean_Elab_Term_throwForInFailure(v_a_532_, v_a_491_, v_a_492_, v_a_493_, v_a_494_, v_a_495_, v_a_496_);
}
else
{
uint8_t v_tag_575_; 
lean_dec_ref(v_a_532_);
v_tag_575_ = 1;
struct lean_results_1 _res = {v___y_571_, v_tag_575_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_576_; 
lean_dec_ref(v_a_532_);
lean_dec(v___y_529_);
lean_dec(v___y_514_);
lean_dec(v___y_512_);
lean_dec(v___x_508_);
lean_dec(v___x_506_);
lean_dec(v_expectedType_x3f_490_);
v_tag_576_ = 1;
struct lean_results_1 _res = {v___y_533_, v_tag_576_};
return _res;
}
}
v___jp_577_:
{
uint8_t v___x_580_; 
v___x_580_ = l_Lean_Exception_isInterrupt(v_a_579_);
if (v___x_580_ == 0)
{
uint8_t v___x_581_; 
v___x_581_ = l_Lean_Exception_isRuntime(v_a_579_);
if (v___x_581_ == 0)
{
lean_object* v___y_582_; uint8_t v___y_583_; 
lean_dec_ref(v___y_578_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_tryPostpone(v_a_491_, v_a_492_, v_a_493_, v_a_494_, v_a_495_, v_a_496_);
v___y_582_ = _res.v0;
v___y_583_ = _res.v1;
}
if (v___y_583_ == 0)
{
lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; 
lean_dec(v___y_582_);
v___x_584_ = lean_obj_once(&l_Lean_Elab_Term_elabForIn_x27___closed__6, &l_Lean_Elab_Term_elabForIn_x27___closed__6_once, _init_l_Lean_Elab_Term_elabForIn_x27___closed__6);
v___x_585_ = l_Lean_indentExpr(v_a_517_);
v___x_586_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_586_, 0, v___x_584_);
lean_ctor_set(v___x_586_, 1, v___x_585_);
v___x_587_ = lean_obj_once(&l_Lean_Elab_Term_elabForIn___closed__18, &l_Lean_Elab_Term_elabForIn___closed__18_once, _init_l_Lean_Elab_Term_elabForIn___closed__18);
v___x_588_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_588_, 0, v___x_586_);
lean_ctor_set(v___x_588_, 1, v___x_587_);
v___x_589_ = l_Lean_indentExpr(v___y_514_);
v___x_590_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_590_, 0, v___x_588_);
lean_ctor_set(v___x_590_, 1, v___x_589_);
return l_Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0___redArg(v___x_590_, v_a_491_, v_a_492_, v_a_493_, v_a_494_, v_a_495_, v_a_496_);
}
else
{
uint8_t v_tag_593_; 
lean_dec(v_a_517_);
lean_dec(v___y_514_);
v_tag_593_ = 1;
struct lean_results_1 _res = {v___y_582_, v_tag_593_};
return _res;
}
}
else
{
lean_dec(v_a_517_);
lean_dec(v___y_514_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_578_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_578_);
lean_dec_ref(v___y_578_);
return _res;
}
}
else
{
lean_dec_ref(v_a_579_);
lean_dec(v_a_517_);
lean_dec(v___y_514_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_578_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_578_);
lean_dec_ref(v___y_578_);
return _res;
}
}
}
else
{
lean_dec(v_a_517_);
lean_dec(v___y_514_);
lean_dec(v___y_512_);
lean_dec(v___x_508_);
lean_dec(v___x_506_);
lean_dec(v_expectedType_x3f_490_);
struct lean_results_1 _res = {v___y_529_, v___y_530_};
return _res;
}
}
}
else
{
uint8_t v_tag_622_; 
lean_del_object(v___x_519_);
lean_dec(v_a_517_);
lean_dec(v___y_514_);
lean_dec(v___y_512_);
lean_dec(v___x_508_);
lean_dec(v___x_506_);
lean_dec(v_expectedType_x3f_490_);
v_tag_622_ = 1;
struct lean_results_1 _res = {v___y_521_, v_tag_622_};
return _res;
}
}
}
else
{
lean_dec(v___y_514_);
lean_dec(v___y_512_);
lean_dec(v___x_508_);
lean_dec(v___x_506_);
lean_dec(v_expectedType_x3f_490_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_516_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_516_);
lean_dec_ref(v___x_516_);
return _res;
}
}
else
{
lean_dec(v___y_512_);
lean_dec(v___x_508_);
lean_dec(v___x_506_);
lean_dec(v_expectedType_x3f_490_);
struct lean_results_1 _res = {v___y_514_, v___y_515_};
return _res;
}
}
else
{
lean_dec(v___x_508_);
lean_dec(v___x_506_);
lean_dec(v_expectedType_x3f_490_);
struct lean_results_1 _res = {v___y_512_, v___y_513_};
return _res;
}
}
else
{
uint8_t v_tag_624_; 
lean_dec(v___x_508_);
lean_dec(v___x_506_);
lean_dec(v___x_504_);
lean_dec(v_expectedType_x3f_490_);
v_tag_624_ = 1;
struct lean_results_1 _res = {v___y_509_, v_tag_624_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_elabForIn_x27___boxed(lean_object* v_stx_625_, lean_object* v_expectedType_x3f_626_, lean_object* v_a_627_, lean_object* v_a_628_, lean_object* v_a_629_, lean_object* v_a_630_, lean_object* v_a_631_, lean_object* v_a_632_, lean_object* v_a_633_){
_start:
{
lean_object* v_res_634_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_elabForIn_x27(v_stx_625_, v_expectedType_x3f_626_, v_a_627_, v_a_628_, v_a_629_, v_a_630_, v_a_631_, v_a_632_);
v_res_634_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_634_, 0, _res.v0);
}
lean_dec(v_a_632_);
lean_dec_ref(v_a_631_);
lean_dec(v_a_630_);
lean_dec_ref(v_a_629_);
lean_dec(v_a_628_);
lean_dec_ref(v_a_627_);
return v_res_634_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27__1(){
_start:
{
lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; 
v___x_642_ = l_Lean_Elab_Term_termElabAttribute;
v___x_643_ = ((lean_object*)(l_Lean_Elab_Term_elabForIn_x27___closed__1));
v___x_644_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27__1___closed__1));
v___x_645_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_elabForIn_x27___boxed), 9, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_642_, v___x_643_, v___x_644_, v___x_645_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27__1___boxed(lean_object* v_a_648_){
_start:
{
lean_object* v_res_649_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27__1();
v_res_649_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_649_, 0, _res.v0);
}
return v_res_649_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3(){
_start:
{
lean_object* v___x_676_; lean_object* v___x_677_; 
v___x_676_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27__1___closed__1));
v___x_677_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_676_, v___x_677_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___boxed(lean_object* v_a_680_){
_start:
{
lean_object* v_res_681_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3();
v_res_681_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_681_, 0, _res.v0);
}
return v_res_681_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateLevelMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo_spec__0___redArg(lean_object* v_l_682_, lean_object* v___y_683_){
_start:
{
lean_object* v___x_685_; lean_object* v_mctx_686_; lean_object* v___x_687_; lean_object* v_fst_688_; lean_object* v_snd_689_; lean_object* v___x_690_; lean_object* v_cache_691_; lean_object* v_zetaDeltaFVarIds_692_; lean_object* v_postponed_693_; lean_object* v_diag_694_; lean_object* v___x_696_; uint8_t v_isShared_697_; uint8_t v_isSharedCheck_703_; 
v___x_685_ = lean_st_ref_get(v___y_683_);
v_mctx_686_ = lean_ctor_get(v___x_685_, 0);
lean_inc_ref(v_mctx_686_);
lean_dec(v___x_685_);
v___x_687_ = lean_instantiate_level_mvars(v_mctx_686_, v_l_682_);
v_fst_688_ = lean_ctor_get(v___x_687_, 0);
lean_inc(v_fst_688_);
v_snd_689_ = lean_ctor_get(v___x_687_, 1);
lean_inc(v_snd_689_);
lean_dec_ref(v___x_687_);
v___x_690_ = lean_st_ref_take(v___y_683_);
v_cache_691_ = lean_ctor_get(v___x_690_, 1);
v_zetaDeltaFVarIds_692_ = lean_ctor_get(v___x_690_, 2);
v_postponed_693_ = lean_ctor_get(v___x_690_, 3);
v_diag_694_ = lean_ctor_get(v___x_690_, 4);
v_isSharedCheck_703_ = !lean_is_exclusive(v___x_690_);
if (v_isSharedCheck_703_ == 0)
{
lean_object* v_unused_704_; 
v_unused_704_ = lean_ctor_get(v___x_690_, 0);
lean_dec(v_unused_704_);
v___x_696_ = v___x_690_;
v_isShared_697_ = v_isSharedCheck_703_;
goto v_resetjp_695_;
}
else
{
lean_inc(v_diag_694_);
lean_inc(v_postponed_693_);
lean_inc(v_zetaDeltaFVarIds_692_);
lean_inc(v_cache_691_);
lean_dec(v___x_690_);
v___x_696_ = lean_box(0);
v_isShared_697_ = v_isSharedCheck_703_;
goto v_resetjp_695_;
}
v_resetjp_695_:
{
lean_object* v___x_699_; 
if (v_isShared_697_ == 0)
{
lean_ctor_set(v___x_696_, 0, v_fst_688_);
v___x_699_ = v___x_696_;
goto v_reusejp_698_;
}
else
{
lean_object* v_reuseFailAlloc_702_; 
v_reuseFailAlloc_702_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_702_, 0, v_fst_688_);
lean_ctor_set(v_reuseFailAlloc_702_, 1, v_cache_691_);
lean_ctor_set(v_reuseFailAlloc_702_, 2, v_zetaDeltaFVarIds_692_);
lean_ctor_set(v_reuseFailAlloc_702_, 3, v_postponed_693_);
lean_ctor_set(v_reuseFailAlloc_702_, 4, v_diag_694_);
v___x_699_ = v_reuseFailAlloc_702_;
goto v_reusejp_698_;
}
v_reusejp_698_:
{
lean_object* v___x_700_; uint8_t v_tag_701_; 
v___x_700_ = lean_st_ref_put(v___y_683_, v___x_699_);
v_tag_701_ = 0;
struct lean_results_1 _res = {v_snd_689_, v_tag_701_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo_spec__0___redArg___boxed(lean_object* v_l_705_, lean_object* v___y_706_, lean_object* v___y_707_){
_start:
{
lean_object* v_res_708_; 
{
struct lean_results_1 _res = l_Lean_instantiateLevelMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo_spec__0___redArg(v_l_705_, v___y_706_);
v_res_708_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_708_, 0, _res.v0);
}
lean_dec(v___y_706_);
return v_res_708_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateLevelMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo_spec__0(lean_object* v_l_709_, lean_object* v___y_710_, lean_object* v___y_711_, lean_object* v___y_712_, lean_object* v___y_713_, lean_object* v___y_714_, lean_object* v___y_715_){
_start:
{
return l_Lean_instantiateLevelMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo_spec__0___redArg(v_l_709_, v___y_713_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo_spec__0___boxed(lean_object* v_l_719_, lean_object* v___y_720_, lean_object* v___y_721_, lean_object* v___y_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_){
_start:
{
lean_object* v_res_727_; 
{
struct lean_results_1 _res = l_Lean_instantiateLevelMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo_spec__0(v_l_719_, v___y_720_, v___y_721_, v___y_722_, v___y_723_, v___y_724_, v___y_725_);
v_res_727_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_727_, 0, _res.v0);
}
lean_dec(v___y_725_);
lean_dec_ref(v___y_724_);
lean_dec(v___y_723_);
lean_dec_ref(v___y_722_);
lean_dec(v___y_721_);
lean_dec_ref(v___y_720_);
return v_res_727_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo_spec__1___redArg(lean_object* v_e_728_, lean_object* v___y_729_){
_start:
{
uint8_t v___x_731_; 
v___x_731_ = l_Lean_Expr_hasMVar(v_e_728_);
if (v___x_731_ == 0)
{
uint8_t v_tag_732_; 
v_tag_732_ = 0;
struct lean_results_1 _res = {v_e_728_, v_tag_732_};
return _res;
}
else
{
lean_object* v___x_733_; lean_object* v_mctx_734_; lean_object* v___x_735_; lean_object* v_fst_736_; lean_object* v_snd_737_; lean_object* v___x_738_; lean_object* v_cache_739_; lean_object* v_zetaDeltaFVarIds_740_; lean_object* v_postponed_741_; lean_object* v_diag_742_; lean_object* v___x_744_; uint8_t v_isShared_745_; uint8_t v_isSharedCheck_751_; 
v___x_733_ = lean_st_ref_get(v___y_729_);
v_mctx_734_ = lean_ctor_get(v___x_733_, 0);
lean_inc_ref(v_mctx_734_);
lean_dec(v___x_733_);
v___x_735_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_728_, v_mctx_734_);
v_fst_736_ = lean_ctor_get(v___x_735_, 0);
lean_inc(v_fst_736_);
v_snd_737_ = lean_ctor_get(v___x_735_, 1);
lean_inc(v_snd_737_);
lean_dec_ref(v___x_735_);
v___x_738_ = lean_st_ref_take(v___y_729_);
v_cache_739_ = lean_ctor_get(v___x_738_, 1);
v_zetaDeltaFVarIds_740_ = lean_ctor_get(v___x_738_, 2);
v_postponed_741_ = lean_ctor_get(v___x_738_, 3);
v_diag_742_ = lean_ctor_get(v___x_738_, 4);
v_isSharedCheck_751_ = !lean_is_exclusive(v___x_738_);
if (v_isSharedCheck_751_ == 0)
{
lean_object* v_unused_752_; 
v_unused_752_ = lean_ctor_get(v___x_738_, 0);
lean_dec(v_unused_752_);
v___x_744_ = v___x_738_;
v_isShared_745_ = v_isSharedCheck_751_;
goto v_resetjp_743_;
}
else
{
lean_inc(v_diag_742_);
lean_inc(v_postponed_741_);
lean_inc(v_zetaDeltaFVarIds_740_);
lean_inc(v_cache_739_);
lean_dec(v___x_738_);
v___x_744_ = lean_box(0);
v_isShared_745_ = v_isSharedCheck_751_;
goto v_resetjp_743_;
}
v_resetjp_743_:
{
lean_object* v___x_747_; 
if (v_isShared_745_ == 0)
{
lean_ctor_set(v___x_744_, 0, v_snd_737_);
v___x_747_ = v___x_744_;
goto v_reusejp_746_;
}
else
{
lean_object* v_reuseFailAlloc_750_; 
v_reuseFailAlloc_750_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_750_, 0, v_snd_737_);
lean_ctor_set(v_reuseFailAlloc_750_, 1, v_cache_739_);
lean_ctor_set(v_reuseFailAlloc_750_, 2, v_zetaDeltaFVarIds_740_);
lean_ctor_set(v_reuseFailAlloc_750_, 3, v_postponed_741_);
lean_ctor_set(v_reuseFailAlloc_750_, 4, v_diag_742_);
v___x_747_ = v_reuseFailAlloc_750_;
goto v_reusejp_746_;
}
v_reusejp_746_:
{
lean_object* v___x_748_; uint8_t v_tag_749_; 
v___x_748_ = lean_st_ref_put(v___y_729_, v___x_747_);
v_tag_749_ = 0;
struct lean_results_1 _res = {v_fst_736_, v_tag_749_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo_spec__1___redArg___boxed(lean_object* v_e_753_, lean_object* v___y_754_, lean_object* v___y_755_){
_start:
{
lean_object* v_res_756_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo_spec__1___redArg(v_e_753_, v___y_754_);
v_res_756_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_756_, 0, _res.v0);
}
lean_dec(v___y_754_);
return v_res_756_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo_spec__1(lean_object* v_e_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo_spec__1___redArg(v_e_757_, v___y_761_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo_spec__1___boxed(lean_object* v_e_767_, lean_object* v___y_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_, lean_object* v___y_773_, lean_object* v___y_774_){
_start:
{
lean_object* v_res_775_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo_spec__1(v_e_767_, v___y_768_, v___y_769_, v___y_770_, v___y_771_, v___y_772_, v___y_773_);
v_res_775_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_775_, 0, _res.v0);
}
lean_dec(v___y_773_);
lean_dec_ref(v___y_772_);
lean_dec(v___y_771_);
lean_dec_ref(v___y_770_);
lean_dec(v___y_769_);
lean_dec_ref(v___y_768_);
return v_res_775_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo(lean_object* v_expectedType_x3f_779_, lean_object* v_a_780_, lean_object* v_a_781_, lean_object* v_a_782_, lean_object* v_a_783_, lean_object* v_a_784_, lean_object* v_a_785_){
_start:
{
lean_object* v_u_788_; lean_object* v_00_u03b1_789_; lean_object* v_listType_790_; lean_object* v___y_794_; uint8_t v___y_795_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshLevelMVar(v_a_782_, v_a_783_, v_a_784_, v_a_785_);
v___y_794_ = _res.v0;
v___y_795_ = _res.v1;
}
if (v___y_795_ == 0)
{
lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; uint8_t v___x_799_; lean_object* v___x_800_; lean_object* v___y_801_; uint8_t v___y_802_; 
lean_inc(v___y_794_);
v___x_796_ = l_Lean_Level_succ___override(v___y_794_);
v___x_797_ = l_Lean_mkSort(v___x_796_);
v___x_798_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_798_, 0, v___x_797_);
v___x_799_ = 0;
v___x_800_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_798_, v___x_799_, v___x_800_, v_a_782_, v_a_783_, v_a_784_, v_a_785_);
v___y_801_ = _res.v0;
v___y_802_ = _res.v1;
}
if (v___y_802_ == 0)
{
lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; 
v___x_803_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo___closed__1));
v___x_804_ = lean_box(0);
lean_inc(v___y_794_);
v___x_805_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_805_, 0, v___y_794_);
lean_ctor_set(v___x_805_, 1, v___x_804_);
v___x_806_ = l_Lean_mkConst(v___x_803_, v___x_805_);
lean_inc(v___y_801_);
v___x_807_ = l_Lean_Expr_app___override(v___x_806_, v___y_801_);
if (lean_obj_tag(v_expectedType_x3f_779_) == 1)
{
lean_object* v_val_808_; lean_object* v___y_809_; uint8_t v___y_810_; 
v_val_808_ = lean_ctor_get(v_expectedType_x3f_779_, 0);
lean_inc(v_val_808_);
lean_dec_ref_known(v_expectedType_x3f_779_, 1);
lean_inc_ref(v___x_807_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_val_808_, v___x_807_, v_a_782_, v_a_783_, v_a_784_, v_a_785_);
v___y_809_ = _res.v0;
v___y_810_ = _res.v1;
}
if (v___y_810_ == 0)
{
lean_object* v___y_811_; uint8_t v___y_812_; lean_object* v___y_813_; uint8_t v___y_814_; lean_object* v___y_815_; uint8_t v___y_816_; 
lean_dec(v___y_809_);
{
struct lean_results_1 _res = l_Lean_instantiateLevelMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo_spec__0___redArg(v___y_794_, v_a_783_);
v___y_811_ = _res.v0;
v___y_812_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo_spec__1___redArg(v___y_801_, v_a_783_);
v___y_813_ = _res.v0;
v___y_814_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo_spec__1___redArg(v___x_807_, v_a_783_);
v___y_815_ = _res.v0;
v___y_816_ = _res.v1;
}
v_u_788_ = v___y_811_;
v_00_u03b1_789_ = v___y_813_;
v_listType_790_ = v___y_815_;
goto v___jp_787_;
}
else
{
uint8_t v_tag_817_; 
lean_dec_ref(v___x_807_);
lean_dec(v___y_801_);
lean_dec(v___y_794_);
v_tag_817_ = 1;
struct lean_results_1 _res = {v___y_809_, v_tag_817_};
return _res;
}
}
else
{
lean_dec(v_expectedType_x3f_779_);
v_u_788_ = v___y_794_;
v_00_u03b1_789_ = v___y_801_;
v_listType_790_ = v___x_807_;
goto v___jp_787_;
}
}
else
{
uint8_t v_tag_818_; 
lean_dec(v___y_794_);
lean_dec(v_expectedType_x3f_779_);
v_tag_818_ = 1;
struct lean_results_1 _res = {v___y_801_, v_tag_818_};
return _res;
}
}
else
{
uint8_t v_tag_819_; 
lean_dec(v_expectedType_x3f_779_);
v_tag_819_ = 1;
struct lean_results_1 _res = {v___y_794_, v_tag_819_};
return _res;
}
v___jp_787_:
{
lean_object* v___x_791_; lean_object* v___x_792_; uint8_t v_tag_793_; 
v___x_791_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_791_, 0, v_00_u03b1_789_);
lean_ctor_set(v___x_791_, 1, v_listType_790_);
v___x_792_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_792_, 0, v_u_788_);
lean_ctor_set(v___x_792_, 1, v___x_791_);
v_tag_793_ = 0;
struct lean_results_1 _res = {v___x_792_, v_tag_793_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo___boxed(lean_object* v_expectedType_x3f_820_, lean_object* v_a_821_, lean_object* v_a_822_, lean_object* v_a_823_, lean_object* v_a_824_, lean_object* v_a_825_, lean_object* v_a_826_, lean_object* v_a_827_){
_start:
{
lean_object* v_res_828_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo(v_expectedType_x3f_820_, v_a_821_, v_a_822_, v_a_823_, v_a_824_, v_a_825_, v_a_826_);
v_res_828_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_828_, 0, _res.v0);
}
lean_dec(v_a_826_);
lean_dec_ref(v_a_825_);
lean_dec(v_a_824_);
lean_dec_ref(v_a_823_);
lean_dec(v_a_822_);
lean_dec_ref(v_a_821_);
return v_res_828_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_mkTree_spec__0(lean_object* v_cons_829_, lean_object* v_as_830_, size_t v_i_831_, size_t v_stop_832_, lean_object* v_b_833_){
_start:
{
uint8_t v___x_834_; 
v___x_834_ = lean_usize_dec_eq(v_i_831_, v_stop_832_);
if (v___x_834_ == 0)
{
size_t v___x_835_; size_t v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; 
v___x_835_ = ((size_t)1ULL);
v___x_836_ = lean_usize_sub(v_i_831_, v___x_835_);
v___x_837_ = lean_array_uget_borrowed(v_as_830_, v___x_836_);
lean_inc(v___x_837_);
lean_inc_ref(v_cons_829_);
v___x_838_ = l_Lean_mkAppB(v_cons_829_, v___x_837_, v_b_833_);
v_i_831_ = v___x_836_;
v_b_833_ = v___x_838_;
goto _start;
}
else
{
lean_dec_ref(v_cons_829_);
return v_b_833_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_mkTree_spec__0___boxed(lean_object* v_cons_840_, lean_object* v_as_841_, lean_object* v_i_842_, lean_object* v_stop_843_, lean_object* v_b_844_){
_start:
{
size_t v_i_boxed_845_; size_t v_stop_boxed_846_; lean_object* v_res_847_; 
v_i_boxed_845_ = lean_unbox_usize(v_i_842_);
lean_dec(v_i_842_);
v_stop_boxed_846_ = lean_unbox_usize(v_stop_843_);
lean_dec(v_stop_843_);
v_res_847_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_mkTree_spec__0(v_cons_840_, v_as_841_, v_i_boxed_845_, v_stop_boxed_846_, v_b_844_);
lean_dec_ref(v_as_841_);
return v_res_847_;
}
}
static lean_object* _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_mkTree___closed__2(void){
_start:
{
lean_object* v___x_851_; lean_object* v___x_852_; 
v___x_851_ = lean_unsigned_to_nat(0u);
v___x_852_ = l_Lean_Expr_bvar___override(v___x_851_);
return v___x_852_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_mkTree(lean_object* v_cons_853_, lean_object* v_listType_854_, lean_object* v_elems_855_, lean_object* v_lo_856_, lean_object* v_hi_857_, lean_object* v_tail_858_){
_start:
{
lean_object* v___x_859_; lean_object* v___x_860_; uint8_t v___x_861_; 
v___x_859_ = lean_nat_sub(v_hi_857_, v_lo_856_);
v___x_860_ = lean_unsigned_to_nat(8u);
v___x_861_ = lean_nat_dec_lt(v___x_859_, v___x_860_);
if (v___x_861_ == 0)
{
lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v_mid_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; 
v___x_862_ = lean_unsigned_to_nat(1u);
v___x_863_ = lean_nat_shiftr(v___x_859_, v___x_862_);
lean_dec(v___x_859_);
v_mid_864_ = lean_nat_add(v_lo_856_, v___x_863_);
lean_dec(v___x_863_);
v___x_865_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_mkTree___closed__1));
lean_inc_ref_n(v_listType_854_, 2);
lean_inc_ref(v_cons_853_);
v___x_866_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_mkTree(v_cons_853_, v_listType_854_, v_elems_855_, v_mid_864_, v_hi_857_, v_tail_858_);
v___x_867_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_mkTree___closed__2, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_mkTree___closed__2_once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_mkTree___closed__2);
v___x_868_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_mkTree(v_cons_853_, v_listType_854_, v_elems_855_, v_lo_856_, v_mid_864_, v___x_867_);
lean_dec(v_mid_864_);
v___x_869_ = l_Lean_Expr_letE___override(v___x_865_, v_listType_854_, v___x_866_, v___x_868_, v___x_861_);
return v___x_869_;
}
else
{
lean_object* v___x_870_; uint8_t v___x_871_; 
lean_dec(v___x_859_);
lean_dec_ref(v_listType_854_);
v___x_870_ = lean_array_get_size(v_elems_855_);
v___x_871_ = lean_nat_dec_le(v_hi_857_, v___x_870_);
if (v___x_871_ == 0)
{
uint8_t v___x_872_; 
v___x_872_ = lean_nat_dec_lt(v_lo_856_, v___x_870_);
if (v___x_872_ == 0)
{
lean_dec_ref(v_cons_853_);
return v_tail_858_;
}
else
{
size_t v___x_873_; size_t v___x_874_; lean_object* v___x_875_; 
v___x_873_ = lean_usize_of_nat(v___x_870_);
v___x_874_ = lean_usize_of_nat(v_lo_856_);
v___x_875_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_mkTree_spec__0(v_cons_853_, v_elems_855_, v___x_873_, v___x_874_, v_tail_858_);
return v___x_875_;
}
}
else
{
uint8_t v___x_876_; 
v___x_876_ = lean_nat_dec_lt(v_lo_856_, v_hi_857_);
if (v___x_876_ == 0)
{
lean_dec_ref(v_cons_853_);
return v_tail_858_;
}
else
{
size_t v___x_877_; size_t v___x_878_; lean_object* v___x_879_; 
v___x_877_ = lean_usize_of_nat(v_hi_857_);
v___x_878_ = lean_usize_of_nat(v_lo_856_);
v___x_879_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_mkTree_spec__0(v_cons_853_, v_elems_855_, v___x_877_, v___x_878_, v_tail_858_);
return v___x_879_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_mkTree___boxed(lean_object* v_cons_880_, lean_object* v_listType_881_, lean_object* v_elems_882_, lean_object* v_lo_883_, lean_object* v_hi_884_, lean_object* v_tail_885_){
_start:
{
lean_object* v_res_886_; 
v_res_886_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_mkTree(v_cons_880_, v_listType_881_, v_elems_882_, v_lo_883_, v_hi_884_, v_tail_885_);
lean_dec(v_hi_884_);
lean_dec(v_lo_883_);
lean_dec_ref(v_elems_882_);
return v_res_886_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_elabListLitAux_spec__0(lean_object* v_fst_887_, size_t v_sz_888_, size_t v_i_889_, lean_object* v_bs_890_, lean_object* v___y_891_, lean_object* v___y_892_, lean_object* v___y_893_, lean_object* v___y_894_, lean_object* v___y_895_, lean_object* v___y_896_){
_start:
{
uint8_t v___x_898_; 
v___x_898_ = lean_usize_dec_lt(v_i_889_, v_sz_888_);
if (v___x_898_ == 0)
{
uint8_t v_tag_899_; 
lean_dec_ref(v_fst_887_);
v_tag_899_ = 0;
struct lean_results_1 _res = {v_bs_890_, v_tag_899_};
return _res;
}
else
{
lean_object* v_v_900_; lean_object* v___x_901_; lean_object* v_bs_x27_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___y_905_; uint8_t v___y_906_; 
v_v_900_ = lean_array_uget(v_bs_890_, v_i_889_);
v___x_901_ = lean_unsigned_to_nat(0u);
v_bs_x27_902_ = lean_array_uset(v_bs_890_, v_i_889_, v___x_901_);
lean_inc_ref(v_fst_887_);
v___x_903_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_903_, 0, v_fst_887_);
v___x_904_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_Term_elabTermEnsuringType(v_v_900_, v___x_903_, v___x_898_, v___x_898_, v___x_904_, v___y_891_, v___y_892_, v___y_893_, v___y_894_, v___y_895_, v___y_896_);
v___y_905_ = _res.v0;
v___y_906_ = _res.v1;
}
if (v___y_906_ == 0)
{
size_t v___x_907_; size_t v___x_908_; lean_object* v___x_909_; 
v___x_907_ = ((size_t)1ULL);
v___x_908_ = lean_usize_add(v_i_889_, v___x_907_);
v___x_909_ = lean_array_uset(v_bs_x27_902_, v_i_889_, v___y_905_);
v_i_889_ = v___x_908_;
v_bs_890_ = v___x_909_;
goto _start;
}
else
{
uint8_t v_tag_912_; 
lean_dec_ref(v_bs_x27_902_);
lean_dec_ref(v_fst_887_);
v_tag_912_ = 1;
struct lean_results_1 _res = {v___y_905_, v_tag_912_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_elabListLitAux_spec__0___boxed(lean_object* v_fst_913_, lean_object* v_sz_914_, lean_object* v_i_915_, lean_object* v_bs_916_, lean_object* v___y_917_, lean_object* v___y_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_, lean_object* v___y_922_, lean_object* v___y_923_){
_start:
{
size_t v_sz_boxed_924_; size_t v_i_boxed_925_; lean_object* v_res_926_; 
v_sz_boxed_924_ = lean_unbox_usize(v_sz_914_);
lean_dec(v_sz_914_);
v_i_boxed_925_ = lean_unbox_usize(v_i_915_);
lean_dec(v_i_915_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_elabListLitAux_spec__0(v_fst_913_, v_sz_boxed_924_, v_i_boxed_925_, v_bs_916_, v___y_917_, v___y_918_, v___y_919_, v___y_920_, v___y_921_, v___y_922_);
v_res_926_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_926_, 0, _res.v0);
}
lean_dec(v___y_922_);
lean_dec_ref(v___y_921_);
lean_dec(v___y_920_);
lean_dec_ref(v___y_919_);
lean_dec(v___y_918_);
lean_dec_ref(v___y_917_);
return v_res_926_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_elabListLitAux(lean_object* v_stx_935_, lean_object* v_expectedType_x3f_936_, lean_object* v_a_937_, lean_object* v_a_938_, lean_object* v_a_939_, lean_object* v_a_940_, lean_object* v_a_941_, lean_object* v_a_942_){
_start:
{
lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v_elemStxs_946_; lean_object* v___y_947_; uint8_t v___y_948_; 
v___x_944_ = lean_unsigned_to_nat(1u);
v___x_945_ = l_Lean_Syntax_getArg(v_stx_935_, v___x_944_);
v_elemStxs_946_ = l_Lean_Syntax_getSepArgs(v___x_945_);
lean_dec(v___x_945_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo(v_expectedType_x3f_936_, v_a_937_, v_a_938_, v_a_939_, v_a_940_, v_a_941_, v_a_942_);
v___y_947_ = _res.v0;
v___y_948_ = _res.v1;
}
if (v___y_948_ == 0)
{
lean_object* v_snd_949_; lean_object* v_fst_950_; lean_object* v_fst_951_; lean_object* v_snd_952_; lean_object* v___x_954_; uint8_t v_isShared_955_; uint8_t v_isSharedCheck_975_; 
v_snd_949_ = lean_ctor_get(v___y_947_, 1);
lean_inc(v_snd_949_);
v_fst_950_ = lean_ctor_get(v___y_947_, 0);
lean_inc(v_fst_950_);
lean_dec(v___y_947_);
v_fst_951_ = lean_ctor_get(v_snd_949_, 0);
v_snd_952_ = lean_ctor_get(v_snd_949_, 1);
v_isSharedCheck_975_ = !lean_is_exclusive(v_snd_949_);
if (v_isSharedCheck_975_ == 0)
{
v___x_954_ = v_snd_949_;
v_isShared_955_ = v_isSharedCheck_975_;
goto v_resetjp_953_;
}
else
{
lean_inc(v_snd_952_);
lean_inc(v_fst_951_);
lean_dec(v_snd_949_);
v___x_954_ = lean_box(0);
v_isShared_955_ = v_isSharedCheck_975_;
goto v_resetjp_953_;
}
v_resetjp_953_:
{
lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_959_; 
v___x_956_ = ((lean_object*)(l_Lean_Elab_Term_elabListLitAux___closed__1));
v___x_957_ = lean_box(0);
if (v_isShared_955_ == 0)
{
lean_ctor_set_tag(v___x_954_, 1);
lean_ctor_set(v___x_954_, 1, v___x_957_);
lean_ctor_set(v___x_954_, 0, v_fst_950_);
v___x_959_ = v___x_954_;
goto v_reusejp_958_;
}
else
{
lean_object* v_reuseFailAlloc_974_; 
v_reuseFailAlloc_974_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_974_, 0, v_fst_950_);
lean_ctor_set(v_reuseFailAlloc_974_, 1, v___x_957_);
v___x_959_ = v_reuseFailAlloc_974_;
goto v_reusejp_958_;
}
v_reusejp_958_:
{
lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; size_t v_sz_965_; size_t v___x_966_; lean_object* v___y_967_; uint8_t v___y_968_; 
lean_inc_ref(v___x_959_);
v___x_960_ = l_Lean_mkConst(v___x_956_, v___x_959_);
lean_inc_n(v_fst_951_, 2);
v___x_961_ = l_Lean_Expr_app___override(v___x_960_, v_fst_951_);
v___x_962_ = ((lean_object*)(l_Lean_Elab_Term_elabListLitAux___closed__3));
v___x_963_ = l_Lean_mkConst(v___x_962_, v___x_959_);
v___x_964_ = l_Lean_Expr_app___override(v___x_963_, v_fst_951_);
v_sz_965_ = lean_array_size(v_elemStxs_946_);
v___x_966_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_elabListLitAux_spec__0(v_fst_951_, v_sz_965_, v___x_966_, v_elemStxs_946_, v_a_937_, v_a_938_, v_a_939_, v_a_940_, v_a_941_, v_a_942_);
v___y_967_ = _res.v0;
v___y_968_ = _res.v1;
}
if (v___y_968_ == 0)
{
lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; uint8_t v_tag_972_; 
v___x_969_ = lean_unsigned_to_nat(0u);
v___x_970_ = lean_array_get_size(v___y_967_);
v___x_971_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_mkTree(v___x_964_, v_snd_952_, v___y_967_, v___x_969_, v___x_970_, v___x_961_);
lean_dec(v___y_967_);
v_tag_972_ = 0;
struct lean_results_1 _res = {v___x_971_, v_tag_972_};
return _res;
}
else
{
uint8_t v_tag_973_; 
lean_dec_ref(v___x_964_);
lean_dec_ref(v___x_961_);
lean_dec(v_snd_952_);
v_tag_973_ = 1;
struct lean_results_1 _res = {v___y_967_, v_tag_973_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_976_; 
lean_dec_ref(v_elemStxs_946_);
v_tag_976_ = 1;
struct lean_results_1 _res = {v___y_947_, v_tag_976_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_elabListLitAux___boxed(lean_object* v_stx_977_, lean_object* v_expectedType_x3f_978_, lean_object* v_a_979_, lean_object* v_a_980_, lean_object* v_a_981_, lean_object* v_a_982_, lean_object* v_a_983_, lean_object* v_a_984_, lean_object* v_a_985_){
_start:
{
lean_object* v_res_986_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_elabListLitAux(v_stx_977_, v_expectedType_x3f_978_, v_a_979_, v_a_980_, v_a_981_, v_a_982_, v_a_983_, v_a_984_);
v_res_986_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_986_, 0, _res.v0);
}
lean_dec(v_a_984_);
lean_dec_ref(v_a_983_);
lean_dec(v_a_982_);
lean_dec_ref(v_a_981_);
lean_dec(v_a_980_);
lean_dec_ref(v_a_979_);
lean_dec(v_stx_977_);
return v_res_986_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux___regBuiltin_Lean_Elab_Term_elabListLitAux__1(){
_start:
{
lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; 
v___x_997_ = l_Lean_Elab_Term_termElabAttribute;
v___x_998_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux___regBuiltin_Lean_Elab_Term_elabListLitAux__1___closed__1));
v___x_999_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux___regBuiltin_Lean_Elab_Term_elabListLitAux__1___closed__3));
v___x_1000_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_elabListLitAux___boxed), 9, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_997_, v___x_998_, v___x_999_, v___x_1000_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux___regBuiltin_Lean_Elab_Term_elabListLitAux__1___boxed(lean_object* v_a_1003_){
_start:
{
lean_object* v_res_1004_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux___regBuiltin_Lean_Elab_Term_elabListLitAux__1();
v_res_1004_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1004_, 0, _res.v0);
}
return v_res_1004_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_ctorIdx___impl(uint8_t v_x_1005_){
_start:
{
lean_object* v___x_1006_; lean_object* v___x_1007_; 
v___x_1006_ = lean_box(v_x_1005_);
v___x_1007_ = lean_obj_tag_nat(v___x_1006_);
lean_dec(v___x_1006_);
return v___x_1007_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_ctorIdx___impl___boxed(lean_object* v_x_1008_){
_start:
{
uint8_t v_x_4__boxed_1009_; lean_object* v_res_1010_; 
v_x_4__boxed_1009_ = lean_unbox(v_x_1008_);
v_res_1010_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_ctorIdx___impl(v_x_4__boxed_1009_);
return v_res_1010_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_ctorElim___redArg(lean_object* v_k_1011_){
_start:
{
lean_inc(v_k_1011_);
return v_k_1011_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_ctorElim___redArg___boxed(lean_object* v_k_1012_){
_start:
{
lean_object* v_res_1013_; 
v_res_1013_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_ctorElim___redArg(v_k_1012_);
lean_dec(v_k_1012_);
return v_res_1013_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_ctorElim(lean_object* v_motive_1014_, lean_object* v_ctorIdx_1015_, uint8_t v_t_1016_, lean_object* v_h_1017_, lean_object* v_k_1018_){
_start:
{
lean_inc(v_k_1018_);
return v_k_1018_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_ctorElim___boxed(lean_object* v_motive_1019_, lean_object* v_ctorIdx_1020_, lean_object* v_t_1021_, lean_object* v_h_1022_, lean_object* v_k_1023_){
_start:
{
uint8_t v_t_boxed_1024_; lean_object* v_res_1025_; 
v_t_boxed_1024_ = lean_unbox(v_t_1021_);
v_res_1025_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_ctorElim(v_motive_1019_, v_ctorIdx_1020_, v_t_boxed_1024_, v_h_1022_, v_k_1023_);
lean_dec(v_k_1023_);
lean_dec(v_ctorIdx_1020_);
return v_res_1025_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_regular_elim___redArg(lean_object* v_regular_1026_){
_start:
{
lean_inc(v_regular_1026_);
return v_regular_1026_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_regular_elim___redArg___boxed(lean_object* v_regular_1027_){
_start:
{
lean_object* v_res_1028_; 
v_res_1028_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_regular_elim___redArg(v_regular_1027_);
lean_dec(v_regular_1027_);
return v_res_1028_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_regular_elim(lean_object* v_motive_1029_, uint8_t v_t_1030_, lean_object* v_h_1031_, lean_object* v_regular_1032_){
_start:
{
lean_inc(v_regular_1032_);
return v_regular_1032_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_regular_elim___boxed(lean_object* v_motive_1033_, lean_object* v_t_1034_, lean_object* v_h_1035_, lean_object* v_regular_1036_){
_start:
{
uint8_t v_t_boxed_1037_; lean_object* v_res_1038_; 
v_t_boxed_1037_ = lean_unbox(v_t_1034_);
v_res_1038_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_regular_elim(v_motive_1033_, v_t_boxed_1037_, v_h_1035_, v_regular_1036_);
lean_dec(v_regular_1036_);
return v_res_1038_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_lazy_elim___redArg(lean_object* v_lazy_1039_){
_start:
{
lean_inc(v_lazy_1039_);
return v_lazy_1039_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_lazy_elim___redArg___boxed(lean_object* v_lazy_1040_){
_start:
{
lean_object* v_res_1041_; 
v_res_1041_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_lazy_elim___redArg(v_lazy_1040_);
lean_dec(v_lazy_1040_);
return v_res_1041_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_lazy_elim(lean_object* v_motive_1042_, uint8_t v_t_1043_, lean_object* v_h_1044_, lean_object* v_lazy_1045_){
_start:
{
lean_inc(v_lazy_1045_);
return v_lazy_1045_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_lazy_elim___boxed(lean_object* v_motive_1046_, lean_object* v_t_1047_, lean_object* v_h_1048_, lean_object* v_lazy_1049_){
_start:
{
uint8_t v_t_boxed_1050_; lean_object* v_res_1051_; 
v_t_boxed_1050_ = lean_unbox(v_t_1047_);
v_res_1051_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_lazy_elim(v_motive_1046_, v_t_boxed_1050_, v_h_1048_, v_lazy_1049_);
lean_dec(v_lazy_1049_);
return v_res_1051_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_leftact_elim___redArg(lean_object* v_leftact_1052_){
_start:
{
lean_inc(v_leftact_1052_);
return v_leftact_1052_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_leftact_elim___redArg___boxed(lean_object* v_leftact_1053_){
_start:
{
lean_object* v_res_1054_; 
v_res_1054_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_leftact_elim___redArg(v_leftact_1053_);
lean_dec(v_leftact_1053_);
return v_res_1054_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_leftact_elim(lean_object* v_motive_1055_, uint8_t v_t_1056_, lean_object* v_h_1057_, lean_object* v_leftact_1058_){
_start:
{
lean_inc(v_leftact_1058_);
return v_leftact_1058_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_leftact_elim___boxed(lean_object* v_motive_1059_, lean_object* v_t_1060_, lean_object* v_h_1061_, lean_object* v_leftact_1062_){
_start:
{
uint8_t v_t_boxed_1063_; lean_object* v_res_1064_; 
v_t_boxed_1063_ = lean_unbox(v_t_1060_);
v_res_1064_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_leftact_elim(v_motive_1059_, v_t_boxed_1063_, v_h_1061_, v_leftact_1062_);
lean_dec(v_leftact_1062_);
return v_res_1064_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_rightact_elim___redArg(lean_object* v_rightact_1065_){
_start:
{
lean_inc(v_rightact_1065_);
return v_rightact_1065_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_rightact_elim___redArg___boxed(lean_object* v_rightact_1066_){
_start:
{
lean_object* v_res_1067_; 
v_res_1067_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_rightact_elim___redArg(v_rightact_1066_);
lean_dec(v_rightact_1066_);
return v_res_1067_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_rightact_elim(lean_object* v_motive_1068_, uint8_t v_t_1069_, lean_object* v_h_1070_, lean_object* v_rightact_1071_){
_start:
{
lean_inc(v_rightact_1071_);
return v_rightact_1071_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_rightact_elim___boxed(lean_object* v_motive_1072_, lean_object* v_t_1073_, lean_object* v_h_1074_, lean_object* v_rightact_1075_){
_start:
{
uint8_t v_t_boxed_1076_; lean_object* v_res_1077_; 
v_t_boxed_1076_ = lean_unbox(v_t_1073_);
v_res_1077_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_BinOpKind_rightact_elim(v_motive_1072_, v_t_boxed_1076_, v_h_1074_, v_rightact_1075_);
lean_dec(v_rightact_1075_);
return v_res_1077_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_instBEqBinOpKind_beq(uint8_t v_x_1078_, uint8_t v_y_1079_){
_start:
{
lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; uint8_t v___x_1084_; 
v___x_1080_ = lean_box(v_x_1078_);
v___x_1081_ = lean_obj_tag_nat(v___x_1080_);
lean_dec(v___x_1080_);
v___x_1082_ = lean_box(v_y_1079_);
v___x_1083_ = lean_obj_tag_nat(v___x_1082_);
lean_dec(v___x_1082_);
v___x_1084_ = lean_nat_dec_eq(v___x_1081_, v___x_1083_);
return v___x_1084_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_instBEqBinOpKind_beq___boxed(lean_object* v_x_1085_, lean_object* v_y_1086_){
_start:
{
uint8_t v_x_24__boxed_1087_; uint8_t v_y_25__boxed_1088_; uint8_t v_res_1089_; lean_object* v_r_1090_; 
v_x_24__boxed_1087_ = lean_unbox(v_x_1085_);
v_y_25__boxed_1088_ = lean_unbox(v_y_1086_);
v_res_1089_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_instBEqBinOpKind_beq(v_x_24__boxed_1087_, v_y_25__boxed_1088_);
v_r_1090_ = lean_box(v_res_1089_);
return v_r_1090_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_ctorIdx___impl(lean_object* v_x_1093_){
_start:
{
lean_object* v___x_1094_; 
v___x_1094_ = lean_obj_tag_nat(v_x_1093_);
return v___x_1094_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_ctorIdx___impl___boxed(lean_object* v_x_1095_){
_start:
{
lean_object* v_res_1096_; 
v_res_1096_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_ctorIdx___impl(v_x_1095_);
lean_dec_ref(v_x_1095_);
return v_res_1096_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_ctorElim___redArg(lean_object* v_t_1097_, lean_object* v_k_1098_){
_start:
{
switch(lean_ptr_tag(v_t_1097_))
{
case 1:
{
lean_object* v_ref_1099_; uint8_t v_kind_1100_; lean_object* v_f_1101_; lean_object* v_lhs_1102_; lean_object* v_rhs_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; 
v_ref_1099_ = lean_ctor_get(v_t_1097_, 0);
lean_inc(v_ref_1099_);
v_kind_1100_ = lean_ctor_get_uint8(v_t_1097_, sizeof(void*)*4);
v_f_1101_ = lean_ctor_get(v_t_1097_, 1);
lean_inc_ref(v_f_1101_);
v_lhs_1102_ = lean_ctor_get(v_t_1097_, 2);
lean_inc_ref(v_lhs_1102_);
v_rhs_1103_ = lean_ctor_get(v_t_1097_, 3);
lean_inc_ref(v_rhs_1103_);
lean_dec_ref_known(v_t_1097_, 4);
v___x_1104_ = lean_box(v_kind_1100_);
v___x_1105_ = lean_apply_5(v_k_1098_, v_ref_1099_, v___x_1104_, v_f_1101_, v_lhs_1102_, v_rhs_1103_);
return v___x_1105_;
}
case 3:
{
lean_object* v_macroName_1106_; lean_object* v_stx_1107_; lean_object* v_stx_x27_1108_; lean_object* v_nested_1109_; lean_object* v___x_1110_; 
v_macroName_1106_ = lean_ctor_get(v_t_1097_, 0);
lean_inc(v_macroName_1106_);
v_stx_1107_ = lean_ctor_get(v_t_1097_, 1);
lean_inc(v_stx_1107_);
v_stx_x27_1108_ = lean_ctor_get(v_t_1097_, 2);
lean_inc(v_stx_x27_1108_);
v_nested_1109_ = lean_ctor_get(v_t_1097_, 3);
lean_inc_ref(v_nested_1109_);
lean_dec_ref_known(v_t_1097_, 4);
v___x_1110_ = lean_apply_4(v_k_1098_, v_macroName_1106_, v_stx_1107_, v_stx_x27_1108_, v_nested_1109_);
return v___x_1110_;
}
default: 
{
lean_object* v_ref_1111_; lean_object* v_infoTrees_1112_; lean_object* v_val_1113_; lean_object* v___x_1114_; 
v_ref_1111_ = lean_ctor_get(v_t_1097_, 0);
lean_inc(v_ref_1111_);
v_infoTrees_1112_ = lean_ctor_get(v_t_1097_, 1);
lean_inc_ref(v_infoTrees_1112_);
v_val_1113_ = lean_ctor_get(v_t_1097_, 2);
lean_inc_ref(v_val_1113_);
lean_dec_ref(v_t_1097_);
v___x_1114_ = lean_apply_3(v_k_1098_, v_ref_1111_, v_infoTrees_1112_, v_val_1113_);
return v___x_1114_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_ctorElim(lean_object* v_motive_1115_, lean_object* v_ctorIdx_1116_, lean_object* v_t_1117_, lean_object* v_h_1118_, lean_object* v_k_1119_){
_start:
{
lean_object* v___x_1120_; 
v___x_1120_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_ctorElim___redArg(v_t_1117_, v_k_1119_);
return v___x_1120_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_ctorElim___boxed(lean_object* v_motive_1121_, lean_object* v_ctorIdx_1122_, lean_object* v_t_1123_, lean_object* v_h_1124_, lean_object* v_k_1125_){
_start:
{
lean_object* v_res_1126_; 
v_res_1126_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_ctorElim(v_motive_1121_, v_ctorIdx_1122_, v_t_1123_, v_h_1124_, v_k_1125_);
lean_dec(v_ctorIdx_1122_);
return v_res_1126_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_term_elim___redArg(lean_object* v_t_1127_, lean_object* v_term_1128_){
_start:
{
lean_object* v___x_1129_; 
v___x_1129_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_ctorElim___redArg(v_t_1127_, v_term_1128_);
return v___x_1129_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_term_elim(lean_object* v_motive_1130_, lean_object* v_t_1131_, lean_object* v_h_1132_, lean_object* v_term_1133_){
_start:
{
lean_object* v___x_1134_; 
v___x_1134_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_ctorElim___redArg(v_t_1131_, v_term_1133_);
return v___x_1134_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_binop_elim___redArg(lean_object* v_t_1135_, lean_object* v_binop_1136_){
_start:
{
lean_object* v___x_1137_; 
v___x_1137_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_ctorElim___redArg(v_t_1135_, v_binop_1136_);
return v___x_1137_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_binop_elim(lean_object* v_motive_1138_, lean_object* v_t_1139_, lean_object* v_h_1140_, lean_object* v_binop_1141_){
_start:
{
lean_object* v___x_1142_; 
v___x_1142_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_ctorElim___redArg(v_t_1139_, v_binop_1141_);
return v___x_1142_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_unop_elim___redArg(lean_object* v_t_1143_, lean_object* v_unop_1144_){
_start:
{
lean_object* v___x_1145_; 
v___x_1145_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_ctorElim___redArg(v_t_1143_, v_unop_1144_);
return v___x_1145_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_unop_elim(lean_object* v_motive_1146_, lean_object* v_t_1147_, lean_object* v_h_1148_, lean_object* v_unop_1149_){
_start:
{
lean_object* v___x_1150_; 
v___x_1150_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_ctorElim___redArg(v_t_1147_, v_unop_1149_);
return v___x_1150_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_macroExpansion_elim___redArg(lean_object* v_t_1151_, lean_object* v_macroExpansion_1152_){
_start:
{
lean_object* v___x_1153_; 
v___x_1153_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_ctorElim___redArg(v_t_1151_, v_macroExpansion_1152_);
return v___x_1153_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_macroExpansion_elim(lean_object* v_motive_1154_, lean_object* v_t_1155_, lean_object* v_h_1156_, lean_object* v_macroExpansion_1157_){
_start:
{
lean_object* v___x_1158_; 
v___x_1158_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_Tree_ctorElim___redArg(v_t_1155_, v_macroExpansion_1157_);
return v___x_1158_;
}
}
static lean_object* _init_l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; 
v___x_1159_ = lean_unsigned_to_nat(32u);
v___x_1160_ = lean_mk_empty_array_with_capacity(v___x_1159_);
v___x_1161_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1161_, 0, v___x_1160_);
return v___x_1161_;
}
}
static lean_object* _init_l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf_spec__0___redArg___closed__1(void){
_start:
{
size_t v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; 
v___x_1162_ = ((size_t)5ULL);
v___x_1163_ = lean_unsigned_to_nat(0u);
v___x_1164_ = lean_unsigned_to_nat(32u);
v___x_1165_ = lean_mk_empty_array_with_capacity(v___x_1164_);
v___x_1166_ = lean_obj_once(&l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf_spec__0___redArg___closed__0, &l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf_spec__0___redArg___closed__0);
v___x_1167_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1167_, 0, v___x_1166_);
lean_ctor_set(v___x_1167_, 1, v___x_1165_);
lean_ctor_set(v___x_1167_, 2, v___x_1163_);
lean_ctor_set(v___x_1167_, 3, v___x_1163_);
lean_ctor_set_usize(v___x_1167_, 4, v___x_1162_);
return v___x_1167_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf_spec__0___redArg(lean_object* v___y_1168_){
_start:
{
lean_object* v___x_1170_; lean_object* v_infoState_1171_; lean_object* v_trees_1172_; lean_object* v___x_1173_; lean_object* v_infoState_1174_; lean_object* v_env_1175_; lean_object* v_nextMacroScope_1176_; lean_object* v_ngen_1177_; lean_object* v_auxDeclNGen_1178_; lean_object* v_traceState_1179_; lean_object* v_cache_1180_; lean_object* v_recordedDeps_1181_; lean_object* v_messages_1182_; lean_object* v_snapshotTasks_1183_; lean_object* v___x_1185_; uint8_t v_isShared_1186_; uint8_t v_isSharedCheck_1204_; 
v___x_1170_ = lean_st_ref_get(v___y_1168_);
v_infoState_1171_ = lean_ctor_get(v___x_1170_, 8);
lean_inc_ref(v_infoState_1171_);
lean_dec(v___x_1170_);
v_trees_1172_ = lean_ctor_get(v_infoState_1171_, 2);
lean_inc_ref(v_trees_1172_);
lean_dec_ref(v_infoState_1171_);
v___x_1173_ = lean_st_ref_take(v___y_1168_);
v_infoState_1174_ = lean_ctor_get(v___x_1173_, 8);
v_env_1175_ = lean_ctor_get(v___x_1173_, 0);
v_nextMacroScope_1176_ = lean_ctor_get(v___x_1173_, 1);
v_ngen_1177_ = lean_ctor_get(v___x_1173_, 2);
v_auxDeclNGen_1178_ = lean_ctor_get(v___x_1173_, 3);
v_traceState_1179_ = lean_ctor_get(v___x_1173_, 4);
v_cache_1180_ = lean_ctor_get(v___x_1173_, 5);
v_recordedDeps_1181_ = lean_ctor_get(v___x_1173_, 6);
v_messages_1182_ = lean_ctor_get(v___x_1173_, 7);
v_snapshotTasks_1183_ = lean_ctor_get(v___x_1173_, 9);
v_isSharedCheck_1204_ = !lean_is_exclusive(v___x_1173_);
if (v_isSharedCheck_1204_ == 0)
{
v___x_1185_ = v___x_1173_;
v_isShared_1186_ = v_isSharedCheck_1204_;
goto v_resetjp_1184_;
}
else
{
lean_inc(v_snapshotTasks_1183_);
lean_inc(v_infoState_1174_);
lean_inc(v_messages_1182_);
lean_inc(v_recordedDeps_1181_);
lean_inc(v_cache_1180_);
lean_inc(v_traceState_1179_);
lean_inc(v_auxDeclNGen_1178_);
lean_inc(v_ngen_1177_);
lean_inc(v_nextMacroScope_1176_);
lean_inc(v_env_1175_);
lean_dec(v___x_1173_);
v___x_1185_ = lean_box(0);
v_isShared_1186_ = v_isSharedCheck_1204_;
goto v_resetjp_1184_;
}
v_resetjp_1184_:
{
uint8_t v_enabled_1187_; lean_object* v_assignment_1188_; lean_object* v_lazyAssignment_1189_; lean_object* v___x_1191_; uint8_t v_isShared_1192_; uint8_t v_isSharedCheck_1202_; 
v_enabled_1187_ = lean_ctor_get_uint8(v_infoState_1174_, sizeof(void*)*3);
v_assignment_1188_ = lean_ctor_get(v_infoState_1174_, 0);
v_lazyAssignment_1189_ = lean_ctor_get(v_infoState_1174_, 1);
v_isSharedCheck_1202_ = !lean_is_exclusive(v_infoState_1174_);
if (v_isSharedCheck_1202_ == 0)
{
lean_object* v_unused_1203_; 
v_unused_1203_ = lean_ctor_get(v_infoState_1174_, 2);
lean_dec(v_unused_1203_);
v___x_1191_ = v_infoState_1174_;
v_isShared_1192_ = v_isSharedCheck_1202_;
goto v_resetjp_1190_;
}
else
{
lean_inc(v_lazyAssignment_1189_);
lean_inc(v_assignment_1188_);
lean_dec(v_infoState_1174_);
v___x_1191_ = lean_box(0);
v_isShared_1192_ = v_isSharedCheck_1202_;
goto v_resetjp_1190_;
}
v_resetjp_1190_:
{
lean_object* v___x_1193_; lean_object* v___x_1195_; 
v___x_1193_ = lean_obj_once(&l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf_spec__0___redArg___closed__1, &l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf_spec__0___redArg___closed__1_once, _init_l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf_spec__0___redArg___closed__1);
if (v_isShared_1192_ == 0)
{
lean_ctor_set(v___x_1191_, 2, v___x_1193_);
v___x_1195_ = v___x_1191_;
goto v_reusejp_1194_;
}
else
{
lean_object* v_reuseFailAlloc_1201_; 
v_reuseFailAlloc_1201_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1201_, 0, v_assignment_1188_);
lean_ctor_set(v_reuseFailAlloc_1201_, 1, v_lazyAssignment_1189_);
lean_ctor_set(v_reuseFailAlloc_1201_, 2, v___x_1193_);
lean_ctor_set_uint8(v_reuseFailAlloc_1201_, sizeof(void*)*3, v_enabled_1187_);
v___x_1195_ = v_reuseFailAlloc_1201_;
goto v_reusejp_1194_;
}
v_reusejp_1194_:
{
lean_object* v___x_1197_; 
if (v_isShared_1186_ == 0)
{
lean_ctor_set(v___x_1185_, 8, v___x_1195_);
v___x_1197_ = v___x_1185_;
goto v_reusejp_1196_;
}
else
{
lean_object* v_reuseFailAlloc_1200_; 
v_reuseFailAlloc_1200_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1200_, 0, v_env_1175_);
lean_ctor_set(v_reuseFailAlloc_1200_, 1, v_nextMacroScope_1176_);
lean_ctor_set(v_reuseFailAlloc_1200_, 2, v_ngen_1177_);
lean_ctor_set(v_reuseFailAlloc_1200_, 3, v_auxDeclNGen_1178_);
lean_ctor_set(v_reuseFailAlloc_1200_, 4, v_traceState_1179_);
lean_ctor_set(v_reuseFailAlloc_1200_, 5, v_cache_1180_);
lean_ctor_set(v_reuseFailAlloc_1200_, 6, v_recordedDeps_1181_);
lean_ctor_set(v_reuseFailAlloc_1200_, 7, v_messages_1182_);
lean_ctor_set(v_reuseFailAlloc_1200_, 8, v___x_1195_);
lean_ctor_set(v_reuseFailAlloc_1200_, 9, v_snapshotTasks_1183_);
v___x_1197_ = v_reuseFailAlloc_1200_;
goto v_reusejp_1196_;
}
v_reusejp_1196_:
{
lean_object* v___x_1198_; uint8_t v_tag_1199_; 
v___x_1198_ = lean_st_ref_put(v___y_1168_, v___x_1197_);
v_tag_1199_ = 0;
struct lean_results_1 _res = {v_trees_1172_, v_tag_1199_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf_spec__0___redArg___boxed(lean_object* v___y_1205_, lean_object* v___y_1206_){
_start:
{
lean_object* v_res_1207_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf_spec__0___redArg(v___y_1205_);
v_res_1207_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1207_, 0, _res.v0);
}
lean_dec(v___y_1205_);
return v_res_1207_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf_spec__0(lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_){
_start:
{
return l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf_spec__0___redArg(v___y_1213_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf_spec__0___boxed(lean_object* v___y_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_){
_start:
{
lean_object* v_res_1224_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf_spec__0(v___y_1217_, v___y_1218_, v___y_1219_, v___y_1220_, v___y_1221_, v___y_1222_);
v_res_1224_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1224_, 0, _res.v0);
}
lean_dec(v___y_1222_);
lean_dec_ref(v___y_1221_);
lean_dec(v___y_1220_);
lean_dec_ref(v___y_1219_);
lean_dec(v___y_1218_);
lean_dec_ref(v___y_1217_);
return v_res_1224_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf(lean_object* v_s_1225_, lean_object* v_a_1226_, lean_object* v_a_1227_, lean_object* v_a_1228_, lean_object* v_a_1229_, lean_object* v_a_1230_, lean_object* v_a_1231_){
_start:
{
lean_object* v___x_1233_; uint8_t v___x_1234_; lean_object* v___y_1235_; uint8_t v___y_1236_; 
v___x_1233_ = lean_box(0);
v___x_1234_ = 1;
lean_inc(v_s_1225_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_elabTerm(v_s_1225_, v___x_1233_, v___x_1234_, v___x_1234_, v_a_1226_, v_a_1227_, v_a_1228_, v_a_1229_, v_a_1230_, v_a_1231_);
v___y_1235_ = _res.v0;
v___y_1236_ = _res.v1;
}
if (v___y_1236_ == 0)
{
lean_object* v___y_1237_; uint8_t v___y_1238_; lean_object* v___x_1239_; uint8_t v_tag_1240_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf_spec__0___redArg(v_a_1231_);
v___y_1237_ = _res.v0;
v___y_1238_ = _res.v1;
}
v___x_1239_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1239_, 0, v_s_1225_);
lean_ctor_set(v___x_1239_, 1, v___y_1237_);
lean_ctor_set(v___x_1239_, 2, v___y_1235_);
v_tag_1240_ = 0;
struct lean_results_1 _res = {v___x_1239_, v_tag_1240_};
return _res;
}
else
{
uint8_t v_tag_1241_; 
lean_dec(v_s_1225_);
v_tag_1241_ = 1;
struct lean_results_1 _res = {v___y_1235_, v_tag_1241_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf___boxed(lean_object* v_s_1242_, lean_object* v_a_1243_, lean_object* v_a_1244_, lean_object* v_a_1245_, lean_object* v_a_1246_, lean_object* v_a_1247_, lean_object* v_a_1248_, lean_object* v_a_1249_){
_start:
{
lean_object* v_res_1250_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf(v_s_1242_, v_a_1243_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_);
v_res_1250_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1250_, 0, _res.v0);
}
lean_dec(v_a_1248_);
lean_dec_ref(v_a_1247_);
lean_dec(v_a_1246_);
lean_dec_ref(v_a_1245_);
lean_dec(v_a_1244_);
lean_dec_ref(v_a_1243_);
return v_res_1250_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withPushMacroExpansionStack___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go_spec__0___redArg(lean_object* v_beforeStx_1251_, lean_object* v_afterStx_1252_, lean_object* v_x_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_, lean_object* v___y_1256_, lean_object* v___y_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_){
_start:
{
lean_object* v_declName_x3f_1261_; lean_object* v_macroStack_1262_; uint8_t v_mayPostpone_1263_; uint8_t v_errToSorry_1264_; lean_object* v_autoBoundImplicitContext_1265_; lean_object* v_autoBoundImplicitForbidden_1266_; lean_object* v_sectionVars_1267_; lean_object* v_sectionFVars_1268_; uint8_t v_implicitLambda_1269_; uint8_t v_heedElabAsElim_1270_; uint8_t v_isNoncomputableSection_1271_; uint8_t v_isMetaSection_1272_; uint8_t v_ignoreTCFailures_1273_; uint8_t v_inPattern_1274_; lean_object* v_tacSnap_x3f_1275_; uint8_t v_saveRecAppSyntax_1276_; uint8_t v_holesAsSyntheticOpaque_1277_; lean_object* v_fixedTermElabs_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; 
v_declName_x3f_1261_ = lean_ctor_get(v___y_1254_, 0);
v_macroStack_1262_ = lean_ctor_get(v___y_1254_, 1);
v_mayPostpone_1263_ = lean_ctor_get_uint8(v___y_1254_, sizeof(void*)*8);
v_errToSorry_1264_ = lean_ctor_get_uint8(v___y_1254_, sizeof(void*)*8 + 1);
v_autoBoundImplicitContext_1265_ = lean_ctor_get(v___y_1254_, 2);
v_autoBoundImplicitForbidden_1266_ = lean_ctor_get(v___y_1254_, 3);
v_sectionVars_1267_ = lean_ctor_get(v___y_1254_, 4);
v_sectionFVars_1268_ = lean_ctor_get(v___y_1254_, 5);
v_implicitLambda_1269_ = lean_ctor_get_uint8(v___y_1254_, sizeof(void*)*8 + 2);
v_heedElabAsElim_1270_ = lean_ctor_get_uint8(v___y_1254_, sizeof(void*)*8 + 3);
v_isNoncomputableSection_1271_ = lean_ctor_get_uint8(v___y_1254_, sizeof(void*)*8 + 4);
v_isMetaSection_1272_ = lean_ctor_get_uint8(v___y_1254_, sizeof(void*)*8 + 5);
v_ignoreTCFailures_1273_ = lean_ctor_get_uint8(v___y_1254_, sizeof(void*)*8 + 6);
v_inPattern_1274_ = lean_ctor_get_uint8(v___y_1254_, sizeof(void*)*8 + 7);
v_tacSnap_x3f_1275_ = lean_ctor_get(v___y_1254_, 6);
v_saveRecAppSyntax_1276_ = lean_ctor_get_uint8(v___y_1254_, sizeof(void*)*8 + 8);
v_holesAsSyntheticOpaque_1277_ = lean_ctor_get_uint8(v___y_1254_, sizeof(void*)*8 + 9);
v_fixedTermElabs_1278_ = lean_ctor_get(v___y_1254_, 7);
v___x_1279_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1279_, 0, v_beforeStx_1251_);
lean_ctor_set(v___x_1279_, 1, v_afterStx_1252_);
lean_inc(v_macroStack_1262_);
v___x_1280_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1280_, 0, v___x_1279_);
lean_ctor_set(v___x_1280_, 1, v_macroStack_1262_);
lean_inc_ref(v_fixedTermElabs_1278_);
lean_inc(v_tacSnap_x3f_1275_);
lean_inc(v_sectionFVars_1268_);
lean_inc(v_sectionVars_1267_);
lean_inc_ref(v_autoBoundImplicitForbidden_1266_);
lean_inc(v_autoBoundImplicitContext_1265_);
lean_inc(v_declName_x3f_1261_);
v___x_1281_ = lean_alloc_ctor(0, 8, 10);
lean_ctor_set(v___x_1281_, 0, v_declName_x3f_1261_);
lean_ctor_set(v___x_1281_, 1, v___x_1280_);
lean_ctor_set(v___x_1281_, 2, v_autoBoundImplicitContext_1265_);
lean_ctor_set(v___x_1281_, 3, v_autoBoundImplicitForbidden_1266_);
lean_ctor_set(v___x_1281_, 4, v_sectionVars_1267_);
lean_ctor_set(v___x_1281_, 5, v_sectionFVars_1268_);
lean_ctor_set(v___x_1281_, 6, v_tacSnap_x3f_1275_);
lean_ctor_set(v___x_1281_, 7, v_fixedTermElabs_1278_);
lean_ctor_set_uint8(v___x_1281_, sizeof(void*)*8, v_mayPostpone_1263_);
lean_ctor_set_uint8(v___x_1281_, sizeof(void*)*8 + 1, v_errToSorry_1264_);
lean_ctor_set_uint8(v___x_1281_, sizeof(void*)*8 + 2, v_implicitLambda_1269_);
lean_ctor_set_uint8(v___x_1281_, sizeof(void*)*8 + 3, v_heedElabAsElim_1270_);
lean_ctor_set_uint8(v___x_1281_, sizeof(void*)*8 + 4, v_isNoncomputableSection_1271_);
lean_ctor_set_uint8(v___x_1281_, sizeof(void*)*8 + 5, v_isMetaSection_1272_);
lean_ctor_set_uint8(v___x_1281_, sizeof(void*)*8 + 6, v_ignoreTCFailures_1273_);
lean_ctor_set_uint8(v___x_1281_, sizeof(void*)*8 + 7, v_inPattern_1274_);
lean_ctor_set_uint8(v___x_1281_, sizeof(void*)*8 + 8, v_saveRecAppSyntax_1276_);
lean_ctor_set_uint8(v___x_1281_, sizeof(void*)*8 + 9, v_holesAsSyntheticOpaque_1277_);
lean_inc(v___y_1259_);
lean_inc_ref(v___y_1258_);
lean_inc(v___y_1257_);
lean_inc_ref(v___y_1256_);
lean_inc(v___y_1255_);
v___x_1282_ = lean_apply_7(v_x_1253_, v___x_1281_, v___y_1255_, v___y_1256_, v___y_1257_, v___y_1258_, v___y_1259_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1282_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1282_);
lean_dec_ref(v___x_1282_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withPushMacroExpansionStack___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go_spec__0___redArg___boxed(lean_object* v_beforeStx_1283_, lean_object* v_afterStx_1284_, lean_object* v_x_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_){
_start:
{
lean_object* v_res_1293_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_withPushMacroExpansionStack___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go_spec__0___redArg(v_beforeStx_1283_, v_afterStx_1284_, v_x_1285_, v___y_1286_, v___y_1287_, v___y_1288_, v___y_1289_, v___y_1290_, v___y_1291_);
v_res_1293_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1293_, 0, _res.v0);
}
lean_dec(v___y_1291_);
lean_dec_ref(v___y_1290_);
lean_dec(v___y_1289_);
lean_dec_ref(v___y_1288_);
lean_dec(v___y_1287_);
lean_dec_ref(v___y_1286_);
return v_res_1293_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withPushMacroExpansionStack___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go_spec__0(lean_object* v_00_u03b1_1294_, lean_object* v_beforeStx_1295_, lean_object* v_afterStx_1296_, lean_object* v_x_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_){
_start:
{
return l_Lean_Elab_Term_withPushMacroExpansionStack___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go_spec__0___redArg(v_beforeStx_1295_, v_afterStx_1296_, v_x_1297_, v___y_1298_, v___y_1299_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withPushMacroExpansionStack___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go_spec__0___boxed(lean_object* v_00_u03b1_1307_, lean_object* v_beforeStx_1308_, lean_object* v_afterStx_1309_, lean_object* v_x_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_){
_start:
{
lean_object* v_res_1318_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_withPushMacroExpansionStack___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go_spec__0(v_00_u03b1_1307_, v_beforeStx_1308_, v_afterStx_1309_, v_x_1310_, v___y_1311_, v___y_1312_, v___y_1313_, v___y_1314_, v___y_1315_, v___y_1316_);
v_res_1318_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1318_, 0, _res.v0);
}
lean_dec(v___y_1316_);
lean_dec_ref(v___y_1315_);
lean_dec(v___y_1314_);
lean_dec_ref(v___y_1313_);
lean_dec(v___y_1312_);
lean_dec_ref(v___y_1311_);
return v_res_1318_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___lam__0(lean_object* v_s_1319_, lean_object* v___x_1320_, lean_object* v_fst_1321_, lean_object* v_snd_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_){
_start:
{
lean_object* v___y_1330_; uint8_t v___y_1331_; 
lean_inc(v_s_1319_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_withDeprecationContextForSyntax___redArg(v_s_1319_, v___x_1320_, v___y_1323_, v___y_1324_, v___y_1325_, v___y_1326_, v___y_1327_, v___y_1328_);
v___y_1330_ = _res.v0;
v___y_1331_ = _res.v1;
}
if (v___y_1331_ == 0)
{
lean_object* v___x_1332_; uint8_t v_tag_1333_; 
v___x_1332_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1332_, 0, v_fst_1321_);
lean_ctor_set(v___x_1332_, 1, v_s_1319_);
lean_ctor_set(v___x_1332_, 2, v_snd_1322_);
lean_ctor_set(v___x_1332_, 3, v___y_1330_);
v_tag_1333_ = 0;
struct lean_results_1 _res = {v___x_1332_, v_tag_1333_};
return _res;
}
else
{
lean_dec(v_snd_1322_);
lean_dec(v_fst_1321_);
lean_dec(v_s_1319_);
struct lean_results_1 _res = {v___y_1330_, v___y_1331_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___lam__0___boxed(lean_object* v_s_1334_, lean_object* v___x_1335_, lean_object* v_fst_1336_, lean_object* v_snd_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_, lean_object* v___y_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_){
_start:
{
lean_object* v_res_1345_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___lam__0(v_s_1334_, v___x_1335_, v_fst_1336_, v_snd_1337_, v___y_1338_, v___y_1339_, v___y_1340_, v___y_1341_, v___y_1342_, v___y_1343_);
v_res_1345_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1345_, 0, _res.v0);
}
lean_dec(v___y_1343_);
lean_dec_ref(v___y_1342_);
lean_dec(v___y_1341_);
lean_dec_ref(v___y_1340_);
lean_dec(v___y_1339_);
lean_dec_ref(v___y_1338_);
return v_res_1345_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_1346_; 
v___x_1346_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1346_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_1347_; lean_object* v___x_1348_; 
v___x_1347_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__0);
v___x_1348_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1348_, 0, v___x_1347_);
return v___x_1348_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__2(void){
_start:
{
lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; 
v___x_1349_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__1);
v___x_1350_ = lean_unsigned_to_nat(0u);
v___x_1351_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1351_, 0, v___x_1350_);
lean_ctor_set(v___x_1351_, 1, v___x_1350_);
lean_ctor_set(v___x_1351_, 2, v___x_1350_);
lean_ctor_set(v___x_1351_, 3, v___x_1350_);
lean_ctor_set(v___x_1351_, 4, v___x_1349_);
lean_ctor_set(v___x_1351_, 5, v___x_1349_);
lean_ctor_set(v___x_1351_, 6, v___x_1349_);
lean_ctor_set(v___x_1351_, 7, v___x_1349_);
lean_ctor_set(v___x_1351_, 8, v___x_1349_);
lean_ctor_set(v___x_1351_, 9, v___x_1349_);
lean_ctor_set(v___x_1351_, 10, v___x_1349_);
return v___x_1351_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__3(void){
_start:
{
lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; 
v___x_1352_ = lean_unsigned_to_nat(32u);
v___x_1353_ = lean_mk_empty_array_with_capacity(v___x_1352_);
v___x_1354_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1354_, 0, v___x_1353_);
return v___x_1354_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__4(void){
_start:
{
size_t v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; 
v___x_1355_ = ((size_t)5ULL);
v___x_1356_ = lean_unsigned_to_nat(0u);
v___x_1357_ = lean_unsigned_to_nat(32u);
v___x_1358_ = lean_mk_empty_array_with_capacity(v___x_1357_);
v___x_1359_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__3);
v___x_1360_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1360_, 0, v___x_1359_);
lean_ctor_set(v___x_1360_, 1, v___x_1358_);
lean_ctor_set(v___x_1360_, 2, v___x_1356_);
lean_ctor_set(v___x_1360_, 3, v___x_1356_);
lean_ctor_set_usize(v___x_1360_, 4, v___x_1355_);
return v___x_1360_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__5(void){
_start:
{
lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; 
v___x_1361_ = lean_box(1);
v___x_1362_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__4);
v___x_1363_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__1);
v___x_1364_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1364_, 0, v___x_1363_);
lean_ctor_set(v___x_1364_, 1, v___x_1362_);
lean_ctor_set(v___x_1364_, 2, v___x_1361_);
return v___x_1364_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__7(void){
_start:
{
lean_object* v___x_1366_; lean_object* v___x_1367_; 
v___x_1366_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__6));
v___x_1367_ = l_Lean_stringToMessageData(v___x_1366_);
return v___x_1367_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__9(void){
_start:
{
lean_object* v___x_1369_; lean_object* v___x_1370_; 
v___x_1369_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__8));
v___x_1370_ = l_Lean_stringToMessageData(v___x_1369_);
return v___x_1370_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__11(void){
_start:
{
lean_object* v___x_1372_; lean_object* v___x_1373_; 
v___x_1372_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__10));
v___x_1373_ = l_Lean_stringToMessageData(v___x_1372_);
return v___x_1373_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__13(void){
_start:
{
lean_object* v___x_1375_; lean_object* v___x_1376_; 
v___x_1375_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__12));
v___x_1376_ = l_Lean_stringToMessageData(v___x_1375_);
return v___x_1376_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__15(void){
_start:
{
lean_object* v___x_1378_; lean_object* v___x_1379_; 
v___x_1378_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__14));
v___x_1379_ = l_Lean_stringToMessageData(v___x_1378_);
return v___x_1379_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__17(void){
_start:
{
lean_object* v___x_1381_; lean_object* v___x_1382_; 
v___x_1381_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__16));
v___x_1382_ = l_Lean_stringToMessageData(v___x_1381_);
return v___x_1382_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__19(void){
_start:
{
lean_object* v___x_1384_; lean_object* v___x_1385_; 
v___x_1384_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__18));
v___x_1385_ = l_Lean_stringToMessageData(v___x_1384_);
return v___x_1385_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__21(void){
_start:
{
lean_object* v___x_1387_; lean_object* v___x_1388_; 
v___x_1387_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__20));
v___x_1388_ = l_Lean_stringToMessageData(v___x_1387_);
return v___x_1388_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__23(void){
_start:
{
lean_object* v___x_1390_; lean_object* v___x_1391_; 
v___x_1390_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__22));
v___x_1391_ = l_Lean_stringToMessageData(v___x_1390_);
return v___x_1391_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__25(void){
_start:
{
lean_object* v___x_1393_; lean_object* v___x_1394_; 
v___x_1393_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__24));
v___x_1394_ = l_Lean_stringToMessageData(v___x_1393_);
return v___x_1394_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__27(void){
_start:
{
lean_object* v___x_1396_; lean_object* v___x_1397_; 
v___x_1396_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__26));
v___x_1397_ = l_Lean_stringToMessageData(v___x_1396_);
return v___x_1397_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg(lean_object* v_msg_1398_, lean_object* v_declHint_1399_, lean_object* v___y_1400_){
_start:
{
lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v_env_1404_; uint8_t v___x_1405_; 
v___x_1402_ = lean_box(0);
v___x_1403_ = lean_st_ref_get(v___y_1400_);
v_env_1404_ = lean_ctor_get(v___x_1403_, 0);
lean_inc_ref(v_env_1404_);
lean_dec(v___x_1403_);
v___x_1405_ = l_Lean_Name_isAnonymous(v_declHint_1399_);
if (v___x_1405_ == 0)
{
uint8_t v_isExporting_1406_; 
v_isExporting_1406_ = lean_ctor_get_uint8(v_env_1404_, sizeof(void*)*13);
if (v_isExporting_1406_ == 0)
{
uint8_t v_tag_1407_; 
lean_dec_ref(v_env_1404_);
lean_dec(v_declHint_1399_);
v_tag_1407_ = 0;
struct lean_results_1 _res = {v_msg_1398_, v_tag_1407_};
return _res;
}
else
{
lean_object* v___x_1408_; uint8_t v___x_1409_; 
lean_inc_ref(v_env_1404_);
v___x_1408_ = l_Lean_Environment_setExporting(v_env_1404_, v___x_1405_);
v___x_1409_ = l_Lean_Environment_contains(v___x_1408_, v_declHint_1399_, v_isExporting_1406_);
if (v___x_1409_ == 0)
{
uint8_t v_tag_1410_; 
lean_dec_ref(v___x_1408_);
lean_dec_ref(v_env_1404_);
lean_dec(v_declHint_1399_);
v_tag_1410_ = 0;
struct lean_results_1 _res = {v_msg_1398_, v_tag_1410_};
return _res;
}
else
{
lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v_c_1416_; lean_object* v___x_1417_; 
v___x_1411_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__2);
v___x_1412_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__5);
v___x_1413_ = l_Lean_Options_empty;
lean_inc_ref(v___x_1408_);
v___x_1414_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1414_, 0, v___x_1408_);
lean_ctor_set(v___x_1414_, 1, v___x_1411_);
lean_ctor_set(v___x_1414_, 2, v___x_1412_);
lean_ctor_set(v___x_1414_, 3, v___x_1413_);
lean_inc(v_declHint_1399_);
v___x_1415_ = l_Lean_MessageData_ofConstName(v_declHint_1399_, v___x_1405_);
v_c_1416_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_1416_, 0, v___x_1414_);
lean_ctor_set(v_c_1416_, 1, v___x_1415_);
v___x_1417_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_1408_, v_declHint_1399_);
lean_dec_ref(v___x_1408_);
if (!lean_is_scalar(v___x_1417_))
{
lean_object* v_val_1425_; lean_object* v___x_1426_; lean_object* v_modules_1427_; lean_object* v_moduleNames_1428_; lean_object* v_mod_1429_; uint8_t v___x_1442_; 
v_val_1425_ = lean_ctor_get(v___x_1417_, 0);
lean_inc(v_val_1425_);
lean_dec_ref_known(v___x_1417_, 1);
v___x_1426_ = l_Lean_Environment_header(v_env_1404_);
lean_dec_ref(v_env_1404_);
v_modules_1427_ = lean_ctor_get(v___x_1426_, 3);
lean_inc_ref(v_modules_1427_);
v_moduleNames_1428_ = lean_ctor_get(v___x_1426_, 4);
lean_inc_ref(v_moduleNames_1428_);
lean_dec_ref(v___x_1426_);
v_mod_1429_ = lean_array_get(v___x_1402_, v_moduleNames_1428_, v_val_1425_);
lean_dec_ref(v_moduleNames_1428_);
v___x_1442_ = l_Lean_isPrivateName(v_declHint_1399_);
lean_dec(v_declHint_1399_);
if (v___x_1442_ == 0)
{
lean_object* v___x_1443_; uint8_t v___x_1444_; 
v___x_1443_ = lean_array_get_size(v_modules_1427_);
v___x_1444_ = lean_nat_dec_lt(v_val_1425_, v___x_1443_);
if (v___x_1444_ == 0)
{
lean_dec_ref(v_modules_1427_);
lean_dec(v_val_1425_);
goto v___jp_1430_;
}
else
{
lean_object* v___x_1445_; lean_object* v_toImport_1446_; uint8_t v_isExported_1447_; 
v___x_1445_ = lean_array_fget(v_modules_1427_, v_val_1425_);
lean_dec(v_val_1425_);
lean_dec_ref(v_modules_1427_);
v_toImport_1446_ = lean_ctor_get(v___x_1445_, 0);
lean_inc_ref(v_toImport_1446_);
lean_dec(v___x_1445_);
v_isExported_1447_ = lean_ctor_get_uint8(v_toImport_1446_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1446_);
if (v_isExported_1447_ == 0)
{
goto v___jp_1430_;
}
else
{
lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; uint8_t v_tag_1461_; 
v___x_1448_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__17);
v___x_1449_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1449_, 0, v___x_1448_);
lean_ctor_set(v___x_1449_, 1, v_c_1416_);
v___x_1450_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__19);
v___x_1451_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1451_, 0, v___x_1449_);
lean_ctor_set(v___x_1451_, 1, v___x_1450_);
v___x_1452_ = l_Lean_MessageData_ofName(v_mod_1429_);
lean_inc_ref(v___x_1452_);
v___x_1453_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1453_, 0, v___x_1451_);
lean_ctor_set(v___x_1453_, 1, v___x_1452_);
v___x_1454_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__21);
v___x_1455_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1455_, 0, v___x_1453_);
lean_ctor_set(v___x_1455_, 1, v___x_1454_);
v___x_1456_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1456_, 0, v___x_1455_);
lean_ctor_set(v___x_1456_, 1, v___x_1452_);
v___x_1457_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__23);
v___x_1458_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1458_, 0, v___x_1456_);
lean_ctor_set(v___x_1458_, 1, v___x_1457_);
v___x_1459_ = l_Lean_MessageData_note(v___x_1458_);
v___x_1460_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1460_, 0, v_msg_1398_);
lean_ctor_set(v___x_1460_, 1, v___x_1459_);
v_tag_1461_ = 0;
struct lean_results_1 _res = {v___x_1460_, v_tag_1461_};
return _res;
}
}
}
else
{
lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; uint8_t v_tag_1472_; 
lean_dec_ref(v_modules_1427_);
lean_dec(v_val_1425_);
v___x_1462_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__7);
v___x_1463_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1463_, 0, v___x_1462_);
lean_ctor_set(v___x_1463_, 1, v_c_1416_);
v___x_1464_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__25);
v___x_1465_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1465_, 0, v___x_1463_);
lean_ctor_set(v___x_1465_, 1, v___x_1464_);
v___x_1466_ = l_Lean_MessageData_ofName(v_mod_1429_);
v___x_1467_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1467_, 0, v___x_1465_);
lean_ctor_set(v___x_1467_, 1, v___x_1466_);
v___x_1468_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__27);
v___x_1469_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1469_, 0, v___x_1467_);
lean_ctor_set(v___x_1469_, 1, v___x_1468_);
v___x_1470_ = l_Lean_MessageData_note(v___x_1469_);
v___x_1471_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1471_, 0, v_msg_1398_);
lean_ctor_set(v___x_1471_, 1, v___x_1470_);
v_tag_1472_ = 0;
struct lean_results_1 _res = {v___x_1471_, v_tag_1472_};
return _res;
}
v___jp_1430_:
{
lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; uint8_t v_tag_1441_; 
v___x_1431_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__11);
v___x_1432_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1432_, 0, v___x_1431_);
lean_ctor_set(v___x_1432_, 1, v_c_1416_);
v___x_1433_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__13);
v___x_1434_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1434_, 0, v___x_1432_);
lean_ctor_set(v___x_1434_, 1, v___x_1433_);
v___x_1435_ = l_Lean_MessageData_ofName(v_mod_1429_);
v___x_1436_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1436_, 0, v___x_1434_);
lean_ctor_set(v___x_1436_, 1, v___x_1435_);
v___x_1437_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__15);
v___x_1438_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1438_, 0, v___x_1436_);
lean_ctor_set(v___x_1438_, 1, v___x_1437_);
v___x_1439_ = l_Lean_MessageData_note(v___x_1438_);
v___x_1440_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1440_, 0, v_msg_1398_);
lean_ctor_set(v___x_1440_, 1, v___x_1439_);
v_tag_1441_ = 0;
struct lean_results_1 _res = {v___x_1440_, v_tag_1441_};
return _res;
}
}
else
{
lean_object* v___x_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; uint8_t v_tag_1424_; 
lean_dec_ref(v_env_1404_);
lean_dec(v_declHint_1399_);
v___x_1418_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__7);
v___x_1419_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1419_, 0, v___x_1418_);
lean_ctor_set(v___x_1419_, 1, v_c_1416_);
v___x_1420_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__9);
v___x_1421_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1421_, 0, v___x_1419_);
lean_ctor_set(v___x_1421_, 1, v___x_1420_);
v___x_1422_ = l_Lean_MessageData_note(v___x_1421_);
v___x_1423_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1423_, 0, v_msg_1398_);
lean_ctor_set(v___x_1423_, 1, v___x_1422_);
v_tag_1424_ = 0;
struct lean_results_1 _res = {v___x_1423_, v_tag_1424_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1473_; 
lean_dec_ref(v_env_1404_);
lean_dec(v_declHint_1399_);
v_tag_1473_ = 0;
struct lean_results_1 _res = {v_msg_1398_, v_tag_1473_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___boxed(lean_object* v_msg_1474_, lean_object* v_declHint_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_){
_start:
{
lean_object* v_res_1478_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg(v_msg_1474_, v_declHint_1475_, v___y_1476_);
v_res_1478_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1478_, 0, _res.v0);
}
lean_dec(v___y_1476_);
return v_res_1478_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4(lean_object* v_msg_1479_, lean_object* v_declHint_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_, lean_object* v___y_1486_){
_start:
{
lean_object* v___y_1488_; uint8_t v___y_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; uint8_t v_tag_1492_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg(v_msg_1479_, v_declHint_1480_, v___y_1486_);
v___y_1488_ = _res.v0;
v___y_1489_ = _res.v1;
}
v___x_1490_ = l_Lean_unknownIdentifierMessageTag;
v___x_1491_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1491_, 0, v___x_1490_);
lean_ctor_set(v___x_1491_, 1, v___y_1488_);
v_tag_1492_ = 0;
struct lean_results_1 _res = {v___x_1491_, v_tag_1492_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4___boxed(lean_object* v_msg_1493_, lean_object* v_declHint_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_){
_start:
{
lean_object* v_res_1502_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4(v_msg_1493_, v_declHint_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_, v___y_1499_, v___y_1500_);
v_res_1502_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1502_, 0, _res.v0);
}
lean_dec(v___y_1500_);
lean_dec_ref(v___y_1499_);
lean_dec(v___y_1498_);
lean_dec_ref(v___y_1497_);
lean_dec(v___y_1496_);
lean_dec_ref(v___y_1495_);
return v_res_1502_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__5___redArg(lean_object* v_ref_1503_, lean_object* v_msg_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_){
_start:
{
lean_object* v_toCold_1512_; lean_object* v_currRecDepth_1513_; lean_object* v_ref_1514_; uint16_t v_optionFlags_1515_; uint8_t v_suppressElabErrors_1516_; uint8_t v_checkDeprecated_1517_; uint8_t v_isRecordingDeps_1518_; lean_object* v_ref_1519_; lean_object* v___x_1520_; lean_object* v___y_1521_; uint8_t v___y_1522_; 
v_toCold_1512_ = lean_ctor_get(v___y_1509_, 0);
v_currRecDepth_1513_ = lean_ctor_get(v___y_1509_, 1);
v_ref_1514_ = lean_ctor_get(v___y_1509_, 2);
v_optionFlags_1515_ = lean_ctor_get_uint16(v___y_1509_, sizeof(void*)*3);
v_suppressElabErrors_1516_ = lean_ctor_get_uint8(v___y_1509_, sizeof(void*)*3 + 2);
v_checkDeprecated_1517_ = lean_ctor_get_uint8(v___y_1509_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1518_ = lean_ctor_get_uint8(v___y_1509_, sizeof(void*)*3 + 4);
v_ref_1519_ = l_Lean_replaceRef(v_ref_1503_, v_ref_1514_);
lean_inc(v_currRecDepth_1513_);
lean_inc_ref(v_toCold_1512_);
v___x_1520_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1520_, 0, v_toCold_1512_);
lean_ctor_set(v___x_1520_, 1, v_currRecDepth_1513_);
lean_ctor_set(v___x_1520_, 2, v_ref_1519_);
lean_ctor_set_uint16(v___x_1520_, sizeof(void*)*3, v_optionFlags_1515_);
lean_ctor_set_uint8(v___x_1520_, sizeof(void*)*3 + 2, v_suppressElabErrors_1516_);
lean_ctor_set_uint8(v___x_1520_, sizeof(void*)*3 + 3, v_checkDeprecated_1517_);
lean_ctor_set_uint8(v___x_1520_, sizeof(void*)*3 + 4, v_isRecordingDeps_1518_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0___redArg(v_msg_1504_, v___y_1505_, v___y_1506_, v___y_1507_, v___y_1508_, v___x_1520_, v___y_1510_);
v___y_1521_ = _res.v0;
v___y_1522_ = _res.v1;
}
lean_dec_ref_known(v___x_1520_, 3);
struct lean_results_1 _res = {v___y_1521_, v___y_1522_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__5___redArg___boxed(lean_object* v_ref_1523_, lean_object* v_msg_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_, lean_object* v___y_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_){
_start:
{
lean_object* v_res_1532_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__5___redArg(v_ref_1523_, v_msg_1524_, v___y_1525_, v___y_1526_, v___y_1527_, v___y_1528_, v___y_1529_, v___y_1530_);
v_res_1532_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1532_, 0, _res.v0);
}
lean_dec(v___y_1530_);
lean_dec_ref(v___y_1529_);
lean_dec(v___y_1528_);
lean_dec_ref(v___y_1527_);
lean_dec(v___y_1526_);
lean_dec_ref(v___y_1525_);
lean_dec(v_ref_1523_);
return v_res_1532_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2___redArg(lean_object* v_ref_1533_, lean_object* v_msg_1534_, lean_object* v_declHint_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_){
_start:
{
lean_object* v___y_1543_; uint8_t v___y_1544_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4(v_msg_1534_, v_declHint_1535_, v___y_1536_, v___y_1537_, v___y_1538_, v___y_1539_, v___y_1540_, v___y_1541_);
v___y_1543_ = _res.v0;
v___y_1544_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__5___redArg(v_ref_1533_, v___y_1543_, v___y_1536_, v___y_1537_, v___y_1538_, v___y_1539_, v___y_1540_, v___y_1541_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2___redArg___boxed(lean_object* v_ref_1547_, lean_object* v_msg_1548_, lean_object* v_declHint_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_){
_start:
{
lean_object* v_res_1557_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2___redArg(v_ref_1547_, v_msg_1548_, v_declHint_1549_, v___y_1550_, v___y_1551_, v___y_1552_, v___y_1553_, v___y_1554_, v___y_1555_);
v_res_1557_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1557_, 0, _res.v0);
}
lean_dec(v___y_1555_);
lean_dec_ref(v___y_1554_);
lean_dec(v___y_1553_);
lean_dec_ref(v___y_1552_);
lean_dec(v___y_1551_);
lean_dec_ref(v___y_1550_);
lean_dec(v_ref_1547_);
return v_res_1557_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_1559_; lean_object* v___x_1560_; 
v___x_1559_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg___closed__0));
v___x_1560_ = l_Lean_stringToMessageData(v___x_1559_);
return v___x_1560_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg___closed__3(void){
_start:
{
lean_object* v___x_1562_; lean_object* v___x_1563_; 
v___x_1562_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg___closed__2));
v___x_1563_ = l_Lean_stringToMessageData(v___x_1562_);
return v___x_1563_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg(lean_object* v_ref_1564_, lean_object* v_constName_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_, lean_object* v___y_1571_){
_start:
{
lean_object* v___x_1573_; uint8_t v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; 
v___x_1573_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg___closed__1);
v___x_1574_ = 0;
lean_inc(v_constName_1565_);
v___x_1575_ = l_Lean_MessageData_ofConstName(v_constName_1565_, v___x_1574_);
v___x_1576_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1576_, 0, v___x_1573_);
lean_ctor_set(v___x_1576_, 1, v___x_1575_);
v___x_1577_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg___closed__3);
v___x_1578_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1578_, 0, v___x_1576_);
lean_ctor_set(v___x_1578_, 1, v___x_1577_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2___redArg(v_ref_1564_, v___x_1578_, v_constName_1565_, v___y_1566_, v___y_1567_, v___y_1568_, v___y_1569_, v___y_1570_, v___y_1571_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg___boxed(lean_object* v_ref_1581_, lean_object* v_constName_1582_, lean_object* v___y_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_){
_start:
{
lean_object* v_res_1590_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg(v_ref_1581_, v_constName_1582_, v___y_1583_, v___y_1584_, v___y_1585_, v___y_1586_, v___y_1587_, v___y_1588_);
v_res_1590_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1590_, 0, _res.v0);
}
lean_dec(v___y_1588_);
lean_dec_ref(v___y_1587_);
lean_dec(v___y_1586_);
lean_dec_ref(v___y_1585_);
lean_dec(v___y_1584_);
lean_dec_ref(v___y_1583_);
lean_dec(v_ref_1581_);
return v_res_1590_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___boxed(lean_object* v_s_1628_, lean_object* v_a_1629_, lean_object* v_a_1630_, lean_object* v_a_1631_, lean_object* v_a_1632_, lean_object* v_a_1633_, lean_object* v_a_1634_, lean_object* v_a_1635_){
_start:
{
lean_object* v_res_1636_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go(v_s_1628_, v_a_1629_, v_a_1630_, v_a_1631_, v_a_1632_, v_a_1633_, v_a_1634_);
v_res_1636_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1636_, 0, _res.v0);
}
lean_dec(v_a_1634_);
lean_dec_ref(v_a_1633_);
lean_dec(v_a_1632_);
lean_dec_ref(v_a_1631_);
lean_dec(v_a_1630_);
lean_dec_ref(v_a_1629_);
return v_res_1636_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processBinOp(lean_object* v_ref_1646_, uint8_t v_kind_1647_, lean_object* v_f_1648_, lean_object* v_lhs_1649_, lean_object* v_rhs_1650_, lean_object* v_a_1651_, lean_object* v_a_1652_, lean_object* v_a_1653_, lean_object* v_a_1654_, lean_object* v_a_1655_, lean_object* v_a_1656_){
_start:
{
lean_object* v___x_1658_; uint8_t v___x_1659_; lean_object* v___y_1660_; uint8_t v___y_1661_; 
v___x_1658_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp___closed__0));
v___x_1659_ = 0;
lean_inc(v_f_1648_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_resolveId_x3f(v_f_1648_, v___x_1658_, v___x_1659_, v_a_1651_, v_a_1652_, v_a_1653_, v_a_1654_, v_a_1655_, v_a_1656_);
v___y_1660_ = _res.v0;
v___y_1661_ = _res.v1;
}
if (v___y_1661_ == 0)
{
if (lean_obj_tag(v___y_1660_) == 1)
{
lean_object* v_val_1662_; lean_object* v___y_1664_; lean_object* v_rhs_1665_; lean_object* v_lhs_1669_; lean_object* v___y_1670_; lean_object* v___y_1671_; lean_object* v___y_1672_; lean_object* v___y_1673_; lean_object* v___y_1674_; lean_object* v___y_1675_; uint8_t v___x_1682_; uint8_t v___x_1683_; 
lean_dec(v_f_1648_);
v_val_1662_ = lean_ctor_get(v___y_1660_, 0);
lean_inc(v_val_1662_);
lean_dec_ref_known(v___y_1660_, 1);
v___x_1682_ = 2;
v___x_1683_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_instBEqBinOpKind_beq(v_kind_1647_, v___x_1682_);
if (v___x_1683_ == 0)
{
lean_object* v___y_1684_; uint8_t v___y_1685_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go(v_lhs_1649_, v_a_1651_, v_a_1652_, v_a_1653_, v_a_1654_, v_a_1655_, v_a_1656_);
v___y_1684_ = _res.v0;
v___y_1685_ = _res.v1;
}
if (v___y_1685_ == 0)
{
v_lhs_1669_ = v___y_1684_;
v___y_1670_ = v_a_1651_;
v___y_1671_ = v_a_1652_;
v___y_1672_ = v_a_1653_;
v___y_1673_ = v_a_1654_;
v___y_1674_ = v_a_1655_;
v___y_1675_ = v_a_1656_;
goto v___jp_1668_;
}
else
{
lean_dec(v_val_1662_);
lean_dec(v_rhs_1650_);
lean_dec(v_ref_1646_);
struct lean_results_1 _res = {v___y_1684_, v___y_1685_};
return _res;
}
}
else
{
lean_object* v___y_1686_; uint8_t v___y_1687_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf(v_lhs_1649_, v_a_1651_, v_a_1652_, v_a_1653_, v_a_1654_, v_a_1655_, v_a_1656_);
v___y_1686_ = _res.v0;
v___y_1687_ = _res.v1;
}
if (v___y_1687_ == 0)
{
v_lhs_1669_ = v___y_1686_;
v___y_1670_ = v_a_1651_;
v___y_1671_ = v_a_1652_;
v___y_1672_ = v_a_1653_;
v___y_1673_ = v_a_1654_;
v___y_1674_ = v_a_1655_;
v___y_1675_ = v_a_1656_;
goto v___jp_1668_;
}
else
{
lean_dec(v_val_1662_);
lean_dec(v_rhs_1650_);
lean_dec(v_ref_1646_);
struct lean_results_1 _res = {v___y_1686_, v___y_1687_};
return _res;
}
}
v___jp_1663_:
{
lean_object* v___x_1666_; uint8_t v_tag_1667_; 
v___x_1666_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1666_, 0, v_ref_1646_);
lean_ctor_set(v___x_1666_, 1, v_val_1662_);
lean_ctor_set(v___x_1666_, 2, v___y_1664_);
lean_ctor_set(v___x_1666_, 3, v_rhs_1665_);
lean_ctor_set_uint8(v___x_1666_, sizeof(void*)*4, v_kind_1647_);
v_tag_1667_ = 0;
struct lean_results_1 _res = {v___x_1666_, v_tag_1667_};
return _res;
}
v___jp_1668_:
{
uint8_t v___x_1676_; uint8_t v___x_1677_; 
v___x_1676_ = 3;
v___x_1677_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_instBEqBinOpKind_beq(v_kind_1647_, v___x_1676_);
if (v___x_1677_ == 0)
{
lean_object* v___y_1678_; uint8_t v___y_1679_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go(v_rhs_1650_, v___y_1670_, v___y_1671_, v___y_1672_, v___y_1673_, v___y_1674_, v___y_1675_);
v___y_1678_ = _res.v0;
v___y_1679_ = _res.v1;
}
if (v___y_1679_ == 0)
{
v___y_1664_ = v_lhs_1669_;
v_rhs_1665_ = v___y_1678_;
goto v___jp_1663_;
}
else
{
lean_dec_ref(v_lhs_1669_);
lean_dec(v_val_1662_);
lean_dec(v_ref_1646_);
struct lean_results_1 _res = {v___y_1678_, v___y_1679_};
return _res;
}
}
else
{
lean_object* v___y_1680_; uint8_t v___y_1681_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf(v_rhs_1650_, v___y_1670_, v___y_1671_, v___y_1672_, v___y_1673_, v___y_1674_, v___y_1675_);
v___y_1680_ = _res.v0;
v___y_1681_ = _res.v1;
}
if (v___y_1681_ == 0)
{
v___y_1664_ = v_lhs_1669_;
v_rhs_1665_ = v___y_1680_;
goto v___jp_1663_;
}
else
{
lean_dec_ref(v_lhs_1669_);
lean_dec(v_val_1662_);
lean_dec(v_ref_1646_);
struct lean_results_1 _res = {v___y_1680_, v___y_1681_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1688_; lean_object* v___y_1689_; uint8_t v___y_1690_; 
lean_dec(v___y_1660_);
lean_dec(v_rhs_1650_);
lean_dec(v_lhs_1649_);
lean_dec(v_ref_1646_);
v___x_1688_ = l_Lean_Syntax_getId(v_f_1648_);
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg(v_f_1648_, v___x_1688_, v_a_1651_, v_a_1652_, v_a_1653_, v_a_1654_, v_a_1655_, v_a_1656_);
v___y_1689_ = _res.v0;
v___y_1690_ = _res.v1;
}
lean_dec(v_f_1648_);
struct lean_results_1 _res = {v___y_1689_, v___y_1690_};
return _res;
}
}
else
{
uint8_t v_tag_1691_; 
lean_dec(v_rhs_1650_);
lean_dec(v_lhs_1649_);
lean_dec(v_f_1648_);
lean_dec(v_ref_1646_);
v_tag_1691_ = 1;
struct lean_results_1 _res = {v___y_1660_, v_tag_1691_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go(lean_object* v_s_1692_, lean_object* v_a_1693_, lean_object* v_a_1694_, lean_object* v_a_1695_, lean_object* v_a_1696_, lean_object* v_a_1697_, lean_object* v_a_1698_){
_start:
{
lean_object* v___x_1700_; uint8_t v___x_1701_; 
v___x_1700_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__1));
lean_inc(v_s_1692_);
v___x_1701_ = l_Lean_Syntax_isOfKind(v_s_1692_, v___x_1700_);
if (v___x_1701_ == 0)
{
lean_object* v___x_1702_; uint8_t v___x_1703_; 
v___x_1702_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__3));
lean_inc(v_s_1692_);
v___x_1703_ = l_Lean_Syntax_isOfKind(v_s_1692_, v___x_1702_);
if (v___x_1703_ == 0)
{
lean_object* v___x_1704_; uint8_t v___x_1705_; 
v___x_1704_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__5));
lean_inc(v_s_1692_);
v___x_1705_ = l_Lean_Syntax_isOfKind(v_s_1692_, v___x_1704_);
if (v___x_1705_ == 0)
{
lean_object* v___x_1706_; uint8_t v___x_1707_; 
v___x_1706_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__7));
lean_inc(v_s_1692_);
v___x_1707_ = l_Lean_Syntax_isOfKind(v_s_1692_, v___x_1706_);
if (v___x_1707_ == 0)
{
lean_object* v___x_1708_; uint8_t v___x_1709_; 
v___x_1708_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__9));
lean_inc(v_s_1692_);
v___x_1709_ = l_Lean_Syntax_isOfKind(v_s_1692_, v___x_1708_);
if (v___x_1709_ == 0)
{
lean_object* v___x_1710_; uint8_t v___x_1711_; 
v___x_1710_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__11));
lean_inc(v_s_1692_);
v___x_1711_ = l_Lean_Syntax_isOfKind(v_s_1692_, v___x_1710_);
if (v___x_1711_ == 0)
{
lean_object* v_toCold_1712_; lean_object* v_currRecDepth_1713_; lean_object* v_ref_1714_; uint16_t v_optionFlags_1715_; uint8_t v_suppressElabErrors_1716_; uint8_t v_checkDeprecated_1717_; uint8_t v_isRecordingDeps_1718_; lean_object* v_ref_1719_; lean_object* v___x_1720_; lean_object* v___y_1721_; uint8_t v___y_1722_; 
v_toCold_1712_ = lean_ctor_get(v_a_1697_, 0);
v_currRecDepth_1713_ = lean_ctor_get(v_a_1697_, 1);
v_ref_1714_ = lean_ctor_get(v_a_1697_, 2);
v_optionFlags_1715_ = lean_ctor_get_uint16(v_a_1697_, sizeof(void*)*3);
v_suppressElabErrors_1716_ = lean_ctor_get_uint8(v_a_1697_, sizeof(void*)*3 + 2);
v_checkDeprecated_1717_ = lean_ctor_get_uint8(v_a_1697_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1718_ = lean_ctor_get_uint8(v_a_1697_, sizeof(void*)*3 + 4);
v_ref_1719_ = l_Lean_replaceRef(v_s_1692_, v_ref_1714_);
lean_inc(v_currRecDepth_1713_);
lean_inc_ref(v_toCold_1712_);
v___x_1720_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1720_, 0, v_toCold_1712_);
lean_ctor_set(v___x_1720_, 1, v_currRecDepth_1713_);
lean_ctor_set(v___x_1720_, 2, v_ref_1719_);
lean_ctor_set_uint16(v___x_1720_, sizeof(void*)*3, v_optionFlags_1715_);
lean_ctor_set_uint8(v___x_1720_, sizeof(void*)*3 + 2, v_suppressElabErrors_1716_);
lean_ctor_set_uint8(v___x_1720_, sizeof(void*)*3 + 3, v_checkDeprecated_1717_);
lean_ctor_set_uint8(v___x_1720_, sizeof(void*)*3 + 4, v_isRecordingDeps_1718_);
lean_inc(v_s_1692_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_expandMacroReportingDeprecated_x3f(v_s_1692_, v_a_1693_, v_a_1694_, v_a_1695_, v_a_1696_, v___x_1720_, v_a_1698_);
v___y_1721_ = _res.v0;
v___y_1722_ = _res.v1;
}
if (v___y_1722_ == 0)
{
if (!lean_is_scalar(v___y_1721_))
{
lean_object* v_val_1725_; lean_object* v_fst_1726_; lean_object* v_snd_1727_; lean_object* v___x_1728_; lean_object* v___f_1729_; lean_object* v___y_1730_; uint8_t v___y_1731_; 
v_val_1725_ = lean_ctor_get(v___y_1721_, 0);
lean_inc(v_val_1725_);
lean_dec_ref_known(v___y_1721_, 1);
v_fst_1726_ = lean_ctor_get(v_val_1725_, 0);
lean_inc(v_fst_1726_);
v_snd_1727_ = lean_ctor_get(v_val_1725_, 1);
lean_inc_n(v_snd_1727_, 3);
lean_dec(v_val_1725_);
v___x_1728_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___boxed), 8, 1);
lean_closure_set(v___x_1728_, 0, v_snd_1727_);
lean_inc(v_s_1692_);
v___f_1729_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___lam__0___boxed), 11, 4);
lean_closure_set(v___f_1729_, 0, v_s_1692_);
lean_closure_set(v___f_1729_, 1, v___x_1728_);
lean_closure_set(v___f_1729_, 2, v_fst_1726_);
lean_closure_set(v___f_1729_, 3, v_snd_1727_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_withPushMacroExpansionStack___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go_spec__0___redArg(v_s_1692_, v_snd_1727_, v___f_1729_, v_a_1693_, v_a_1694_, v_a_1695_, v_a_1696_, v___x_1720_, v_a_1698_);
v___y_1730_ = _res.v0;
v___y_1731_ = _res.v1;
}
lean_dec_ref_known(v___x_1720_, 3);
struct lean_results_1 _res = {v___y_1730_, v___y_1731_};
return _res;
}
else
{
lean_object* v___y_1723_; uint8_t v___y_1724_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf(v_s_1692_, v_a_1693_, v_a_1694_, v_a_1695_, v_a_1696_, v___x_1720_, v_a_1698_);
v___y_1723_ = _res.v0;
v___y_1724_ = _res.v1;
}
lean_dec_ref_known(v___x_1720_, 3);
struct lean_results_1 _res = {v___y_1723_, v___y_1724_};
return _res;
}
}
else
{
uint8_t v_tag_1732_; 
lean_dec_ref_known(v___x_1720_, 3);
lean_dec(v_s_1692_);
v_tag_1732_ = 1;
struct lean_results_1 _res = {v___y_1721_, v_tag_1732_};
return _res;
}
}
else
{
lean_object* v___x_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; uint8_t v___x_1736_; 
v___x_1733_ = lean_unsigned_to_nat(0u);
v___x_1734_ = l_Lean_Syntax_getArg(v_s_1692_, v___x_1733_);
v___x_1735_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__13));
lean_inc(v___x_1734_);
v___x_1736_ = l_Lean_Syntax_isOfKind(v___x_1734_, v___x_1735_);
if (v___x_1736_ == 0)
{
lean_object* v_toCold_1737_; lean_object* v_currRecDepth_1738_; lean_object* v_ref_1739_; uint16_t v_optionFlags_1740_; uint8_t v_suppressElabErrors_1741_; uint8_t v_checkDeprecated_1742_; uint8_t v_isRecordingDeps_1743_; lean_object* v_ref_1744_; lean_object* v___x_1745_; lean_object* v___y_1746_; uint8_t v___y_1747_; 
lean_dec(v___x_1734_);
v_toCold_1737_ = lean_ctor_get(v_a_1697_, 0);
v_currRecDepth_1738_ = lean_ctor_get(v_a_1697_, 1);
v_ref_1739_ = lean_ctor_get(v_a_1697_, 2);
v_optionFlags_1740_ = lean_ctor_get_uint16(v_a_1697_, sizeof(void*)*3);
v_suppressElabErrors_1741_ = lean_ctor_get_uint8(v_a_1697_, sizeof(void*)*3 + 2);
v_checkDeprecated_1742_ = lean_ctor_get_uint8(v_a_1697_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1743_ = lean_ctor_get_uint8(v_a_1697_, sizeof(void*)*3 + 4);
v_ref_1744_ = l_Lean_replaceRef(v_s_1692_, v_ref_1739_);
lean_inc(v_currRecDepth_1738_);
lean_inc_ref(v_toCold_1737_);
v___x_1745_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1745_, 0, v_toCold_1737_);
lean_ctor_set(v___x_1745_, 1, v_currRecDepth_1738_);
lean_ctor_set(v___x_1745_, 2, v_ref_1744_);
lean_ctor_set_uint16(v___x_1745_, sizeof(void*)*3, v_optionFlags_1740_);
lean_ctor_set_uint8(v___x_1745_, sizeof(void*)*3 + 2, v_suppressElabErrors_1741_);
lean_ctor_set_uint8(v___x_1745_, sizeof(void*)*3 + 3, v_checkDeprecated_1742_);
lean_ctor_set_uint8(v___x_1745_, sizeof(void*)*3 + 4, v_isRecordingDeps_1743_);
lean_inc(v_s_1692_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_expandMacroReportingDeprecated_x3f(v_s_1692_, v_a_1693_, v_a_1694_, v_a_1695_, v_a_1696_, v___x_1745_, v_a_1698_);
v___y_1746_ = _res.v0;
v___y_1747_ = _res.v1;
}
if (v___y_1747_ == 0)
{
if (!lean_is_scalar(v___y_1746_))
{
lean_object* v_val_1750_; lean_object* v_fst_1751_; lean_object* v_snd_1752_; lean_object* v___x_1753_; lean_object* v___f_1754_; lean_object* v___y_1755_; uint8_t v___y_1756_; 
v_val_1750_ = lean_ctor_get(v___y_1746_, 0);
lean_inc(v_val_1750_);
lean_dec_ref_known(v___y_1746_, 1);
v_fst_1751_ = lean_ctor_get(v_val_1750_, 0);
lean_inc(v_fst_1751_);
v_snd_1752_ = lean_ctor_get(v_val_1750_, 1);
lean_inc_n(v_snd_1752_, 3);
lean_dec(v_val_1750_);
v___x_1753_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___boxed), 8, 1);
lean_closure_set(v___x_1753_, 0, v_snd_1752_);
lean_inc(v_s_1692_);
v___f_1754_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___lam__0___boxed), 11, 4);
lean_closure_set(v___f_1754_, 0, v_s_1692_);
lean_closure_set(v___f_1754_, 1, v___x_1753_);
lean_closure_set(v___f_1754_, 2, v_fst_1751_);
lean_closure_set(v___f_1754_, 3, v_snd_1752_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_withPushMacroExpansionStack___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go_spec__0___redArg(v_s_1692_, v_snd_1752_, v___f_1754_, v_a_1693_, v_a_1694_, v_a_1695_, v_a_1696_, v___x_1745_, v_a_1698_);
v___y_1755_ = _res.v0;
v___y_1756_ = _res.v1;
}
lean_dec_ref_known(v___x_1745_, 3);
struct lean_results_1 _res = {v___y_1755_, v___y_1756_};
return _res;
}
else
{
lean_object* v___y_1748_; uint8_t v___y_1749_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf(v_s_1692_, v_a_1693_, v_a_1694_, v_a_1695_, v_a_1696_, v___x_1745_, v_a_1698_);
v___y_1748_ = _res.v0;
v___y_1749_ = _res.v1;
}
lean_dec_ref_known(v___x_1745_, 3);
struct lean_results_1 _res = {v___y_1748_, v___y_1749_};
return _res;
}
}
else
{
uint8_t v_tag_1757_; 
lean_dec_ref_known(v___x_1745_, 3);
lean_dec(v_s_1692_);
v_tag_1757_ = 1;
struct lean_results_1 _res = {v___y_1746_, v_tag_1757_};
return _res;
}
}
else
{
lean_object* v___x_1758_; lean_object* v_h_1759_; lean_object* v___x_1760_; uint8_t v___x_1761_; 
v___x_1758_ = lean_unsigned_to_nat(1u);
v_h_1759_ = l_Lean_Syntax_getArg(v___x_1734_, v___x_1758_);
lean_dec(v___x_1734_);
v___x_1760_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__15));
lean_inc(v_h_1759_);
v___x_1761_ = l_Lean_Syntax_isOfKind(v_h_1759_, v___x_1760_);
if (v___x_1761_ == 0)
{
lean_object* v_toCold_1762_; lean_object* v_currRecDepth_1763_; lean_object* v_ref_1764_; uint16_t v_optionFlags_1765_; uint8_t v_suppressElabErrors_1766_; uint8_t v_checkDeprecated_1767_; uint8_t v_isRecordingDeps_1768_; lean_object* v_ref_1769_; lean_object* v___x_1770_; lean_object* v___y_1771_; uint8_t v___y_1772_; 
lean_dec(v_h_1759_);
v_toCold_1762_ = lean_ctor_get(v_a_1697_, 0);
v_currRecDepth_1763_ = lean_ctor_get(v_a_1697_, 1);
v_ref_1764_ = lean_ctor_get(v_a_1697_, 2);
v_optionFlags_1765_ = lean_ctor_get_uint16(v_a_1697_, sizeof(void*)*3);
v_suppressElabErrors_1766_ = lean_ctor_get_uint8(v_a_1697_, sizeof(void*)*3 + 2);
v_checkDeprecated_1767_ = lean_ctor_get_uint8(v_a_1697_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1768_ = lean_ctor_get_uint8(v_a_1697_, sizeof(void*)*3 + 4);
v_ref_1769_ = l_Lean_replaceRef(v_s_1692_, v_ref_1764_);
lean_inc(v_currRecDepth_1763_);
lean_inc_ref(v_toCold_1762_);
v___x_1770_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1770_, 0, v_toCold_1762_);
lean_ctor_set(v___x_1770_, 1, v_currRecDepth_1763_);
lean_ctor_set(v___x_1770_, 2, v_ref_1769_);
lean_ctor_set_uint16(v___x_1770_, sizeof(void*)*3, v_optionFlags_1765_);
lean_ctor_set_uint8(v___x_1770_, sizeof(void*)*3 + 2, v_suppressElabErrors_1766_);
lean_ctor_set_uint8(v___x_1770_, sizeof(void*)*3 + 3, v_checkDeprecated_1767_);
lean_ctor_set_uint8(v___x_1770_, sizeof(void*)*3 + 4, v_isRecordingDeps_1768_);
lean_inc(v_s_1692_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_expandMacroReportingDeprecated_x3f(v_s_1692_, v_a_1693_, v_a_1694_, v_a_1695_, v_a_1696_, v___x_1770_, v_a_1698_);
v___y_1771_ = _res.v0;
v___y_1772_ = _res.v1;
}
if (v___y_1772_ == 0)
{
if (!lean_is_scalar(v___y_1771_))
{
lean_object* v_val_1775_; lean_object* v_fst_1776_; lean_object* v_snd_1777_; lean_object* v___x_1778_; lean_object* v___f_1779_; lean_object* v___y_1780_; uint8_t v___y_1781_; 
v_val_1775_ = lean_ctor_get(v___y_1771_, 0);
lean_inc(v_val_1775_);
lean_dec_ref_known(v___y_1771_, 1);
v_fst_1776_ = lean_ctor_get(v_val_1775_, 0);
lean_inc(v_fst_1776_);
v_snd_1777_ = lean_ctor_get(v_val_1775_, 1);
lean_inc_n(v_snd_1777_, 3);
lean_dec(v_val_1775_);
v___x_1778_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___boxed), 8, 1);
lean_closure_set(v___x_1778_, 0, v_snd_1777_);
lean_inc(v_s_1692_);
v___f_1779_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___lam__0___boxed), 11, 4);
lean_closure_set(v___f_1779_, 0, v_s_1692_);
lean_closure_set(v___f_1779_, 1, v___x_1778_);
lean_closure_set(v___f_1779_, 2, v_fst_1776_);
lean_closure_set(v___f_1779_, 3, v_snd_1777_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_withPushMacroExpansionStack___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go_spec__0___redArg(v_s_1692_, v_snd_1777_, v___f_1779_, v_a_1693_, v_a_1694_, v_a_1695_, v_a_1696_, v___x_1770_, v_a_1698_);
v___y_1780_ = _res.v0;
v___y_1781_ = _res.v1;
}
lean_dec_ref_known(v___x_1770_, 3);
struct lean_results_1 _res = {v___y_1780_, v___y_1781_};
return _res;
}
else
{
lean_object* v___y_1773_; uint8_t v___y_1774_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf(v_s_1692_, v_a_1693_, v_a_1694_, v_a_1695_, v_a_1696_, v___x_1770_, v_a_1698_);
v___y_1773_ = _res.v0;
v___y_1774_ = _res.v1;
}
lean_dec_ref_known(v___x_1770_, 3);
struct lean_results_1 _res = {v___y_1773_, v___y_1774_};
return _res;
}
}
else
{
uint8_t v_tag_1782_; 
lean_dec_ref_known(v___x_1770_, 3);
lean_dec(v_s_1692_);
v_tag_1782_ = 1;
struct lean_results_1 _res = {v___y_1771_, v_tag_1782_};
return _res;
}
}
else
{
lean_object* v___x_1783_; lean_object* v___x_1784_; lean_object* v___x_1785_; uint8_t v___x_1786_; 
v___x_1783_ = l_Lean_Syntax_getArg(v_s_1692_, v___x_1758_);
v___x_1784_ = l_Lean_TSyntax_getHygieneInfo(v_h_1759_);
lean_dec(v_h_1759_);
v___x_1785_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1785_, 0, v___x_1784_);
lean_inc(v___x_1783_);
v___x_1786_ = l_Lean_Elab_Term_hasCDot(v___x_1783_, v___x_1785_);
lean_dec_ref_known(v___x_1785_, 1);
if (v___x_1786_ == 0)
{
lean_dec(v_s_1692_);
v_s_1692_ = v___x_1783_;
goto _start;
}
else
{
lean_dec(v___x_1783_);
return l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf(v_s_1692_, v_a_1693_, v_a_1694_, v_a_1695_, v_a_1696_, v_a_1697_, v_a_1698_);
}
}
}
}
}
else
{
lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; uint8_t v___x_1797_; 
v___x_1791_ = lean_unsigned_to_nat(1u);
v___x_1792_ = l_Lean_Syntax_getArg(v_s_1692_, v___x_1791_);
v___x_1793_ = lean_unsigned_to_nat(2u);
v___x_1794_ = l_Lean_Syntax_getArg(v_s_1692_, v___x_1793_);
v___x_1795_ = lean_unsigned_to_nat(3u);
v___x_1796_ = l_Lean_Syntax_getArg(v_s_1692_, v___x_1795_);
v___x_1797_ = 3;
return l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processBinOp(v_s_1692_, v___x_1797_, v___x_1792_, v___x_1794_, v___x_1796_, v_a_1693_, v_a_1694_, v_a_1695_, v_a_1696_, v_a_1697_, v_a_1698_);
}
}
else
{
lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; lean_object* v___x_1805_; uint8_t v___x_1806_; 
v___x_1800_ = lean_unsigned_to_nat(1u);
v___x_1801_ = l_Lean_Syntax_getArg(v_s_1692_, v___x_1800_);
v___x_1802_ = lean_unsigned_to_nat(2u);
v___x_1803_ = l_Lean_Syntax_getArg(v_s_1692_, v___x_1802_);
v___x_1804_ = lean_unsigned_to_nat(3u);
v___x_1805_ = l_Lean_Syntax_getArg(v_s_1692_, v___x_1804_);
v___x_1806_ = 2;
return l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processBinOp(v_s_1692_, v___x_1806_, v___x_1801_, v___x_1803_, v___x_1805_, v_a_1693_, v_a_1694_, v_a_1695_, v_a_1696_, v_a_1697_, v_a_1698_);
}
}
else
{
lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; 
v___x_1809_ = lean_unsigned_to_nat(1u);
v___x_1810_ = l_Lean_Syntax_getArg(v_s_1692_, v___x_1809_);
v___x_1811_ = lean_unsigned_to_nat(2u);
v___x_1812_ = l_Lean_Syntax_getArg(v_s_1692_, v___x_1811_);
return l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp(v_s_1692_, v___x_1810_, v___x_1812_, v_a_1693_, v_a_1694_, v_a_1695_, v_a_1696_, v_a_1697_, v_a_1698_);
}
}
else
{
lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; uint8_t v___x_1821_; 
v___x_1815_ = lean_unsigned_to_nat(1u);
v___x_1816_ = l_Lean_Syntax_getArg(v_s_1692_, v___x_1815_);
v___x_1817_ = lean_unsigned_to_nat(2u);
v___x_1818_ = l_Lean_Syntax_getArg(v_s_1692_, v___x_1817_);
v___x_1819_ = lean_unsigned_to_nat(3u);
v___x_1820_ = l_Lean_Syntax_getArg(v_s_1692_, v___x_1819_);
v___x_1821_ = 1;
return l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processBinOp(v_s_1692_, v___x_1821_, v___x_1816_, v___x_1818_, v___x_1820_, v_a_1693_, v_a_1694_, v_a_1695_, v_a_1696_, v_a_1697_, v_a_1698_);
}
}
else
{
lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; uint8_t v___x_1830_; 
v___x_1824_ = lean_unsigned_to_nat(1u);
v___x_1825_ = l_Lean_Syntax_getArg(v_s_1692_, v___x_1824_);
v___x_1826_ = lean_unsigned_to_nat(2u);
v___x_1827_ = l_Lean_Syntax_getArg(v_s_1692_, v___x_1826_);
v___x_1828_ = lean_unsigned_to_nat(3u);
v___x_1829_ = l_Lean_Syntax_getArg(v_s_1692_, v___x_1828_);
v___x_1830_ = 0;
return l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processBinOp(v_s_1692_, v___x_1830_, v___x_1825_, v___x_1827_, v___x_1829_, v_a_1693_, v_a_1694_, v_a_1695_, v_a_1696_, v_a_1697_, v_a_1698_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp(lean_object* v_ref_1833_, lean_object* v_f_1834_, lean_object* v_arg_1835_, lean_object* v_a_1836_, lean_object* v_a_1837_, lean_object* v_a_1838_, lean_object* v_a_1839_, lean_object* v_a_1840_, lean_object* v_a_1841_){
_start:
{
lean_object* v___x_1843_; uint8_t v___x_1844_; lean_object* v___y_1845_; uint8_t v___y_1846_; 
v___x_1843_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp___closed__0));
v___x_1844_ = 0;
lean_inc(v_f_1834_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_resolveId_x3f(v_f_1834_, v___x_1843_, v___x_1844_, v_a_1836_, v_a_1837_, v_a_1838_, v_a_1839_, v_a_1840_, v_a_1841_);
v___y_1845_ = _res.v0;
v___y_1846_ = _res.v1;
}
if (v___y_1846_ == 0)
{
if (lean_obj_tag(v___y_1845_) == 1)
{
lean_object* v_val_1847_; lean_object* v___y_1848_; uint8_t v___y_1849_; 
lean_dec(v_f_1834_);
v_val_1847_ = lean_ctor_get(v___y_1845_, 0);
lean_inc(v_val_1847_);
lean_dec_ref_known(v___y_1845_, 1);
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go(v_arg_1835_, v_a_1836_, v_a_1837_, v_a_1838_, v_a_1839_, v_a_1840_, v_a_1841_);
v___y_1848_ = _res.v0;
v___y_1849_ = _res.v1;
}
if (v___y_1849_ == 0)
{
lean_object* v___x_1850_; uint8_t v_tag_1851_; 
v___x_1850_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v___x_1850_, 0, v_ref_1833_);
lean_ctor_set(v___x_1850_, 1, v_val_1847_);
lean_ctor_set(v___x_1850_, 2, v___y_1848_);
v_tag_1851_ = 0;
struct lean_results_1 _res = {v___x_1850_, v_tag_1851_};
return _res;
}
else
{
lean_dec(v_val_1847_);
lean_dec(v_ref_1833_);
struct lean_results_1 _res = {v___y_1848_, v___y_1849_};
return _res;
}
}
else
{
lean_object* v___x_1852_; lean_object* v___y_1853_; uint8_t v___y_1854_; 
lean_dec(v___y_1845_);
lean_dec(v_arg_1835_);
lean_dec(v_ref_1833_);
v___x_1852_ = l_Lean_Syntax_getId(v_f_1834_);
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg(v_f_1834_, v___x_1852_, v_a_1836_, v_a_1837_, v_a_1838_, v_a_1839_, v_a_1840_, v_a_1841_);
v___y_1853_ = _res.v0;
v___y_1854_ = _res.v1;
}
lean_dec(v_f_1834_);
struct lean_results_1 _res = {v___y_1853_, v___y_1854_};
return _res;
}
}
else
{
uint8_t v_tag_1855_; 
lean_dec(v_arg_1835_);
lean_dec(v_f_1834_);
lean_dec(v_ref_1833_);
v_tag_1855_ = 1;
struct lean_results_1 _res = {v___y_1845_, v_tag_1855_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp___boxed(lean_object* v_ref_1856_, lean_object* v_f_1857_, lean_object* v_arg_1858_, lean_object* v_a_1859_, lean_object* v_a_1860_, lean_object* v_a_1861_, lean_object* v_a_1862_, lean_object* v_a_1863_, lean_object* v_a_1864_, lean_object* v_a_1865_){
_start:
{
lean_object* v_res_1866_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp(v_ref_1856_, v_f_1857_, v_arg_1858_, v_a_1859_, v_a_1860_, v_a_1861_, v_a_1862_, v_a_1863_, v_a_1864_);
v_res_1866_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1866_, 0, _res.v0);
}
lean_dec(v_a_1864_);
lean_dec_ref(v_a_1863_);
lean_dec(v_a_1862_);
lean_dec_ref(v_a_1861_);
lean_dec(v_a_1860_);
lean_dec_ref(v_a_1859_);
return v_res_1866_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processBinOp___boxed(lean_object* v_ref_1867_, lean_object* v_kind_1868_, lean_object* v_f_1869_, lean_object* v_lhs_1870_, lean_object* v_rhs_1871_, lean_object* v_a_1872_, lean_object* v_a_1873_, lean_object* v_a_1874_, lean_object* v_a_1875_, lean_object* v_a_1876_, lean_object* v_a_1877_, lean_object* v_a_1878_){
_start:
{
uint8_t v_kind_boxed_1879_; lean_object* v_res_1880_; 
v_kind_boxed_1879_ = lean_unbox(v_kind_1868_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processBinOp(v_ref_1867_, v_kind_boxed_1879_, v_f_1869_, v_lhs_1870_, v_rhs_1871_, v_a_1872_, v_a_1873_, v_a_1874_, v_a_1875_, v_a_1876_, v_a_1877_);
v_res_1880_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1880_, 0, _res.v0);
}
lean_dec(v_a_1877_);
lean_dec_ref(v_a_1876_);
lean_dec(v_a_1875_);
lean_dec_ref(v_a_1874_);
lean_dec(v_a_1873_);
lean_dec_ref(v_a_1872_);
return v_res_1880_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2(lean_object* v_00_u03b1_1881_, lean_object* v_ref_1882_, lean_object* v_constName_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_, lean_object* v___y_1889_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg(v_ref_1882_, v_constName_1883_, v___y_1884_, v___y_1885_, v___y_1886_, v___y_1887_, v___y_1888_, v___y_1889_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___boxed(lean_object* v_00_u03b1_1893_, lean_object* v_ref_1894_, lean_object* v_constName_1895_, lean_object* v___y_1896_, lean_object* v___y_1897_, lean_object* v___y_1898_, lean_object* v___y_1899_, lean_object* v___y_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_){
_start:
{
lean_object* v_res_1903_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2(v_00_u03b1_1893_, v_ref_1894_, v_constName_1895_, v___y_1896_, v___y_1897_, v___y_1898_, v___y_1899_, v___y_1900_, v___y_1901_);
v_res_1903_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1903_, 0, _res.v0);
}
lean_dec(v___y_1901_);
lean_dec_ref(v___y_1900_);
lean_dec(v___y_1899_);
lean_dec_ref(v___y_1898_);
lean_dec(v___y_1897_);
lean_dec_ref(v___y_1896_);
lean_dec(v_ref_1894_);
return v_res_1903_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2(lean_object* v_00_u03b1_1904_, lean_object* v_ref_1905_, lean_object* v_msg_1906_, lean_object* v_declHint_1907_, lean_object* v___y_1908_, lean_object* v___y_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_, lean_object* v___y_1913_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2___redArg(v_ref_1905_, v_msg_1906_, v_declHint_1907_, v___y_1908_, v___y_1909_, v___y_1910_, v___y_1911_, v___y_1912_, v___y_1913_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2___boxed(lean_object* v_00_u03b1_1917_, lean_object* v_ref_1918_, lean_object* v_msg_1919_, lean_object* v_declHint_1920_, lean_object* v___y_1921_, lean_object* v___y_1922_, lean_object* v___y_1923_, lean_object* v___y_1924_, lean_object* v___y_1925_, lean_object* v___y_1926_, lean_object* v___y_1927_){
_start:
{
lean_object* v_res_1928_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2(v_00_u03b1_1917_, v_ref_1918_, v_msg_1919_, v_declHint_1920_, v___y_1921_, v___y_1922_, v___y_1923_, v___y_1924_, v___y_1925_, v___y_1926_);
v_res_1928_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1928_, 0, _res.v0);
}
lean_dec(v___y_1926_);
lean_dec_ref(v___y_1925_);
lean_dec(v___y_1924_);
lean_dec_ref(v___y_1923_);
lean_dec(v___y_1922_);
lean_dec_ref(v___y_1921_);
lean_dec(v_ref_1918_);
return v_res_1928_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5(lean_object* v_msg_1929_, lean_object* v_declHint_1930_, lean_object* v___y_1931_, lean_object* v___y_1932_, lean_object* v___y_1933_, lean_object* v___y_1934_, lean_object* v___y_1935_, lean_object* v___y_1936_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg(v_msg_1929_, v_declHint_1930_, v___y_1936_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___boxed(lean_object* v_msg_1940_, lean_object* v_declHint_1941_, lean_object* v___y_1942_, lean_object* v___y_1943_, lean_object* v___y_1944_, lean_object* v___y_1945_, lean_object* v___y_1946_, lean_object* v___y_1947_, lean_object* v___y_1948_){
_start:
{
lean_object* v_res_1949_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5(v_msg_1940_, v_declHint_1941_, v___y_1942_, v___y_1943_, v___y_1944_, v___y_1945_, v___y_1946_, v___y_1947_);
v_res_1949_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1949_, 0, _res.v0);
}
lean_dec(v___y_1947_);
lean_dec_ref(v___y_1946_);
lean_dec(v___y_1945_);
lean_dec_ref(v___y_1944_);
lean_dec(v___y_1943_);
lean_dec_ref(v___y_1942_);
return v_res_1949_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__5(lean_object* v_00_u03b1_1950_, lean_object* v_ref_1951_, lean_object* v_msg_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_, lean_object* v___y_1958_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__5___redArg(v_ref_1951_, v_msg_1952_, v___y_1953_, v___y_1954_, v___y_1955_, v___y_1956_, v___y_1957_, v___y_1958_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__5___boxed(lean_object* v_00_u03b1_1962_, lean_object* v_ref_1963_, lean_object* v_msg_1964_, lean_object* v___y_1965_, lean_object* v___y_1966_, lean_object* v___y_1967_, lean_object* v___y_1968_, lean_object* v___y_1969_, lean_object* v___y_1970_, lean_object* v___y_1971_){
_start:
{
lean_object* v_res_1972_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__5(v_00_u03b1_1962_, v_ref_1963_, v_msg_1964_, v___y_1965_, v___y_1966_, v___y_1967_, v___y_1968_, v___y_1969_, v___y_1970_);
v_res_1972_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1972_, 0, _res.v0);
}
lean_dec(v___y_1970_);
lean_dec_ref(v___y_1969_);
lean_dec(v___y_1968_);
lean_dec_ref(v___y_1967_);
lean_dec(v___y_1966_);
lean_dec_ref(v___y_1965_);
lean_dec(v_ref_1963_);
return v_res_1972_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree(lean_object* v_s_1973_, lean_object* v_a_1974_, lean_object* v_a_1975_, lean_object* v_a_1976_, lean_object* v_a_1977_, lean_object* v_a_1978_, lean_object* v_a_1979_){
_start:
{
lean_object* v___y_1981_; uint8_t v___y_1982_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go(v_s_1973_, v_a_1974_, v_a_1975_, v_a_1976_, v_a_1977_, v_a_1978_, v_a_1979_);
v___y_1981_ = _res.v0;
v___y_1982_ = _res.v1;
}
if (v___y_1982_ == 0)
{
uint8_t v___x_1983_; uint8_t v___x_1984_; lean_object* v___y_1985_; uint8_t v___y_1986_; 
v___x_1983_ = 0;
v___x_1984_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_Term_synthesizeSyntheticMVars(v___x_1983_, v___x_1984_, v_a_1974_, v_a_1975_, v_a_1976_, v_a_1977_, v_a_1978_, v_a_1979_);
v___y_1985_ = _res.v0;
v___y_1986_ = _res.v1;
}
if (v___y_1986_ == 0)
{
uint8_t v_tag_1987_; 
lean_dec(v___y_1985_);
v_tag_1987_ = 0;
struct lean_results_1 _res = {v___y_1981_, v_tag_1987_};
return _res;
}
else
{
uint8_t v_tag_1988_; 
lean_dec(v___y_1981_);
v_tag_1988_ = 1;
struct lean_results_1 _res = {v___y_1985_, v_tag_1988_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1981_, v___y_1982_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree___boxed(lean_object* v_s_1989_, lean_object* v_a_1990_, lean_object* v_a_1991_, lean_object* v_a_1992_, lean_object* v_a_1993_, lean_object* v_a_1994_, lean_object* v_a_1995_, lean_object* v_a_1996_){
_start:
{
lean_object* v_res_1997_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree(v_s_1989_, v_a_1990_, v_a_1991_, v_a_1992_, v_a_1993_, v_a_1994_, v_a_1995_);
v_res_1997_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1997_, 0, _res.v0);
}
lean_dec(v_a_1995_);
lean_dec_ref(v_a_1994_);
lean_dec(v_a_1993_);
lean_dec_ref(v_a_1992_);
lean_dec(v_a_1991_);
lean_dec_ref(v_a_1990_);
return v_res_1997_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe___lam__0(lean_object* v_toType_1998_, uint8_t v___x_1999_, lean_object* v_x_2000_, lean_object* v___y_2001_, lean_object* v___y_2002_, lean_object* v___y_2003_, lean_object* v___y_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_){
_start:
{
lean_object* v___y_2008_; uint8_t v___y_2009_; 
{
struct lean_results_1 _res = l_Lean_Meta_coerceSimple_x3f(v_x_2000_, v_toType_1998_, v___y_2003_, v___y_2004_, v___y_2005_, v___y_2006_);
v___y_2008_ = _res.v0;
v___y_2009_ = _res.v1;
}
if (v___y_2009_ == 0)
{
if (lean_obj_tag(v___y_2008_) == 1)
{
uint8_t v_tag_2010_; lean_object* v___x_2011_; 
lean_dec_ref_known(v___y_2008_, 1);
v_tag_2010_ = 0;
v___x_2011_ = lean_box(v___x_1999_);
struct lean_results_1 _res = {v___x_2011_, v_tag_2010_};
return _res;
}
else
{
uint8_t v___x_2012_; uint8_t v_tag_2013_; lean_object* v___x_2014_; 
lean_dec(v___y_2008_);
v___x_2012_ = 0;
v_tag_2013_ = 0;
v___x_2014_ = lean_box(v___x_2012_);
struct lean_results_1 _res = {v___x_2014_, v_tag_2013_};
return _res;
}
}
else
{
uint8_t v_tag_2015_; 
v_tag_2015_ = 1;
struct lean_results_1 _res = {v___y_2008_, v_tag_2015_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe___lam__0___boxed(lean_object* v_toType_2016_, lean_object* v___x_2017_, lean_object* v_x_2018_, lean_object* v___y_2019_, lean_object* v___y_2020_, lean_object* v___y_2021_, lean_object* v___y_2022_, lean_object* v___y_2023_, lean_object* v___y_2024_, lean_object* v___y_2025_){
_start:
{
uint8_t v___x_1253__boxed_2026_; lean_object* v_res_2027_; 
v___x_1253__boxed_2026_ = lean_unbox(v___x_2017_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe___lam__0(v_toType_2016_, v___x_1253__boxed_2026_, v_x_2018_, v___y_2019_, v___y_2020_, v___y_2021_, v___y_2022_, v___y_2023_, v___y_2024_);
v_res_2027_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2027_, 0, _res.v0);
}
lean_dec(v___y_2024_);
lean_dec_ref(v___y_2023_);
lean_dec(v___y_2022_);
lean_dec_ref(v___y_2021_);
lean_dec(v___y_2020_);
lean_dec_ref(v___y_2019_);
return v_res_2027_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe_spec__0_spec__0___redArg___lam__0(lean_object* v_k_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_, lean_object* v_b_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_){
_start:
{
lean_object* v___x_2037_; 
lean_inc(v___y_2035_);
lean_inc_ref(v___y_2034_);
lean_inc(v___y_2033_);
lean_inc_ref(v___y_2032_);
lean_inc(v___y_2030_);
lean_inc_ref(v___y_2029_);
v___x_2037_ = lean_apply_8(v_k_2028_, v_b_2031_, v___y_2029_, v___y_2030_, v___y_2032_, v___y_2033_, v___y_2034_, v___y_2035_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2037_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2037_);
lean_dec_ref(v___x_2037_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_k_2038_, lean_object* v___y_2039_, lean_object* v___y_2040_, lean_object* v_b_2041_, lean_object* v___y_2042_, lean_object* v___y_2043_, lean_object* v___y_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_){
_start:
{
lean_object* v_res_2047_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe_spec__0_spec__0___redArg___lam__0(v_k_2038_, v___y_2039_, v___y_2040_, v_b_2041_, v___y_2042_, v___y_2043_, v___y_2044_, v___y_2045_);
v_res_2047_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2047_, 0, _res.v0);
}
lean_dec(v___y_2045_);
lean_dec_ref(v___y_2044_);
lean_dec(v___y_2043_);
lean_dec_ref(v___y_2042_);
lean_dec(v___y_2040_);
lean_dec_ref(v___y_2039_);
return v_res_2047_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe_spec__0_spec__0___redArg(lean_object* v_name_2048_, uint8_t v_bi_2049_, lean_object* v_type_2050_, lean_object* v_k_2051_, uint8_t v_kind_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_, lean_object* v___y_2056_, lean_object* v___y_2057_, lean_object* v___y_2058_){
_start:
{
lean_object* v___f_2060_; lean_object* v___y_2061_; uint8_t v___y_2062_; 
lean_inc(v___y_2054_);
lean_inc_ref(v___y_2053_);
v___f_2060_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe_spec__0_spec__0___redArg___lam__0___boxed), 9, 3);
lean_closure_set(v___f_2060_, 0, v_k_2051_);
lean_closure_set(v___f_2060_, 1, v___y_2053_);
lean_closure_set(v___f_2060_, 2, v___y_2054_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_2048_, v_bi_2049_, v_type_2050_, v___f_2060_, v_kind_2052_, v___y_2055_, v___y_2056_, v___y_2057_, v___y_2058_);
v___y_2061_ = _res.v0;
v___y_2062_ = _res.v1;
}
if (v___y_2062_ == 0)
{
struct lean_results_1 _res = {v___y_2061_, v___y_2062_};
return _res;
}
else
{
uint8_t v_tag_2063_; 
v_tag_2063_ = 1;
struct lean_results_1 _res = {v___y_2061_, v_tag_2063_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe_spec__0_spec__0___redArg___boxed(lean_object* v_name_2064_, lean_object* v_bi_2065_, lean_object* v_type_2066_, lean_object* v_k_2067_, lean_object* v_kind_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_){
_start:
{
uint8_t v_bi_boxed_2076_; uint8_t v_kind_boxed_2077_; lean_object* v_res_2078_; 
v_bi_boxed_2076_ = lean_unbox(v_bi_2065_);
v_kind_boxed_2077_ = lean_unbox(v_kind_2068_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe_spec__0_spec__0___redArg(v_name_2064_, v_bi_boxed_2076_, v_type_2066_, v_k_2067_, v_kind_boxed_2077_, v___y_2069_, v___y_2070_, v___y_2071_, v___y_2072_, v___y_2073_, v___y_2074_);
v_res_2078_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2078_, 0, _res.v0);
}
lean_dec(v___y_2074_);
lean_dec_ref(v___y_2073_);
lean_dec(v___y_2072_);
lean_dec_ref(v___y_2071_);
lean_dec(v___y_2070_);
lean_dec_ref(v___y_2069_);
return v_res_2078_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe_spec__0___redArg(lean_object* v_name_2079_, lean_object* v_type_2080_, lean_object* v_k_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_, lean_object* v___y_2084_, lean_object* v___y_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_){
_start:
{
uint8_t v___x_2089_; uint8_t v___x_2090_; 
v___x_2089_ = 0;
v___x_2090_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe_spec__0_spec__0___redArg(v_name_2079_, v___x_2089_, v_type_2080_, v_k_2081_, v___x_2090_, v___y_2082_, v___y_2083_, v___y_2084_, v___y_2085_, v___y_2086_, v___y_2087_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe_spec__0___redArg___boxed(lean_object* v_name_2093_, lean_object* v_type_2094_, lean_object* v_k_2095_, lean_object* v___y_2096_, lean_object* v___y_2097_, lean_object* v___y_2098_, lean_object* v___y_2099_, lean_object* v___y_2100_, lean_object* v___y_2101_, lean_object* v___y_2102_){
_start:
{
lean_object* v_res_2103_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe_spec__0___redArg(v_name_2093_, v_type_2094_, v_k_2095_, v___y_2096_, v___y_2097_, v___y_2098_, v___y_2099_, v___y_2100_, v___y_2101_);
v_res_2103_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2103_, 0, _res.v0);
}
lean_dec(v___y_2101_);
lean_dec_ref(v___y_2100_);
lean_dec(v___y_2099_);
lean_dec_ref(v___y_2098_);
lean_dec(v___y_2097_);
lean_dec_ref(v___y_2096_);
return v_res_2103_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe(lean_object* v_fromType_2107_, lean_object* v_toType_2108_, lean_object* v_a_2109_, lean_object* v_a_2110_, lean_object* v_a_2111_, lean_object* v_a_2112_, lean_object* v_a_2113_, lean_object* v_a_2114_){
_start:
{
lean_object* v___x_2116_; lean_object* v_env_2117_; lean_object* v___x_2118_; uint8_t v___x_2119_; uint8_t v___x_2120_; 
v___x_2116_ = lean_st_ref_get(v_a_2114_);
v_env_2117_ = lean_ctor_get(v___x_2116_, 0);
lean_inc_ref(v_env_2117_);
lean_dec(v___x_2116_);
v___x_2118_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe___closed__1));
v___x_2119_ = 1;
v___x_2120_ = l_Lean_Environment_contains(v_env_2117_, v___x_2118_, v___x_2119_);
lean_dec_ref(v_env_2117_);
if (v___x_2120_ == 0)
{
uint8_t v_tag_2121_; lean_object* v___x_2122_; 
lean_dec_ref(v_toType_2108_);
lean_dec_ref(v_fromType_2107_);
v_tag_2121_ = 0;
v___x_2122_ = lean_box(v___x_2120_);
struct lean_results_1 _res = {v___x_2122_, v_tag_2121_};
return _res;
}
else
{
lean_object* v___x_2123_; lean_object* v___f_2124_; lean_object* v___x_2125_; 
v___x_2123_ = lean_box(v___x_2119_);
v___f_2124_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe___lam__0___boxed), 10, 2);
lean_closure_set(v___f_2124_, 0, v_toType_2108_);
lean_closure_set(v___f_2124_, 1, v___x_2123_);
v___x_2125_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_mkTree___closed__1));
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe_spec__0___redArg(v___x_2125_, v_fromType_2107_, v___f_2124_, v_a_2109_, v_a_2110_, v_a_2111_, v_a_2112_, v_a_2113_, v_a_2114_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe___boxed(lean_object* v_fromType_2128_, lean_object* v_toType_2129_, lean_object* v_a_2130_, lean_object* v_a_2131_, lean_object* v_a_2132_, lean_object* v_a_2133_, lean_object* v_a_2134_, lean_object* v_a_2135_, lean_object* v_a_2136_){
_start:
{
lean_object* v_res_2137_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe(v_fromType_2128_, v_toType_2129_, v_a_2130_, v_a_2131_, v_a_2132_, v_a_2133_, v_a_2134_, v_a_2135_);
v_res_2137_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2137_, 0, _res.v0);
}
lean_dec(v_a_2135_);
lean_dec_ref(v_a_2134_);
lean_dec(v_a_2133_);
lean_dec_ref(v_a_2132_);
lean_dec(v_a_2131_);
lean_dec_ref(v_a_2130_);
return v_res_2137_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe_spec__0_spec__0(lean_object* v_00_u03b1_2138_, lean_object* v_name_2139_, uint8_t v_bi_2140_, lean_object* v_type_2141_, lean_object* v_k_2142_, uint8_t v_kind_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_, lean_object* v___y_2148_, lean_object* v___y_2149_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe_spec__0_spec__0___redArg(v_name_2139_, v_bi_2140_, v_type_2141_, v_k_2142_, v_kind_2143_, v___y_2144_, v___y_2145_, v___y_2146_, v___y_2147_, v___y_2148_, v___y_2149_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2153_, lean_object* v_name_2154_, lean_object* v_bi_2155_, lean_object* v_type_2156_, lean_object* v_k_2157_, lean_object* v_kind_2158_, lean_object* v___y_2159_, lean_object* v___y_2160_, lean_object* v___y_2161_, lean_object* v___y_2162_, lean_object* v___y_2163_, lean_object* v___y_2164_, lean_object* v___y_2165_){
_start:
{
uint8_t v_bi_boxed_2166_; uint8_t v_kind_boxed_2167_; lean_object* v_res_2168_; 
v_bi_boxed_2166_ = lean_unbox(v_bi_2155_);
v_kind_boxed_2167_ = lean_unbox(v_kind_2158_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe_spec__0_spec__0(v_00_u03b1_2153_, v_name_2154_, v_bi_boxed_2166_, v_type_2156_, v_k_2157_, v_kind_boxed_2167_, v___y_2159_, v___y_2160_, v___y_2161_, v___y_2162_, v___y_2163_, v___y_2164_);
v_res_2168_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2168_, 0, _res.v0);
}
lean_dec(v___y_2164_);
lean_dec_ref(v___y_2163_);
lean_dec(v___y_2162_);
lean_dec_ref(v___y_2161_);
lean_dec(v___y_2160_);
lean_dec_ref(v___y_2159_);
return v_res_2168_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe_spec__0(lean_object* v_00_u03b1_2169_, lean_object* v_name_2170_, lean_object* v_type_2171_, lean_object* v_k_2172_, lean_object* v___y_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_, lean_object* v___y_2177_, lean_object* v___y_2178_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe_spec__0___redArg(v_name_2170_, v_type_2171_, v_k_2172_, v___y_2173_, v___y_2174_, v___y_2175_, v___y_2176_, v___y_2177_, v___y_2178_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe_spec__0___boxed(lean_object* v_00_u03b1_2182_, lean_object* v_name_2183_, lean_object* v_type_2184_, lean_object* v_k_2185_, lean_object* v___y_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_, lean_object* v___y_2190_, lean_object* v___y_2191_, lean_object* v___y_2192_){
_start:
{
lean_object* v_res_2193_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe_spec__0(v_00_u03b1_2182_, v_name_2183_, v_type_2184_, v_k_2185_, v___y_2186_, v___y_2187_, v___y_2188_, v___y_2189_, v___y_2190_, v___y_2191_);
v_res_2193_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2193_, 0, _res.v0);
}
lean_dec(v___y_2191_);
lean_dec_ref(v___y_2190_);
lean_dec(v___y_2189_);
lean_dec_ref(v___y_2188_);
lean_dec(v___y_2187_);
lean_dec_ref(v___y_2186_);
return v_res_2193_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_isUnknown(lean_object* v_x_2194_){
_start:
{
switch(lean_ptr_tag(v_x_2194_))
{
case 2:
{
uint8_t v___x_2195_; 
v___x_2195_ = 1;
return v___x_2195_;
}
case 5:
{
lean_object* v_fn_2196_; 
v_fn_2196_ = lean_ctor_get(v_x_2194_, 0);
v_x_2194_ = v_fn_2196_;
goto _start;
}
case 8:
{
lean_object* v_body_2198_; 
v_body_2198_ = lean_ctor_get(v_x_2194_, 3);
v_x_2194_ = v_body_2198_;
goto _start;
}
case 10:
{
lean_object* v_expr_2200_; 
v_expr_2200_ = lean_ctor_get(v_x_2194_, 1);
v_x_2194_ = v_expr_2200_;
goto _start;
}
default: 
{
uint8_t v___x_2202_; 
v___x_2202_ = 0;
return v___x_2202_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_isUnknown___boxed(lean_object* v_x_2203_){
_start:
{
uint8_t v_res_2204_; lean_object* v_r_2205_; 
v_res_2204_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_isUnknown(v_x_2203_);
lean_dec_ref(v_x_2203_);
v_r_2205_ = lean_box(v_res_2204_);
return v_r_2205_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__0___redArg(lean_object* v_e_2206_, lean_object* v___y_2207_){
_start:
{
uint8_t v___x_2209_; 
v___x_2209_ = l_Lean_Expr_hasMVar(v_e_2206_);
if (v___x_2209_ == 0)
{
uint8_t v_tag_2210_; 
v_tag_2210_ = 0;
struct lean_results_1 _res = {v_e_2206_, v_tag_2210_};
return _res;
}
else
{
lean_object* v___x_2211_; lean_object* v_mctx_2212_; lean_object* v___x_2213_; lean_object* v_fst_2214_; lean_object* v_snd_2215_; lean_object* v___x_2216_; lean_object* v_cache_2217_; lean_object* v_zetaDeltaFVarIds_2218_; lean_object* v_postponed_2219_; lean_object* v_diag_2220_; lean_object* v___x_2222_; uint8_t v_isShared_2223_; uint8_t v_isSharedCheck_2229_; 
v___x_2211_ = lean_st_ref_get(v___y_2207_);
v_mctx_2212_ = lean_ctor_get(v___x_2211_, 0);
lean_inc_ref(v_mctx_2212_);
lean_dec(v___x_2211_);
v___x_2213_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_2206_, v_mctx_2212_);
v_fst_2214_ = lean_ctor_get(v___x_2213_, 0);
lean_inc(v_fst_2214_);
v_snd_2215_ = lean_ctor_get(v___x_2213_, 1);
lean_inc(v_snd_2215_);
lean_dec_ref(v___x_2213_);
v___x_2216_ = lean_st_ref_take(v___y_2207_);
v_cache_2217_ = lean_ctor_get(v___x_2216_, 1);
v_zetaDeltaFVarIds_2218_ = lean_ctor_get(v___x_2216_, 2);
v_postponed_2219_ = lean_ctor_get(v___x_2216_, 3);
v_diag_2220_ = lean_ctor_get(v___x_2216_, 4);
v_isSharedCheck_2229_ = !lean_is_exclusive(v___x_2216_);
if (v_isSharedCheck_2229_ == 0)
{
lean_object* v_unused_2230_; 
v_unused_2230_ = lean_ctor_get(v___x_2216_, 0);
lean_dec(v_unused_2230_);
v___x_2222_ = v___x_2216_;
v_isShared_2223_ = v_isSharedCheck_2229_;
goto v_resetjp_2221_;
}
else
{
lean_inc(v_diag_2220_);
lean_inc(v_postponed_2219_);
lean_inc(v_zetaDeltaFVarIds_2218_);
lean_inc(v_cache_2217_);
lean_dec(v___x_2216_);
v___x_2222_ = lean_box(0);
v_isShared_2223_ = v_isSharedCheck_2229_;
goto v_resetjp_2221_;
}
v_resetjp_2221_:
{
lean_object* v___x_2225_; 
if (v_isShared_2223_ == 0)
{
lean_ctor_set(v___x_2222_, 0, v_snd_2215_);
v___x_2225_ = v___x_2222_;
goto v_reusejp_2224_;
}
else
{
lean_object* v_reuseFailAlloc_2228_; 
v_reuseFailAlloc_2228_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2228_, 0, v_snd_2215_);
lean_ctor_set(v_reuseFailAlloc_2228_, 1, v_cache_2217_);
lean_ctor_set(v_reuseFailAlloc_2228_, 2, v_zetaDeltaFVarIds_2218_);
lean_ctor_set(v_reuseFailAlloc_2228_, 3, v_postponed_2219_);
lean_ctor_set(v_reuseFailAlloc_2228_, 4, v_diag_2220_);
v___x_2225_ = v_reuseFailAlloc_2228_;
goto v_reusejp_2224_;
}
v_reusejp_2224_:
{
lean_object* v___x_2226_; uint8_t v_tag_2227_; 
v___x_2226_ = lean_st_ref_put(v___y_2207_, v___x_2225_);
v_tag_2227_ = 0;
struct lean_results_1 _res = {v_fst_2214_, v_tag_2227_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__0___redArg___boxed(lean_object* v_e_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_){
_start:
{
lean_object* v_res_2234_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__0___redArg(v_e_2231_, v___y_2232_);
v_res_2234_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2234_, 0, _res.v0);
}
lean_dec(v___y_2232_);
return v_res_2234_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__0(lean_object* v_e_2235_, lean_object* v___y_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_, lean_object* v___y_2242_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__0___redArg(v_e_2235_, v___y_2240_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__0___boxed(lean_object* v_e_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_, lean_object* v___y_2254_){
_start:
{
lean_object* v_res_2255_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__0(v_e_2246_, v___y_2247_, v___y_2248_, v___y_2249_, v___y_2250_, v___y_2251_, v___y_2252_, v___y_2253_);
v_res_2255_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2255_, 0, _res.v0);
}
lean_dec(v___y_2253_);
lean_dec_ref(v___y_2252_);
lean_dec(v___y_2251_);
lean_dec_ref(v___y_2250_);
lean_dec(v___y_2249_);
lean_dec_ref(v___y_2248_);
lean_dec(v___y_2247_);
return v_res_2255_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__1___redArg___lam__0(lean_object* v_k_2256_, lean_object* v___y_2257_, lean_object* v___y_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_, lean_object* v___y_2261_, lean_object* v___y_2262_, lean_object* v___y_2263_){
_start:
{
lean_object* v___x_2265_; 
lean_inc(v___y_2259_);
lean_inc_ref(v___y_2258_);
lean_inc(v___y_2257_);
v___x_2265_ = lean_apply_8(v_k_2256_, v___y_2257_, v___y_2258_, v___y_2259_, v___y_2260_, v___y_2261_, v___y_2262_, v___y_2263_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2265_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2265_);
lean_dec_ref(v___x_2265_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__1___redArg___lam__0___boxed(lean_object* v_k_2266_, lean_object* v___y_2267_, lean_object* v___y_2268_, lean_object* v___y_2269_, lean_object* v___y_2270_, lean_object* v___y_2271_, lean_object* v___y_2272_, lean_object* v___y_2273_, lean_object* v___y_2274_){
_start:
{
lean_object* v_res_2275_; 
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__1___redArg___lam__0(v_k_2266_, v___y_2267_, v___y_2268_, v___y_2269_, v___y_2270_, v___y_2271_, v___y_2272_, v___y_2273_);
v_res_2275_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2275_, 0, _res.v0);
}
lean_dec(v___y_2269_);
lean_dec_ref(v___y_2268_);
lean_dec(v___y_2267_);
return v_res_2275_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__1___redArg(lean_object* v_k_2276_, uint8_t v_allowLevelAssignments_2277_, lean_object* v___y_2278_, lean_object* v___y_2279_, lean_object* v___y_2280_, lean_object* v___y_2281_, lean_object* v___y_2282_, lean_object* v___y_2283_, lean_object* v___y_2284_){
_start:
{
lean_object* v___f_2286_; lean_object* v___y_2287_; uint8_t v___y_2288_; 
lean_inc(v___y_2280_);
lean_inc_ref(v___y_2279_);
lean_inc(v___y_2278_);
v___f_2286_ = lean_alloc_closure((void*)(l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__1___redArg___lam__0___boxed), 9, 4);
lean_closure_set(v___f_2286_, 0, v_k_2276_);
lean_closure_set(v___f_2286_, 1, v___y_2278_);
lean_closure_set(v___f_2286_, 2, v___y_2279_);
lean_closure_set(v___f_2286_, 3, v___y_2280_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_box(0), v_allowLevelAssignments_2277_, v___f_2286_, v___y_2281_, v___y_2282_, v___y_2283_, v___y_2284_);
v___y_2287_ = _res.v0;
v___y_2288_ = _res.v1;
}
if (v___y_2288_ == 0)
{
struct lean_results_1 _res = {v___y_2287_, v___y_2288_};
return _res;
}
else
{
uint8_t v_tag_2289_; 
v_tag_2289_ = 1;
struct lean_results_1 _res = {v___y_2287_, v_tag_2289_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__1___redArg___boxed(lean_object* v_k_2290_, lean_object* v_allowLevelAssignments_2291_, lean_object* v___y_2292_, lean_object* v___y_2293_, lean_object* v___y_2294_, lean_object* v___y_2295_, lean_object* v___y_2296_, lean_object* v___y_2297_, lean_object* v___y_2298_, lean_object* v___y_2299_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_2300_; lean_object* v_res_2301_; 
v_allowLevelAssignments_boxed_2300_ = lean_unbox(v_allowLevelAssignments_2291_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__1___redArg(v_k_2290_, v_allowLevelAssignments_boxed_2300_, v___y_2292_, v___y_2293_, v___y_2294_, v___y_2295_, v___y_2296_, v___y_2297_, v___y_2298_);
v_res_2301_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2301_, 0, _res.v0);
}
lean_dec(v___y_2298_);
lean_dec_ref(v___y_2297_);
lean_dec(v___y_2296_);
lean_dec_ref(v___y_2295_);
lean_dec(v___y_2294_);
lean_dec_ref(v___y_2293_);
lean_dec(v___y_2292_);
return v_res_2301_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__1(lean_object* v_00_u03b1_2302_, lean_object* v_k_2303_, uint8_t v_allowLevelAssignments_2304_, lean_object* v___y_2305_, lean_object* v___y_2306_, lean_object* v___y_2307_, lean_object* v___y_2308_, lean_object* v___y_2309_, lean_object* v___y_2310_, lean_object* v___y_2311_){
_start:
{
return l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__1___redArg(v_k_2303_, v_allowLevelAssignments_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_, v___y_2311_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__1___boxed(lean_object* v_00_u03b1_2315_, lean_object* v_k_2316_, lean_object* v_allowLevelAssignments_2317_, lean_object* v___y_2318_, lean_object* v___y_2319_, lean_object* v___y_2320_, lean_object* v___y_2321_, lean_object* v___y_2322_, lean_object* v___y_2323_, lean_object* v___y_2324_, lean_object* v___y_2325_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_2326_; lean_object* v_res_2327_; 
v_allowLevelAssignments_boxed_2326_ = lean_unbox(v_allowLevelAssignments_2317_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__1(v_00_u03b1_2315_, v_k_2316_, v_allowLevelAssignments_boxed_2326_, v___y_2318_, v___y_2319_, v___y_2320_, v___y_2321_, v___y_2322_, v___y_2323_, v___y_2324_);
v_res_2327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2327_, 0, _res.v0);
}
lean_dec(v___y_2324_);
lean_dec_ref(v___y_2323_);
lean_dec(v___y_2322_);
lean_dec_ref(v___y_2321_);
lean_dec(v___y_2320_);
lean_dec_ref(v___y_2319_);
lean_dec(v___y_2318_);
return v_res_2327_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___lam__0(uint8_t v___x_2328_, lean_object* v_val_2329_, lean_object* v___x_2330_, lean_object* v___y_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_, lean_object* v___y_2334_, lean_object* v___y_2335_, lean_object* v___y_2336_, lean_object* v___y_2337_){
_start:
{
lean_object* v___x_2339_; uint8_t v_foApprox_2340_; uint8_t v_ctxApprox_2341_; uint8_t v_quasiPatternApprox_2342_; uint8_t v_constApprox_2343_; uint8_t v_unificationHints_2344_; uint8_t v_proofIrrelevance_2345_; uint8_t v_assignSyntheticOpaque_2346_; uint8_t v_offsetCnstrs_2347_; uint8_t v_transparency_2348_; uint8_t v_etaStruct_2349_; uint8_t v_univApprox_2350_; uint8_t v_iota_2351_; uint8_t v_beta_2352_; uint8_t v_proj_2353_; uint8_t v_zeta_2354_; uint8_t v_zetaDelta_2355_; uint8_t v_zetaUnused_2356_; uint8_t v_zetaHave_2357_; uint8_t v_canUnfoldPredicateConfig_2358_; uint8_t v_stringLitToCtor_2359_; lean_object* v___x_2361_; uint8_t v_isShared_2362_; uint8_t v_isSharedCheck_2381_; 
v___x_2339_ = l_Lean_Meta_Context_config(v___y_2334_);
v_foApprox_2340_ = lean_ctor_get_uint8(v___x_2339_, 0);
v_ctxApprox_2341_ = lean_ctor_get_uint8(v___x_2339_, 1);
v_quasiPatternApprox_2342_ = lean_ctor_get_uint8(v___x_2339_, 2);
v_constApprox_2343_ = lean_ctor_get_uint8(v___x_2339_, 3);
v_unificationHints_2344_ = lean_ctor_get_uint8(v___x_2339_, 5);
v_proofIrrelevance_2345_ = lean_ctor_get_uint8(v___x_2339_, 6);
v_assignSyntheticOpaque_2346_ = lean_ctor_get_uint8(v___x_2339_, 7);
v_offsetCnstrs_2347_ = lean_ctor_get_uint8(v___x_2339_, 8);
v_transparency_2348_ = lean_ctor_get_uint8(v___x_2339_, 9);
v_etaStruct_2349_ = lean_ctor_get_uint8(v___x_2339_, 10);
v_univApprox_2350_ = lean_ctor_get_uint8(v___x_2339_, 11);
v_iota_2351_ = lean_ctor_get_uint8(v___x_2339_, 12);
v_beta_2352_ = lean_ctor_get_uint8(v___x_2339_, 13);
v_proj_2353_ = lean_ctor_get_uint8(v___x_2339_, 14);
v_zeta_2354_ = lean_ctor_get_uint8(v___x_2339_, 15);
v_zetaDelta_2355_ = lean_ctor_get_uint8(v___x_2339_, 16);
v_zetaUnused_2356_ = lean_ctor_get_uint8(v___x_2339_, 17);
v_zetaHave_2357_ = lean_ctor_get_uint8(v___x_2339_, 18);
v_canUnfoldPredicateConfig_2358_ = lean_ctor_get_uint8(v___x_2339_, 19);
v_stringLitToCtor_2359_ = lean_ctor_get_uint8(v___x_2339_, 20);
v_isSharedCheck_2381_ = !lean_is_exclusive(v___x_2339_);
if (v_isSharedCheck_2381_ == 0)
{
v___x_2361_ = v___x_2339_;
v_isShared_2362_ = v_isSharedCheck_2381_;
goto v_resetjp_2360_;
}
else
{
lean_dec(v___x_2339_);
v___x_2361_ = lean_box(0);
v_isShared_2362_ = v_isSharedCheck_2381_;
goto v_resetjp_2360_;
}
v_resetjp_2360_:
{
uint8_t v_trackZetaDelta_2363_; lean_object* v_zetaDeltaSet_2364_; lean_object* v_lctx_2365_; lean_object* v_localInstances_2366_; lean_object* v_defEqCtx_x3f_2367_; lean_object* v_synthPendingDepth_2368_; lean_object* v_customCanUnfoldPredicate_x3f_2369_; uint8_t v_univApprox_2370_; uint8_t v_inTypeClassResolution_2371_; uint8_t v_cacheInferType_2372_; lean_object* v___x_2374_; 
v_trackZetaDelta_2363_ = lean_ctor_get_uint8(v___y_2334_, sizeof(void*)*7);
v_zetaDeltaSet_2364_ = lean_ctor_get(v___y_2334_, 1);
v_lctx_2365_ = lean_ctor_get(v___y_2334_, 2);
v_localInstances_2366_ = lean_ctor_get(v___y_2334_, 3);
v_defEqCtx_x3f_2367_ = lean_ctor_get(v___y_2334_, 4);
v_synthPendingDepth_2368_ = lean_ctor_get(v___y_2334_, 5);
v_customCanUnfoldPredicate_x3f_2369_ = lean_ctor_get(v___y_2334_, 6);
v_univApprox_2370_ = lean_ctor_get_uint8(v___y_2334_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2371_ = lean_ctor_get_uint8(v___y_2334_, sizeof(void*)*7 + 2);
v_cacheInferType_2372_ = lean_ctor_get_uint8(v___y_2334_, sizeof(void*)*7 + 3);
if (v_isShared_2362_ == 0)
{
v___x_2374_ = v___x_2361_;
goto v_reusejp_2373_;
}
else
{
lean_object* v_reuseFailAlloc_2380_; 
v_reuseFailAlloc_2380_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v_reuseFailAlloc_2380_, 0, v_foApprox_2340_);
lean_ctor_set_uint8(v_reuseFailAlloc_2380_, 1, v_ctxApprox_2341_);
lean_ctor_set_uint8(v_reuseFailAlloc_2380_, 2, v_quasiPatternApprox_2342_);
lean_ctor_set_uint8(v_reuseFailAlloc_2380_, 3, v_constApprox_2343_);
lean_ctor_set_uint8(v_reuseFailAlloc_2380_, 5, v_unificationHints_2344_);
lean_ctor_set_uint8(v_reuseFailAlloc_2380_, 6, v_proofIrrelevance_2345_);
lean_ctor_set_uint8(v_reuseFailAlloc_2380_, 7, v_assignSyntheticOpaque_2346_);
lean_ctor_set_uint8(v_reuseFailAlloc_2380_, 8, v_offsetCnstrs_2347_);
lean_ctor_set_uint8(v_reuseFailAlloc_2380_, 9, v_transparency_2348_);
lean_ctor_set_uint8(v_reuseFailAlloc_2380_, 10, v_etaStruct_2349_);
lean_ctor_set_uint8(v_reuseFailAlloc_2380_, 11, v_univApprox_2350_);
lean_ctor_set_uint8(v_reuseFailAlloc_2380_, 12, v_iota_2351_);
lean_ctor_set_uint8(v_reuseFailAlloc_2380_, 13, v_beta_2352_);
lean_ctor_set_uint8(v_reuseFailAlloc_2380_, 14, v_proj_2353_);
lean_ctor_set_uint8(v_reuseFailAlloc_2380_, 15, v_zeta_2354_);
lean_ctor_set_uint8(v_reuseFailAlloc_2380_, 16, v_zetaDelta_2355_);
lean_ctor_set_uint8(v_reuseFailAlloc_2380_, 17, v_zetaUnused_2356_);
lean_ctor_set_uint8(v_reuseFailAlloc_2380_, 18, v_zetaHave_2357_);
lean_ctor_set_uint8(v_reuseFailAlloc_2380_, 19, v_canUnfoldPredicateConfig_2358_);
lean_ctor_set_uint8(v_reuseFailAlloc_2380_, 20, v_stringLitToCtor_2359_);
v___x_2374_ = v_reuseFailAlloc_2380_;
goto v_reusejp_2373_;
}
v_reusejp_2373_:
{
uint64_t v___x_2375_; lean_object* v___x_2376_; lean_object* v___x_2377_; lean_object* v___y_2378_; uint8_t v___y_2379_; 
lean_ctor_set_uint8(v___x_2374_, 4, v___x_2328_);
v___x_2375_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_2374_);
v___x_2376_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2376_, 0, v___x_2374_);
lean_ctor_set_uint64(v___x_2376_, sizeof(void*)*1, v___x_2375_);
lean_inc(v_customCanUnfoldPredicate_x3f_2369_);
lean_inc(v_synthPendingDepth_2368_);
lean_inc(v_defEqCtx_x3f_2367_);
lean_inc_ref(v_localInstances_2366_);
lean_inc_ref(v_lctx_2365_);
lean_inc(v_zetaDeltaSet_2364_);
v___x_2377_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2377_, 0, v___x_2376_);
lean_ctor_set(v___x_2377_, 1, v_zetaDeltaSet_2364_);
lean_ctor_set(v___x_2377_, 2, v_lctx_2365_);
lean_ctor_set(v___x_2377_, 3, v_localInstances_2366_);
lean_ctor_set(v___x_2377_, 4, v_defEqCtx_x3f_2367_);
lean_ctor_set(v___x_2377_, 5, v_synthPendingDepth_2368_);
lean_ctor_set(v___x_2377_, 6, v_customCanUnfoldPredicate_x3f_2369_);
lean_ctor_set_uint8(v___x_2377_, sizeof(void*)*7, v_trackZetaDelta_2363_);
lean_ctor_set_uint8(v___x_2377_, sizeof(void*)*7 + 1, v_univApprox_2370_);
lean_ctor_set_uint8(v___x_2377_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2371_);
lean_ctor_set_uint8(v___x_2377_, sizeof(void*)*7 + 3, v_cacheInferType_2372_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEqGuarded(v_val_2329_, v___x_2330_, v___x_2377_, v___y_2335_, v___y_2336_, v___y_2337_);
v___y_2378_ = _res.v0;
v___y_2379_ = _res.v1;
}
lean_dec_ref_known(v___x_2377_, 7);
struct lean_results_1 _res = {v___y_2378_, v___y_2379_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___lam__0___boxed(lean_object* v___x_2382_, lean_object* v_val_2383_, lean_object* v___x_2384_, lean_object* v___y_2385_, lean_object* v___y_2386_, lean_object* v___y_2387_, lean_object* v___y_2388_, lean_object* v___y_2389_, lean_object* v___y_2390_, lean_object* v___y_2391_, lean_object* v___y_2392_){
_start:
{
uint8_t v___x_13386__boxed_2393_; lean_object* v_res_2394_; 
v___x_13386__boxed_2393_ = lean_unbox(v___x_2382_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___lam__0(v___x_13386__boxed_2393_, v_val_2383_, v___x_2384_, v___y_2385_, v___y_2386_, v___y_2387_, v___y_2388_, v___y_2389_, v___y_2390_, v___y_2391_);
v_res_2394_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2394_, 0, _res.v0);
}
lean_dec(v___y_2391_);
lean_dec_ref(v___y_2390_);
lean_dec(v___y_2389_);
lean_dec_ref(v___y_2388_);
lean_dec(v___y_2387_);
lean_dec_ref(v___y_2386_);
lean_dec(v___y_2385_);
return v_res_2394_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__2___redArg(lean_object* v_cls_2398_, lean_object* v_msg_2399_, lean_object* v___y_2400_, lean_object* v___y_2401_, lean_object* v___y_2402_, lean_object* v___y_2403_){
_start:
{
lean_object* v_ref_2405_; lean_object* v___y_2406_; uint8_t v___y_2407_; lean_object* v___x_2408_; lean_object* v_traceState_2409_; lean_object* v_env_2410_; lean_object* v_nextMacroScope_2411_; lean_object* v_ngen_2412_; lean_object* v_auxDeclNGen_2413_; lean_object* v_cache_2414_; lean_object* v_recordedDeps_2415_; lean_object* v_messages_2416_; lean_object* v_infoState_2417_; lean_object* v_snapshotTasks_2418_; lean_object* v___x_2420_; uint8_t v_isShared_2421_; uint8_t v_isSharedCheck_2446_; 
v_ref_2405_ = lean_ctor_get(v___y_2402_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__0(v_msg_2399_, v___y_2400_, v___y_2401_, v___y_2402_, v___y_2403_);
v___y_2406_ = _res.v0;
v___y_2407_ = _res.v1;
}
v___x_2408_ = lean_st_ref_take(v___y_2403_);
v_traceState_2409_ = lean_ctor_get(v___x_2408_, 4);
v_env_2410_ = lean_ctor_get(v___x_2408_, 0);
v_nextMacroScope_2411_ = lean_ctor_get(v___x_2408_, 1);
v_ngen_2412_ = lean_ctor_get(v___x_2408_, 2);
v_auxDeclNGen_2413_ = lean_ctor_get(v___x_2408_, 3);
v_cache_2414_ = lean_ctor_get(v___x_2408_, 5);
v_recordedDeps_2415_ = lean_ctor_get(v___x_2408_, 6);
v_messages_2416_ = lean_ctor_get(v___x_2408_, 7);
v_infoState_2417_ = lean_ctor_get(v___x_2408_, 8);
v_snapshotTasks_2418_ = lean_ctor_get(v___x_2408_, 9);
v_isSharedCheck_2446_ = !lean_is_exclusive(v___x_2408_);
if (v_isSharedCheck_2446_ == 0)
{
v___x_2420_ = v___x_2408_;
v_isShared_2421_ = v_isSharedCheck_2446_;
goto v_resetjp_2419_;
}
else
{
lean_inc(v_snapshotTasks_2418_);
lean_inc(v_infoState_2417_);
lean_inc(v_messages_2416_);
lean_inc(v_recordedDeps_2415_);
lean_inc(v_cache_2414_);
lean_inc(v_traceState_2409_);
lean_inc(v_auxDeclNGen_2413_);
lean_inc(v_ngen_2412_);
lean_inc(v_nextMacroScope_2411_);
lean_inc(v_env_2410_);
lean_dec(v___x_2408_);
v___x_2420_ = lean_box(0);
v_isShared_2421_ = v_isSharedCheck_2446_;
goto v_resetjp_2419_;
}
v_resetjp_2419_:
{
uint64_t v_tid_2422_; lean_object* v_traces_2423_; lean_object* v___x_2425_; uint8_t v_isShared_2426_; uint8_t v_isSharedCheck_2445_; 
v_tid_2422_ = lean_ctor_get_uint64(v_traceState_2409_, sizeof(void*)*1);
v_traces_2423_ = lean_ctor_get(v_traceState_2409_, 0);
v_isSharedCheck_2445_ = !lean_is_exclusive(v_traceState_2409_);
if (v_isSharedCheck_2445_ == 0)
{
v___x_2425_ = v_traceState_2409_;
v_isShared_2426_ = v_isSharedCheck_2445_;
goto v_resetjp_2424_;
}
else
{
lean_inc(v_traces_2423_);
lean_dec(v_traceState_2409_);
v___x_2425_ = lean_box(0);
v_isShared_2426_ = v_isSharedCheck_2445_;
goto v_resetjp_2424_;
}
v_resetjp_2424_:
{
lean_object* v___x_2427_; lean_object* v___x_2428_; double v___x_2429_; uint8_t v___x_2430_; lean_object* v___x_2431_; lean_object* v___x_2432_; lean_object* v___x_2433_; lean_object* v___x_2434_; lean_object* v___x_2435_; lean_object* v___x_2436_; lean_object* v___x_2438_; 
v___x_2427_ = lean_box(0);
v___x_2428_ = lean_box(0);
v___x_2429_ = lean_float_of_bits(0ULL);
v___x_2430_ = 0;
v___x_2431_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__2___redArg___closed__0));
v___x_2432_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2432_, 0, v_cls_2398_);
lean_ctor_set(v___x_2432_, 1, v___x_2428_);
lean_ctor_set(v___x_2432_, 2, v___x_2431_);
lean_ctor_set_float(v___x_2432_, sizeof(void*)*3, v___x_2429_);
lean_ctor_set_float(v___x_2432_, sizeof(void*)*3 + 8, v___x_2429_);
lean_ctor_set_uint8(v___x_2432_, sizeof(void*)*3 + 16, v___x_2430_);
v___x_2433_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__2___redArg___closed__1));
v___x_2434_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2434_, 0, v___x_2432_);
lean_ctor_set(v___x_2434_, 1, v___y_2406_);
lean_ctor_set(v___x_2434_, 2, v___x_2433_);
lean_inc(v_ref_2405_);
v___x_2435_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2435_, 0, v_ref_2405_);
lean_ctor_set(v___x_2435_, 1, v___x_2434_);
v___x_2436_ = l_Lean_PersistentArray_push___redArg(v_traces_2423_, v___x_2435_);
if (v_isShared_2426_ == 0)
{
lean_ctor_set(v___x_2425_, 0, v___x_2436_);
v___x_2438_ = v___x_2425_;
goto v_reusejp_2437_;
}
else
{
lean_object* v_reuseFailAlloc_2444_; 
v_reuseFailAlloc_2444_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2444_, 0, v___x_2436_);
lean_ctor_set_uint64(v_reuseFailAlloc_2444_, sizeof(void*)*1, v_tid_2422_);
v___x_2438_ = v_reuseFailAlloc_2444_;
goto v_reusejp_2437_;
}
v_reusejp_2437_:
{
lean_object* v___x_2440_; 
if (v_isShared_2421_ == 0)
{
lean_ctor_set(v___x_2420_, 4, v___x_2438_);
v___x_2440_ = v___x_2420_;
goto v_reusejp_2439_;
}
else
{
lean_object* v_reuseFailAlloc_2443_; 
v_reuseFailAlloc_2443_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2443_, 0, v_env_2410_);
lean_ctor_set(v_reuseFailAlloc_2443_, 1, v_nextMacroScope_2411_);
lean_ctor_set(v_reuseFailAlloc_2443_, 2, v_ngen_2412_);
lean_ctor_set(v_reuseFailAlloc_2443_, 3, v_auxDeclNGen_2413_);
lean_ctor_set(v_reuseFailAlloc_2443_, 4, v___x_2438_);
lean_ctor_set(v_reuseFailAlloc_2443_, 5, v_cache_2414_);
lean_ctor_set(v_reuseFailAlloc_2443_, 6, v_recordedDeps_2415_);
lean_ctor_set(v_reuseFailAlloc_2443_, 7, v_messages_2416_);
lean_ctor_set(v_reuseFailAlloc_2443_, 8, v_infoState_2417_);
lean_ctor_set(v_reuseFailAlloc_2443_, 9, v_snapshotTasks_2418_);
v___x_2440_ = v_reuseFailAlloc_2443_;
goto v_reusejp_2439_;
}
v_reusejp_2439_:
{
lean_object* v___x_2441_; uint8_t v_tag_2442_; 
v___x_2441_ = lean_st_ref_put(v___y_2403_, v___x_2440_);
v_tag_2442_ = 0;
struct lean_results_1 _res = {v___x_2427_, v_tag_2442_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__2___redArg___boxed(lean_object* v_cls_2447_, lean_object* v_msg_2448_, lean_object* v___y_2449_, lean_object* v___y_2450_, lean_object* v___y_2451_, lean_object* v___y_2452_, lean_object* v___y_2453_){
_start:
{
lean_object* v_res_2454_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__2___redArg(v_cls_2447_, v_msg_2448_, v___y_2449_, v___y_2450_, v___y_2451_, v___y_2452_);
v_res_2454_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2454_, 0, _res.v0);
}
lean_dec(v___y_2452_);
lean_dec_ref(v___y_2451_);
lean_dec(v___y_2450_);
lean_dec_ref(v___y_2449_);
return v_res_2454_;
}
}
static lean_object* _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__3(void){
_start:
{
lean_object* v___x_2461_; lean_object* v___x_2462_; lean_object* v___x_2463_; 
v___x_2461_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__0));
v___x_2462_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__2));
v___x_2463_ = l_Lean_Name_append(v___x_2462_, v___x_2461_);
return v___x_2463_;
}
}
static lean_object* _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__5(void){
_start:
{
lean_object* v___x_2465_; lean_object* v___x_2466_; 
v___x_2465_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__4));
v___x_2466_ = l_Lean_stringToMessageData(v___x_2465_);
return v___x_2466_;
}
}
static lean_object* _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__7(void){
_start:
{
lean_object* v___x_2468_; lean_object* v___x_2469_; 
v___x_2468_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__6));
v___x_2469_ = l_Lean_stringToMessageData(v___x_2468_);
return v___x_2469_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go(lean_object* v_t_2470_, lean_object* v_a_2471_, lean_object* v_a_2472_, lean_object* v_a_2473_, lean_object* v_a_2474_, lean_object* v_a_2475_, lean_object* v_a_2476_, lean_object* v_a_2477_){
_start:
{
lean_object* v___x_2479_; uint8_t v_hasUncomparable_2480_; 
v___x_2479_ = lean_st_ref_get(v_a_2471_);
v_hasUncomparable_2480_ = lean_ctor_get_uint8(v___x_2479_, sizeof(void*)*1);
lean_dec(v___x_2479_);
if (v_hasUncomparable_2480_ == 0)
{
switch(lean_ptr_tag(v_t_2470_))
{
case 0:
{
lean_object* v_val_2481_; uint8_t v___x_2482_; lean_object* v___y_2484_; lean_object* v___x_2498_; 
v_val_2481_ = lean_ctor_get(v_t_2470_, 2);
lean_inc_ref(v_val_2481_);
lean_dec_ref_known(v_t_2470_, 3);
v___x_2482_ = 1;
v___x_2498_ = lean_infer_type(v_val_2481_, v_a_2474_, v_a_2475_, v_a_2476_, v_a_2477_);
if (lean_ptr_tag(v___x_2498_) == 0)
{
lean_object* v_a_2499_; lean_object* v___x_2501_; uint8_t v_isShared_2502_; uint8_t v_isSharedCheck_2595_; 
v_a_2499_ = lean_ctor_get(v___x_2498_, 0);
v_isSharedCheck_2595_ = !lean_is_exclusive(v___x_2498_);
if (v_isSharedCheck_2595_ == 0)
{
v___x_2501_ = v___x_2498_;
v_isShared_2502_ = v_isSharedCheck_2595_;
goto v_resetjp_2500_;
}
else
{
lean_inc(v_a_2499_);
lean_dec(v___x_2498_);
v___x_2501_ = lean_box(0);
v_isShared_2502_ = v_isSharedCheck_2595_;
goto v_resetjp_2500_;
}
v_resetjp_2500_:
{
lean_object* v___y_2503_; uint8_t v___y_2504_; lean_object* v___x_2505_; uint8_t v___x_2506_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__0___redArg(v_a_2499_, v_a_2475_);
v___y_2503_ = _res.v0;
v___y_2504_ = _res.v1;
}
v___x_2505_ = l_Lean_Expr_cleanupAnnotations(v___y_2503_);
lean_dec(v___y_2503_);
v___x_2506_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_isUnknown(v___x_2505_);
if (v___x_2506_ == 0)
{
lean_object* v___x_2507_; lean_object* v_max_x3f_2508_; 
v___x_2507_ = lean_st_ref_get(v_a_2471_);
v_max_x3f_2508_ = lean_ctor_get(v___x_2507_, 0);
lean_inc(v_max_x3f_2508_);
lean_dec(v___x_2507_);
if (!lean_is_scalar(v_max_x3f_2508_))
{
lean_object* v_val_2526_; lean_object* v___x_2528_; uint8_t v_isShared_2529_; uint8_t v_isSharedCheck_2581_; 
lean_del_object(v___x_2501_);
v_val_2526_ = lean_ctor_get(v_max_x3f_2508_, 0);
v_isSharedCheck_2581_ = !lean_is_exclusive(v_max_x3f_2508_);
if (v_isSharedCheck_2581_ == 0)
{
v___x_2528_ = v_max_x3f_2508_;
v_isShared_2529_ = v_isSharedCheck_2581_;
goto v_resetjp_2527_;
}
else
{
lean_inc(v_val_2526_);
lean_dec(v_max_x3f_2508_);
v___x_2528_ = lean_box(0);
v_isShared_2529_ = v_isSharedCheck_2581_;
goto v_resetjp_2527_;
}
v_resetjp_2527_:
{
lean_object* v___x_2530_; lean_object* v___f_2531_; lean_object* v___y_2532_; uint8_t v___y_2533_; 
v___x_2530_ = lean_box(v___x_2482_);
lean_inc_ref(v___x_2505_);
lean_inc(v_val_2526_);
v___f_2531_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___lam__0___boxed), 11, 3);
lean_closure_set(v___f_2531_, 0, v___x_2530_);
lean_closure_set(v___f_2531_, 1, v_val_2526_);
lean_closure_set(v___f_2531_, 2, v___x_2505_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__1___redArg(v___f_2531_, v___x_2506_, v_a_2471_, v_a_2472_, v_a_2473_, v_a_2474_, v_a_2475_, v_a_2476_, v_a_2477_);
v___y_2532_ = _res.v0;
v___y_2533_ = _res.v1;
}
if (v___y_2533_ == 0)
{
uint8_t v___x_2534_; 
v___x_2534_ = lean_unbox(v___y_2532_);
lean_dec(v___y_2532_);
if (v___x_2534_ == 0)
{
lean_object* v___y_2535_; uint8_t v___y_2536_; 
lean_inc(v_val_2526_);
lean_inc_ref(v___x_2505_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe(v___x_2505_, v_val_2526_, v_a_2472_, v_a_2473_, v_a_2474_, v_a_2475_, v_a_2476_, v_a_2477_);
v___y_2535_ = _res.v0;
v___y_2536_ = _res.v1;
}
if (v___y_2536_ == 0)
{
uint8_t v___x_2537_; 
v___x_2537_ = lean_unbox(v___y_2535_);
lean_dec(v___y_2535_);
if (v___x_2537_ == 0)
{
lean_object* v___y_2538_; uint8_t v___y_2539_; 
lean_inc_ref(v___x_2505_);
lean_inc(v_val_2526_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasCoe(v_val_2526_, v___x_2505_, v_a_2472_, v_a_2473_, v_a_2474_, v_a_2475_, v_a_2476_, v_a_2477_);
v___y_2538_ = _res.v0;
v___y_2539_ = _res.v1;
}
if (v___y_2539_ == 0)
{
uint8_t v___x_2540_; 
v___x_2540_ = lean_unbox(v___y_2538_);
lean_dec(v___y_2538_);
if (v___x_2540_ == 0)
{
lean_object* v_toCold_2541_; lean_object* v_options_2542_; uint8_t v_hasTrace_2543_; 
lean_del_object(v___x_2528_);
v_toCold_2541_ = lean_ctor_get(v_a_2476_, 0);
v_options_2542_ = lean_ctor_get(v_toCold_2541_, 2);
v_hasTrace_2543_ = lean_ctor_get_uint8(v_options_2542_, sizeof(void*)*1);
if (v_hasTrace_2543_ == 0)
{
lean_dec(v_val_2526_);
lean_dec_ref(v___x_2505_);
v___y_2484_ = v_a_2471_;
goto v___jp_2483_;
}
else
{
lean_object* v_inheritedTraceOptions_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; uint8_t v___x_2547_; 
v_inheritedTraceOptions_2544_ = lean_ctor_get(v_toCold_2541_, 11);
v___x_2545_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__0));
v___x_2546_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__3, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__3_once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__3);
v___x_2547_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2544_, v_options_2542_, v___x_2546_);
if (v___x_2547_ == 0)
{
lean_dec(v_val_2526_);
lean_dec_ref(v___x_2505_);
v___y_2484_ = v_a_2471_;
goto v___jp_2483_;
}
else
{
lean_object* v___x_2548_; lean_object* v___x_2549_; lean_object* v___x_2550_; lean_object* v___x_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v___y_2555_; uint8_t v___y_2556_; 
v___x_2548_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__5, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__5_once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__5);
v___x_2549_ = l_Lean_MessageData_ofExpr(v_val_2526_);
v___x_2550_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2550_, 0, v___x_2548_);
lean_ctor_set(v___x_2550_, 1, v___x_2549_);
v___x_2551_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__7, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__7_once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__7);
v___x_2552_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2552_, 0, v___x_2550_);
lean_ctor_set(v___x_2552_, 1, v___x_2551_);
v___x_2553_ = l_Lean_MessageData_ofExpr(v___x_2505_);
v___x_2554_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2554_, 0, v___x_2552_);
lean_ctor_set(v___x_2554_, 1, v___x_2553_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__2___redArg(v___x_2545_, v___x_2554_, v_a_2474_, v_a_2475_, v_a_2476_, v_a_2477_);
v___y_2555_ = _res.v0;
v___y_2556_ = _res.v1;
}
if (v___y_2556_ == 0)
{
lean_dec(v___y_2555_);
v___y_2484_ = v_a_2471_;
goto v___jp_2483_;
}
else
{
struct lean_results_1 _res = {v___y_2555_, v___y_2556_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2557_; uint8_t v_hasUncomparable_2558_; uint8_t v_hasUnknown_2559_; lean_object* v___x_2561_; uint8_t v_isShared_2562_; uint8_t v_isSharedCheck_2572_; 
lean_dec(v_val_2526_);
v___x_2557_ = lean_st_ref_take(v_a_2471_);
v_hasUncomparable_2558_ = lean_ctor_get_uint8(v___x_2557_, sizeof(void*)*1);
v_hasUnknown_2559_ = lean_ctor_get_uint8(v___x_2557_, sizeof(void*)*1 + 1);
v_isSharedCheck_2572_ = !lean_is_exclusive(v___x_2557_);
if (v_isSharedCheck_2572_ == 0)
{
lean_object* v_unused_2573_; 
v_unused_2573_ = lean_ctor_get(v___x_2557_, 0);
lean_dec(v_unused_2573_);
v___x_2561_ = v___x_2557_;
v_isShared_2562_ = v_isSharedCheck_2572_;
goto v_resetjp_2560_;
}
else
{
lean_dec(v___x_2557_);
v___x_2561_ = lean_box(0);
v_isShared_2562_ = v_isSharedCheck_2572_;
goto v_resetjp_2560_;
}
v_resetjp_2560_:
{
lean_object* v___x_2563_; lean_object* v___x_2565_; 
v___x_2563_ = lean_box(0);
if (v_isShared_2529_ == 0)
{
lean_ctor_set(v___x_2528_, 0, v___x_2505_);
v___x_2565_ = v___x_2528_;
goto v_reusejp_2564_;
}
else
{
lean_object* v_reuseFailAlloc_2571_; 
v_reuseFailAlloc_2571_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2571_, 0, v___x_2505_);
v___x_2565_ = v_reuseFailAlloc_2571_;
goto v_reusejp_2564_;
}
v_reusejp_2564_:
{
lean_object* v___x_2567_; 
if (v_isShared_2562_ == 0)
{
lean_ctor_set(v___x_2561_, 0, v___x_2565_);
v___x_2567_ = v___x_2561_;
goto v_reusejp_2566_;
}
else
{
lean_object* v_reuseFailAlloc_2570_; 
v_reuseFailAlloc_2570_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_reuseFailAlloc_2570_, 0, v___x_2565_);
lean_ctor_set_uint8(v_reuseFailAlloc_2570_, sizeof(void*)*1, v_hasUncomparable_2558_);
lean_ctor_set_uint8(v_reuseFailAlloc_2570_, sizeof(void*)*1 + 1, v_hasUnknown_2559_);
v___x_2567_ = v_reuseFailAlloc_2570_;
goto v_reusejp_2566_;
}
v_reusejp_2566_:
{
lean_object* v___x_2568_; uint8_t v_tag_2569_; 
v___x_2568_ = lean_st_ref_put(v_a_2471_, v___x_2567_);
v_tag_2569_ = 0;
struct lean_results_1 _res = {v___x_2563_, v_tag_2569_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_2574_; 
lean_del_object(v___x_2528_);
lean_dec(v_val_2526_);
lean_dec_ref(v___x_2505_);
v_tag_2574_ = 1;
struct lean_results_1 _res = {v___y_2538_, v_tag_2574_};
return _res;
}
}
else
{
lean_object* v___x_2575_; uint8_t v_tag_2576_; 
lean_del_object(v___x_2528_);
lean_dec(v_val_2526_);
lean_dec_ref(v___x_2505_);
v___x_2575_ = lean_box(0);
v_tag_2576_ = 0;
struct lean_results_1 _res = {v___x_2575_, v_tag_2576_};
return _res;
}
}
else
{
uint8_t v_tag_2577_; 
lean_del_object(v___x_2528_);
lean_dec(v_val_2526_);
lean_dec_ref(v___x_2505_);
v_tag_2577_ = 1;
struct lean_results_1 _res = {v___y_2535_, v_tag_2577_};
return _res;
}
}
else
{
lean_object* v___x_2578_; uint8_t v_tag_2579_; 
lean_del_object(v___x_2528_);
lean_dec(v_val_2526_);
lean_dec_ref(v___x_2505_);
v___x_2578_ = lean_box(0);
v_tag_2579_ = 0;
struct lean_results_1 _res = {v___x_2578_, v_tag_2579_};
return _res;
}
}
else
{
uint8_t v_tag_2580_; 
lean_del_object(v___x_2528_);
lean_dec(v_val_2526_);
lean_dec_ref(v___x_2505_);
v_tag_2580_ = 1;
struct lean_results_1 _res = {v___y_2532_, v_tag_2580_};
return _res;
}
}
}
else
{
lean_object* v___x_2509_; uint8_t v_hasUncomparable_2510_; uint8_t v_hasUnknown_2511_; lean_object* v___x_2513_; uint8_t v_isShared_2514_; uint8_t v_isSharedCheck_2524_; 
v___x_2509_ = lean_st_ref_take(v_a_2471_);
v_hasUncomparable_2510_ = lean_ctor_get_uint8(v___x_2509_, sizeof(void*)*1);
v_hasUnknown_2511_ = lean_ctor_get_uint8(v___x_2509_, sizeof(void*)*1 + 1);
v_isSharedCheck_2524_ = !lean_is_exclusive(v___x_2509_);
if (v_isSharedCheck_2524_ == 0)
{
lean_object* v_unused_2525_; 
v_unused_2525_ = lean_ctor_get(v___x_2509_, 0);
lean_dec(v_unused_2525_);
v___x_2513_ = v___x_2509_;
v_isShared_2514_ = v_isSharedCheck_2524_;
goto v_resetjp_2512_;
}
else
{
lean_dec(v___x_2509_);
v___x_2513_ = lean_box(0);
v_isShared_2514_ = v_isSharedCheck_2524_;
goto v_resetjp_2512_;
}
v_resetjp_2512_:
{
lean_object* v___x_2515_; lean_object* v___x_2517_; 
v___x_2515_ = lean_box(0);
if (v_isShared_2502_ == 0)
{
lean_ctor_set_tag(v___x_2501_, 1);
lean_ctor_set(v___x_2501_, 0, v___x_2505_);
v___x_2517_ = v___x_2501_;
goto v_reusejp_2516_;
}
else
{
lean_object* v_reuseFailAlloc_2523_; 
v_reuseFailAlloc_2523_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2523_, 0, v___x_2505_);
v___x_2517_ = v_reuseFailAlloc_2523_;
goto v_reusejp_2516_;
}
v_reusejp_2516_:
{
lean_object* v___x_2519_; 
if (v_isShared_2514_ == 0)
{
lean_ctor_set(v___x_2513_, 0, v___x_2517_);
v___x_2519_ = v___x_2513_;
goto v_reusejp_2518_;
}
else
{
lean_object* v_reuseFailAlloc_2522_; 
v_reuseFailAlloc_2522_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_reuseFailAlloc_2522_, 0, v___x_2517_);
lean_ctor_set_uint8(v_reuseFailAlloc_2522_, sizeof(void*)*1, v_hasUncomparable_2510_);
lean_ctor_set_uint8(v_reuseFailAlloc_2522_, sizeof(void*)*1 + 1, v_hasUnknown_2511_);
v___x_2519_ = v_reuseFailAlloc_2522_;
goto v_reusejp_2518_;
}
v_reusejp_2518_:
{
lean_object* v___x_2520_; uint8_t v_tag_2521_; 
v___x_2520_ = lean_st_ref_put(v_a_2471_, v___x_2519_);
v_tag_2521_ = 0;
struct lean_results_1 _res = {v___x_2515_, v_tag_2521_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_2582_; lean_object* v_max_x3f_2583_; uint8_t v_hasUncomparable_2584_; lean_object* v___x_2586_; uint8_t v_isShared_2587_; uint8_t v_isSharedCheck_2594_; 
lean_dec_ref(v___x_2505_);
lean_del_object(v___x_2501_);
v___x_2582_ = lean_st_ref_take(v_a_2471_);
v_max_x3f_2583_ = lean_ctor_get(v___x_2582_, 0);
v_hasUncomparable_2584_ = lean_ctor_get_uint8(v___x_2582_, sizeof(void*)*1);
v_isSharedCheck_2594_ = !lean_is_exclusive(v___x_2582_);
if (v_isSharedCheck_2594_ == 0)
{
v___x_2586_ = v___x_2582_;
v_isShared_2587_ = v_isSharedCheck_2594_;
goto v_resetjp_2585_;
}
else
{
lean_inc(v_max_x3f_2583_);
lean_dec(v___x_2582_);
v___x_2586_ = lean_box(0);
v_isShared_2587_ = v_isSharedCheck_2594_;
goto v_resetjp_2585_;
}
v_resetjp_2585_:
{
lean_object* v___x_2588_; lean_object* v___x_2590_; 
v___x_2588_ = lean_box(0);
if (v_isShared_2587_ == 0)
{
v___x_2590_ = v___x_2586_;
goto v_reusejp_2589_;
}
else
{
lean_object* v_reuseFailAlloc_2593_; 
v_reuseFailAlloc_2593_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_reuseFailAlloc_2593_, 0, v_max_x3f_2583_);
lean_ctor_set_uint8(v_reuseFailAlloc_2593_, sizeof(void*)*1, v_hasUncomparable_2584_);
v___x_2590_ = v_reuseFailAlloc_2593_;
goto v_reusejp_2589_;
}
v_reusejp_2589_:
{
lean_object* v___x_2591_; uint8_t v_tag_2592_; 
lean_ctor_set_uint8(v___x_2590_, sizeof(void*)*1 + 1, v___x_2482_);
v___x_2591_ = lean_st_ref_put(v_a_2471_, v___x_2590_);
v_tag_2592_ = 0;
struct lean_results_1 _res = {v___x_2588_, v_tag_2592_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_2596_; uint8_t v_tag_2597_; 
v_a_2596_ = lean_ctor_get(v___x_2498_, 0);
lean_inc(v_a_2596_);
lean_dec_ref_known(v___x_2498_, 1);
v_tag_2597_ = 1;
struct lean_results_1 _res = {v_a_2596_, v_tag_2597_};
return _res;
}
v___jp_2483_:
{
lean_object* v___x_2485_; lean_object* v_max_x3f_2486_; uint8_t v_hasUnknown_2487_; lean_object* v___x_2489_; uint8_t v_isShared_2490_; uint8_t v_isSharedCheck_2497_; 
v___x_2485_ = lean_st_ref_take(v___y_2484_);
v_max_x3f_2486_ = lean_ctor_get(v___x_2485_, 0);
v_hasUnknown_2487_ = lean_ctor_get_uint8(v___x_2485_, sizeof(void*)*1 + 1);
v_isSharedCheck_2497_ = !lean_is_exclusive(v___x_2485_);
if (v_isSharedCheck_2497_ == 0)
{
v___x_2489_ = v___x_2485_;
v_isShared_2490_ = v_isSharedCheck_2497_;
goto v_resetjp_2488_;
}
else
{
lean_inc(v_max_x3f_2486_);
lean_dec(v___x_2485_);
v___x_2489_ = lean_box(0);
v_isShared_2490_ = v_isSharedCheck_2497_;
goto v_resetjp_2488_;
}
v_resetjp_2488_:
{
lean_object* v___x_2491_; lean_object* v___x_2493_; 
v___x_2491_ = lean_box(0);
if (v_isShared_2490_ == 0)
{
v___x_2493_ = v___x_2489_;
goto v_reusejp_2492_;
}
else
{
lean_object* v_reuseFailAlloc_2496_; 
v_reuseFailAlloc_2496_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_reuseFailAlloc_2496_, 0, v_max_x3f_2486_);
lean_ctor_set_uint8(v_reuseFailAlloc_2496_, sizeof(void*)*1 + 1, v_hasUnknown_2487_);
v___x_2493_ = v_reuseFailAlloc_2496_;
goto v_reusejp_2492_;
}
v_reusejp_2492_:
{
lean_object* v___x_2494_; uint8_t v_tag_2495_; 
lean_ctor_set_uint8(v___x_2493_, sizeof(void*)*1, v___x_2482_);
v___x_2494_ = lean_st_ref_put(v___y_2484_, v___x_2493_);
v_tag_2495_ = 0;
struct lean_results_1 _res = {v___x_2491_, v_tag_2495_};
return _res;
}
}
}
}
case 1:
{
uint8_t v_kind_2598_; 
v_kind_2598_ = lean_ctor_get_uint8(v_t_2470_, sizeof(void*)*4);
switch(v_kind_2598_)
{
case 2:
{
lean_object* v_rhs_2599_; 
v_rhs_2599_ = lean_ctor_get(v_t_2470_, 3);
lean_inc_ref(v_rhs_2599_);
lean_dec_ref_known(v_t_2470_, 4);
v_t_2470_ = v_rhs_2599_;
goto _start;
}
case 3:
{
lean_object* v_lhs_2602_; 
v_lhs_2602_ = lean_ctor_get(v_t_2470_, 2);
lean_inc_ref(v_lhs_2602_);
lean_dec_ref_known(v_t_2470_, 4);
v_t_2470_ = v_lhs_2602_;
goto _start;
}
default: 
{
lean_object* v_lhs_2605_; lean_object* v_rhs_2606_; lean_object* v___y_2607_; uint8_t v___y_2608_; 
v_lhs_2605_ = lean_ctor_get(v_t_2470_, 2);
lean_inc_ref(v_lhs_2605_);
v_rhs_2606_ = lean_ctor_get(v_t_2470_, 3);
lean_inc_ref(v_rhs_2606_);
lean_dec_ref_known(v_t_2470_, 4);
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go(v_lhs_2605_, v_a_2471_, v_a_2472_, v_a_2473_, v_a_2474_, v_a_2475_, v_a_2476_, v_a_2477_);
v___y_2607_ = _res.v0;
v___y_2608_ = _res.v1;
}
if (v___y_2608_ == 0)
{
lean_dec(v___y_2607_);
v_t_2470_ = v_rhs_2606_;
goto _start;
}
else
{
lean_dec_ref(v_rhs_2606_);
struct lean_results_1 _res = {v___y_2607_, v___y_2608_};
return _res;
}
}
}
}
case 2:
{
lean_object* v_arg_2611_; 
v_arg_2611_ = lean_ctor_get(v_t_2470_, 2);
lean_inc_ref(v_arg_2611_);
lean_dec_ref_known(v_t_2470_, 3);
v_t_2470_ = v_arg_2611_;
goto _start;
}
case 3:
{
lean_object* v_nested_2614_; 
v_nested_2614_ = lean_ctor_get(v_t_2470_, 3);
lean_inc_ref(v_nested_2614_);
lean_dec_ref_known(v_t_2470_, 4);
v_t_2470_ = v_nested_2614_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_2617_; uint8_t v_tag_2618_; 
lean_dec_ref(v_t_2470_);
v___x_2617_ = lean_box(0);
v_tag_2618_ = 0;
struct lean_results_1 _res = {v___x_2617_, v_tag_2618_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___boxed(lean_object* v_t_2619_, lean_object* v_a_2620_, lean_object* v_a_2621_, lean_object* v_a_2622_, lean_object* v_a_2623_, lean_object* v_a_2624_, lean_object* v_a_2625_, lean_object* v_a_2626_, lean_object* v_a_2627_){
_start:
{
lean_object* v_res_2628_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go(v_t_2619_, v_a_2620_, v_a_2621_, v_a_2622_, v_a_2623_, v_a_2624_, v_a_2625_, v_a_2626_);
v_res_2628_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2628_, 0, _res.v0);
}
lean_dec(v_a_2626_);
lean_dec_ref(v_a_2625_);
lean_dec(v_a_2624_);
lean_dec_ref(v_a_2623_);
lean_dec(v_a_2622_);
lean_dec_ref(v_a_2621_);
lean_dec(v_a_2620_);
return v_res_2628_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__2(lean_object* v_cls_2629_, lean_object* v_msg_2630_, lean_object* v___y_2631_, lean_object* v___y_2632_, lean_object* v___y_2633_, lean_object* v___y_2634_, lean_object* v___y_2635_, lean_object* v___y_2636_, lean_object* v___y_2637_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__2___redArg(v_cls_2629_, v_msg_2630_, v___y_2634_, v___y_2635_, v___y_2636_, v___y_2637_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__2___boxed(lean_object* v_cls_2641_, lean_object* v_msg_2642_, lean_object* v___y_2643_, lean_object* v___y_2644_, lean_object* v___y_2645_, lean_object* v___y_2646_, lean_object* v___y_2647_, lean_object* v___y_2648_, lean_object* v___y_2649_, lean_object* v___y_2650_){
_start:
{
lean_object* v_res_2651_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__2(v_cls_2641_, v_msg_2642_, v___y_2643_, v___y_2644_, v___y_2645_, v___y_2646_, v___y_2647_, v___y_2648_, v___y_2649_);
v_res_2651_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2651_, 0, _res.v0);
}
lean_dec(v___y_2649_);
lean_dec_ref(v___y_2648_);
lean_dec(v___y_2647_);
lean_dec_ref(v___y_2646_);
lean_dec(v___y_2645_);
lean_dec_ref(v___y_2644_);
lean_dec(v___y_2643_);
return v_res_2651_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze(lean_object* v_t_2652_, lean_object* v_expectedType_x3f_2653_, lean_object* v_a_2654_, lean_object* v_a_2655_, lean_object* v_a_2656_, lean_object* v_a_2657_, lean_object* v_a_2658_, lean_object* v_a_2659_){
_start:
{
lean_object* v_max_x3f_2662_; lean_object* v___y_2663_; lean_object* v___y_2664_; lean_object* v___y_2665_; lean_object* v___y_2666_; lean_object* v___y_2667_; lean_object* v___y_2668_; 
if (!lean_is_scalar(v_expectedType_x3f_2653_))
{
lean_object* v_val_2678_; lean_object* v___x_2680_; uint8_t v_isShared_2681_; uint8_t v_isSharedCheck_2690_; 
v_val_2678_ = lean_ctor_get(v_expectedType_x3f_2653_, 0);
v_isSharedCheck_2690_ = !lean_is_exclusive(v_expectedType_x3f_2653_);
if (v_isSharedCheck_2690_ == 0)
{
v___x_2680_ = v_expectedType_x3f_2653_;
v_isShared_2681_ = v_isSharedCheck_2690_;
goto v_resetjp_2679_;
}
else
{
lean_inc(v_val_2678_);
lean_dec(v_expectedType_x3f_2653_);
v___x_2680_ = lean_box(0);
v_isShared_2681_ = v_isSharedCheck_2690_;
goto v_resetjp_2679_;
}
v_resetjp_2679_:
{
lean_object* v___y_2682_; uint8_t v___y_2683_; lean_object* v___x_2684_; uint8_t v___x_2685_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo_spec__1___redArg(v_val_2678_, v_a_2657_);
v___y_2682_ = _res.v0;
v___y_2683_ = _res.v1;
}
v___x_2684_ = l_Lean_Expr_cleanupAnnotations(v___y_2682_);
lean_dec(v___y_2682_);
v___x_2685_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_isUnknown(v___x_2684_);
if (v___x_2685_ == 0)
{
lean_object* v___x_2687_; 
if (v_isShared_2681_ == 0)
{
lean_ctor_set(v___x_2680_, 0, v___x_2684_);
v___x_2687_ = v___x_2680_;
goto v_reusejp_2686_;
}
else
{
lean_object* v_reuseFailAlloc_2688_; 
v_reuseFailAlloc_2688_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2688_, 0, v___x_2684_);
v___x_2687_ = v_reuseFailAlloc_2688_;
goto v_reusejp_2686_;
}
v_reusejp_2686_:
{
v_max_x3f_2662_ = v___x_2687_;
v___y_2663_ = v_a_2654_;
v___y_2664_ = v_a_2655_;
v___y_2665_ = v_a_2656_;
v___y_2666_ = v_a_2657_;
v___y_2667_ = v_a_2658_;
v___y_2668_ = v_a_2659_;
goto v___jp_2661_;
}
}
else
{
lean_object* v___x_2689_; 
lean_dec_ref(v___x_2684_);
lean_del_object(v___x_2680_);
v___x_2689_ = lean_box(0);
v_max_x3f_2662_ = v___x_2689_;
v___y_2663_ = v_a_2654_;
v___y_2664_ = v_a_2655_;
v___y_2665_ = v_a_2656_;
v___y_2666_ = v_a_2657_;
v___y_2667_ = v_a_2658_;
v___y_2668_ = v_a_2659_;
goto v___jp_2661_;
}
}
}
else
{
v_max_x3f_2662_ = v_expectedType_x3f_2653_;
v___y_2663_ = v_a_2654_;
v___y_2664_ = v_a_2655_;
v___y_2665_ = v_a_2656_;
v___y_2666_ = v_a_2657_;
v___y_2667_ = v_a_2658_;
v___y_2668_ = v_a_2659_;
goto v___jp_2661_;
}
v___jp_2661_:
{
uint8_t v___x_2669_; lean_object* v___x_2670_; lean_object* v___x_2671_; lean_object* v___y_2672_; uint8_t v___y_2673_; 
v___x_2669_ = 0;
v___x_2670_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_2670_, 0, v_max_x3f_2662_);
lean_ctor_set_uint8(v___x_2670_, sizeof(void*)*1, v___x_2669_);
lean_ctor_set_uint8(v___x_2670_, sizeof(void*)*1 + 1, v___x_2669_);
v___x_2671_ = lean_st_mk_ref(v___x_2670_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go(v_t_2652_, v___x_2671_, v___y_2663_, v___y_2664_, v___y_2665_, v___y_2666_, v___y_2667_, v___y_2668_);
v___y_2672_ = _res.v0;
v___y_2673_ = _res.v1;
}
if (v___y_2673_ == 0)
{
lean_object* v___x_2674_; lean_object* v___x_2675_; uint8_t v_tag_2676_; 
lean_dec(v___y_2672_);
v___x_2674_ = lean_st_ref_get(v___x_2671_);
v___x_2675_ = lean_st_ref_get(v___x_2671_);
lean_dec(v___x_2671_);
lean_dec(v___x_2675_);
v_tag_2676_ = 0;
struct lean_results_1 _res = {v___x_2674_, v_tag_2676_};
return _res;
}
else
{
uint8_t v_tag_2677_; 
lean_dec(v___x_2671_);
v_tag_2677_ = 1;
struct lean_results_1 _res = {v___y_2672_, v_tag_2677_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze___boxed(lean_object* v_t_2691_, lean_object* v_expectedType_x3f_2692_, lean_object* v_a_2693_, lean_object* v_a_2694_, lean_object* v_a_2695_, lean_object* v_a_2696_, lean_object* v_a_2697_, lean_object* v_a_2698_, lean_object* v_a_2699_){
_start:
{
lean_object* v_res_2700_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze(v_t_2691_, v_expectedType_x3f_2692_, v_a_2693_, v_a_2694_, v_a_2695_, v_a_2696_, v_a_2697_, v_a_2698_);
v_res_2700_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2700_, 0, _res.v0);
}
lean_dec(v_a_2698_);
lean_dec_ref(v_a_2697_);
lean_dec(v_a_2696_);
lean_dec_ref(v_a_2695_);
lean_dec(v_a_2694_);
lean_dec_ref(v_a_2693_);
return v_res_2700_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_mkBinOp(uint8_t v_lazy_2703_, lean_object* v_f_2704_, lean_object* v_lhs_2705_, lean_object* v_rhs_2706_, lean_object* v_a_2707_, lean_object* v_a_2708_, lean_object* v_a_2709_, lean_object* v_a_2710_, lean_object* v_a_2711_, lean_object* v_a_2712_){
_start:
{
lean_object* v_rhs_2715_; lean_object* v___y_2716_; lean_object* v___y_2717_; lean_object* v___y_2718_; lean_object* v___y_2719_; lean_object* v___y_2720_; lean_object* v___y_2721_; 
if (v_lazy_2703_ == 0)
{
v_rhs_2715_ = v_rhs_2706_;
v___y_2716_ = v_a_2707_;
v___y_2717_ = v_a_2708_;
v___y_2718_ = v_a_2709_;
v___y_2719_ = v_a_2710_;
v___y_2720_ = v_a_2711_;
v___y_2721_ = v_a_2712_;
goto v___jp_2714_;
}
else
{
lean_object* v___y_2733_; uint8_t v___y_2734_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFunUnit___redArg(v_rhs_2706_, v_a_2711_, v_a_2712_);
v___y_2733_ = _res.v0;
v___y_2734_ = _res.v1;
}
if (v___y_2734_ == 0)
{
v_rhs_2715_ = v___y_2733_;
v___y_2716_ = v_a_2707_;
v___y_2717_ = v_a_2708_;
v___y_2718_ = v_a_2709_;
v___y_2719_ = v_a_2710_;
v___y_2720_ = v_a_2711_;
v___y_2721_ = v_a_2712_;
goto v___jp_2714_;
}
else
{
lean_dec_ref(v_lhs_2705_);
lean_dec_ref(v_f_2704_);
struct lean_results_1 _res = {v___y_2733_, v___y_2734_};
return _res;
}
}
v___jp_2714_:
{
lean_object* v___x_2722_; lean_object* v___x_2723_; lean_object* v___x_2724_; lean_object* v___x_2725_; lean_object* v___x_2726_; lean_object* v___x_2727_; lean_object* v___x_2728_; lean_object* v___x_2729_; uint8_t v___x_2730_; 
v___x_2722_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_mkBinOp___closed__0));
v___x_2723_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2723_, 0, v_lhs_2705_);
v___x_2724_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2724_, 0, v_rhs_2715_);
v___x_2725_ = lean_unsigned_to_nat(2u);
v___x_2726_ = lean_mk_empty_array_with_capacity(v___x_2725_);
v___x_2727_ = lean_array_push(v___x_2726_, v___x_2723_);
v___x_2728_ = lean_array_push(v___x_2727_, v___x_2724_);
v___x_2729_ = lean_box(0);
v___x_2730_ = 0;
return l_Lean_Elab_Term_elabAppArgs(v_f_2704_, v___x_2722_, v___x_2728_, v___x_2729_, v___x_2730_, v___x_2730_, v___x_2730_, v___y_2716_, v___y_2717_, v___y_2718_, v___y_2719_, v___y_2720_, v___y_2721_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_mkBinOp___boxed(lean_object* v_lazy_2735_, lean_object* v_f_2736_, lean_object* v_lhs_2737_, lean_object* v_rhs_2738_, lean_object* v_a_2739_, lean_object* v_a_2740_, lean_object* v_a_2741_, lean_object* v_a_2742_, lean_object* v_a_2743_, lean_object* v_a_2744_, lean_object* v_a_2745_){
_start:
{
uint8_t v_lazy_boxed_2746_; lean_object* v_res_2747_; 
v_lazy_boxed_2746_ = lean_unbox(v_lazy_2735_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_mkBinOp(v_lazy_boxed_2746_, v_f_2736_, v_lhs_2737_, v_rhs_2738_, v_a_2739_, v_a_2740_, v_a_2741_, v_a_2742_, v_a_2743_, v_a_2744_);
v_res_2747_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2747_, 0, _res.v0);
}
lean_dec(v_a_2744_);
lean_dec_ref(v_a_2743_);
lean_dec(v_a_2742_);
lean_dec_ref(v_a_2741_);
lean_dec(v_a_2740_);
lean_dec_ref(v_a_2739_);
return v_res_2747_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_mkUnOp(lean_object* v_f_2748_, lean_object* v_arg_2749_, lean_object* v_a_2750_, lean_object* v_a_2751_, lean_object* v_a_2752_, lean_object* v_a_2753_, lean_object* v_a_2754_, lean_object* v_a_2755_){
_start:
{
lean_object* v___x_2757_; lean_object* v___x_2758_; lean_object* v___x_2759_; lean_object* v___x_2760_; lean_object* v___x_2761_; lean_object* v___x_2762_; uint8_t v___x_2763_; 
v___x_2757_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_mkBinOp___closed__0));
v___x_2758_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2758_, 0, v_arg_2749_);
v___x_2759_ = lean_unsigned_to_nat(1u);
v___x_2760_ = lean_mk_empty_array_with_capacity(v___x_2759_);
v___x_2761_ = lean_array_push(v___x_2760_, v___x_2758_);
v___x_2762_ = lean_box(0);
v___x_2763_ = 0;
return l_Lean_Elab_Term_elabAppArgs(v_f_2748_, v___x_2757_, v___x_2761_, v___x_2762_, v___x_2763_, v___x_2763_, v___x_2763_, v_a_2750_, v_a_2751_, v_a_2752_, v_a_2753_, v_a_2754_, v_a_2755_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_mkUnOp___boxed(lean_object* v_f_2766_, lean_object* v_arg_2767_, lean_object* v_a_2768_, lean_object* v_a_2769_, lean_object* v_a_2770_, lean_object* v_a_2771_, lean_object* v_a_2772_, lean_object* v_a_2773_, lean_object* v_a_2774_){
_start:
{
lean_object* v_res_2775_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_mkUnOp(v_f_2766_, v_arg_2767_, v_a_2768_, v_a_2769_, v_a_2770_, v_a_2771_, v_a_2772_, v_a_2773_);
v_res_2775_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2775_, 0, _res.v0);
}
lean_dec(v_a_2773_);
lean_dec_ref(v_a_2772_);
lean_dec(v_a_2771_);
lean_dec_ref(v_a_2770_);
lean_dec(v_a_2769_);
lean_dec_ref(v_a_2768_);
return v_res_2775_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0_spec__1___redArg___lam__0(lean_object* v___y_2776_, lean_object* v_mkInfoTree_2777_, lean_object* v___y_2778_, lean_object* v___y_2779_, lean_object* v___y_2780_, lean_object* v___y_2781_, lean_object* v___y_2782_, lean_object* v_a_2783_, lean_object* v_a_x3f_2784_){
_start:
{
lean_object* v___x_2786_; lean_object* v_infoState_2787_; lean_object* v_trees_2788_; lean_object* v___x_2789_; 
v___x_2786_ = lean_st_ref_get(v___y_2776_);
v_infoState_2787_ = lean_ctor_get(v___x_2786_, 8);
lean_inc_ref(v_infoState_2787_);
lean_dec(v___x_2786_);
v_trees_2788_ = lean_ctor_get(v_infoState_2787_, 2);
lean_inc_ref(v_trees_2788_);
lean_dec_ref(v_infoState_2787_);
lean_inc(v___y_2776_);
lean_inc_ref(v___y_2782_);
lean_inc(v___y_2781_);
lean_inc_ref(v___y_2780_);
lean_inc(v___y_2779_);
lean_inc_ref(v___y_2778_);
v___x_2789_ = lean_apply_8(v_mkInfoTree_2777_, v_trees_2788_, v___y_2778_, v___y_2779_, v___y_2780_, v___y_2781_, v___y_2782_, v___y_2776_, lean_box(0));
if (lean_ptr_tag(v___x_2789_) == 0)
{
lean_object* v_a_2790_; lean_object* v___x_2791_; lean_object* v_infoState_2792_; lean_object* v_env_2793_; lean_object* v_nextMacroScope_2794_; lean_object* v_ngen_2795_; lean_object* v_auxDeclNGen_2796_; lean_object* v_traceState_2797_; lean_object* v_cache_2798_; lean_object* v_recordedDeps_2799_; lean_object* v_messages_2800_; lean_object* v_snapshotTasks_2801_; lean_object* v___x_2803_; uint8_t v_isShared_2804_; uint8_t v_isSharedCheck_2823_; 
v_a_2790_ = lean_ctor_get(v___x_2789_, 0);
lean_inc(v_a_2790_);
lean_dec_ref_known(v___x_2789_, 1);
v___x_2791_ = lean_st_ref_take(v___y_2776_);
v_infoState_2792_ = lean_ctor_get(v___x_2791_, 8);
v_env_2793_ = lean_ctor_get(v___x_2791_, 0);
v_nextMacroScope_2794_ = lean_ctor_get(v___x_2791_, 1);
v_ngen_2795_ = lean_ctor_get(v___x_2791_, 2);
v_auxDeclNGen_2796_ = lean_ctor_get(v___x_2791_, 3);
v_traceState_2797_ = lean_ctor_get(v___x_2791_, 4);
v_cache_2798_ = lean_ctor_get(v___x_2791_, 5);
v_recordedDeps_2799_ = lean_ctor_get(v___x_2791_, 6);
v_messages_2800_ = lean_ctor_get(v___x_2791_, 7);
v_snapshotTasks_2801_ = lean_ctor_get(v___x_2791_, 9);
v_isSharedCheck_2823_ = !lean_is_exclusive(v___x_2791_);
if (v_isSharedCheck_2823_ == 0)
{
v___x_2803_ = v___x_2791_;
v_isShared_2804_ = v_isSharedCheck_2823_;
goto v_resetjp_2802_;
}
else
{
lean_inc(v_snapshotTasks_2801_);
lean_inc(v_infoState_2792_);
lean_inc(v_messages_2800_);
lean_inc(v_recordedDeps_2799_);
lean_inc(v_cache_2798_);
lean_inc(v_traceState_2797_);
lean_inc(v_auxDeclNGen_2796_);
lean_inc(v_ngen_2795_);
lean_inc(v_nextMacroScope_2794_);
lean_inc(v_env_2793_);
lean_dec(v___x_2791_);
v___x_2803_ = lean_box(0);
v_isShared_2804_ = v_isSharedCheck_2823_;
goto v_resetjp_2802_;
}
v_resetjp_2802_:
{
uint8_t v_enabled_2805_; lean_object* v_assignment_2806_; lean_object* v_lazyAssignment_2807_; lean_object* v___x_2809_; uint8_t v_isShared_2810_; uint8_t v_isSharedCheck_2821_; 
v_enabled_2805_ = lean_ctor_get_uint8(v_infoState_2792_, sizeof(void*)*3);
v_assignment_2806_ = lean_ctor_get(v_infoState_2792_, 0);
v_lazyAssignment_2807_ = lean_ctor_get(v_infoState_2792_, 1);
v_isSharedCheck_2821_ = !lean_is_exclusive(v_infoState_2792_);
if (v_isSharedCheck_2821_ == 0)
{
lean_object* v_unused_2822_; 
v_unused_2822_ = lean_ctor_get(v_infoState_2792_, 2);
lean_dec(v_unused_2822_);
v___x_2809_ = v_infoState_2792_;
v_isShared_2810_ = v_isSharedCheck_2821_;
goto v_resetjp_2808_;
}
else
{
lean_inc(v_lazyAssignment_2807_);
lean_inc(v_assignment_2806_);
lean_dec(v_infoState_2792_);
v___x_2809_ = lean_box(0);
v_isShared_2810_ = v_isSharedCheck_2821_;
goto v_resetjp_2808_;
}
v_resetjp_2808_:
{
lean_object* v___x_2811_; lean_object* v___x_2812_; lean_object* v___x_2814_; 
v___x_2811_ = lean_box(0);
v___x_2812_ = l_Lean_PersistentArray_push___redArg(v_a_2783_, v_a_2790_);
if (v_isShared_2810_ == 0)
{
lean_ctor_set(v___x_2809_, 2, v___x_2812_);
v___x_2814_ = v___x_2809_;
goto v_reusejp_2813_;
}
else
{
lean_object* v_reuseFailAlloc_2820_; 
v_reuseFailAlloc_2820_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2820_, 0, v_assignment_2806_);
lean_ctor_set(v_reuseFailAlloc_2820_, 1, v_lazyAssignment_2807_);
lean_ctor_set(v_reuseFailAlloc_2820_, 2, v___x_2812_);
lean_ctor_set_uint8(v_reuseFailAlloc_2820_, sizeof(void*)*3, v_enabled_2805_);
v___x_2814_ = v_reuseFailAlloc_2820_;
goto v_reusejp_2813_;
}
v_reusejp_2813_:
{
lean_object* v___x_2816_; 
if (v_isShared_2804_ == 0)
{
lean_ctor_set(v___x_2803_, 8, v___x_2814_);
v___x_2816_ = v___x_2803_;
goto v_reusejp_2815_;
}
else
{
lean_object* v_reuseFailAlloc_2819_; 
v_reuseFailAlloc_2819_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2819_, 0, v_env_2793_);
lean_ctor_set(v_reuseFailAlloc_2819_, 1, v_nextMacroScope_2794_);
lean_ctor_set(v_reuseFailAlloc_2819_, 2, v_ngen_2795_);
lean_ctor_set(v_reuseFailAlloc_2819_, 3, v_auxDeclNGen_2796_);
lean_ctor_set(v_reuseFailAlloc_2819_, 4, v_traceState_2797_);
lean_ctor_set(v_reuseFailAlloc_2819_, 5, v_cache_2798_);
lean_ctor_set(v_reuseFailAlloc_2819_, 6, v_recordedDeps_2799_);
lean_ctor_set(v_reuseFailAlloc_2819_, 7, v_messages_2800_);
lean_ctor_set(v_reuseFailAlloc_2819_, 8, v___x_2814_);
lean_ctor_set(v_reuseFailAlloc_2819_, 9, v_snapshotTasks_2801_);
v___x_2816_ = v_reuseFailAlloc_2819_;
goto v_reusejp_2815_;
}
v_reusejp_2815_:
{
lean_object* v___x_2817_; uint8_t v_tag_2818_; 
v___x_2817_ = lean_st_ref_put(v___y_2776_, v___x_2816_);
v_tag_2818_ = 0;
struct lean_results_1 _res = {v___x_2811_, v_tag_2818_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_2824_; uint8_t v_tag_2825_; 
lean_dec_ref(v_a_2783_);
v_a_2824_ = lean_ctor_get(v___x_2789_, 0);
lean_inc(v_a_2824_);
lean_dec_ref_known(v___x_2789_, 1);
v_tag_2825_ = 1;
struct lean_results_1 _res = {v_a_2824_, v_tag_2825_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0_spec__1___redArg___lam__0___boxed(lean_object* v___y_2826_, lean_object* v_mkInfoTree_2827_, lean_object* v___y_2828_, lean_object* v___y_2829_, lean_object* v___y_2830_, lean_object* v___y_2831_, lean_object* v___y_2832_, lean_object* v_a_2833_, lean_object* v_a_x3f_2834_, lean_object* v___y_2835_){
_start:
{
lean_object* v_res_2836_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0_spec__1___redArg___lam__0(v___y_2826_, v_mkInfoTree_2827_, v___y_2828_, v___y_2829_, v___y_2830_, v___y_2831_, v___y_2832_, v_a_2833_, v_a_x3f_2834_);
v_res_2836_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2836_, 0, _res.v0);
}
lean_dec(v_a_x3f_2834_);
lean_dec_ref(v___y_2832_);
lean_dec(v___y_2831_);
lean_dec_ref(v___y_2830_);
lean_dec(v___y_2829_);
lean_dec_ref(v___y_2828_);
lean_dec(v___y_2826_);
return v_res_2836_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0_spec__1___redArg(lean_object* v_x_2837_, lean_object* v_mkInfoTree_2838_, lean_object* v___y_2839_, lean_object* v___y_2840_, lean_object* v___y_2841_, lean_object* v___y_2842_, lean_object* v___y_2843_, lean_object* v___y_2844_){
_start:
{
lean_object* v___x_2846_; lean_object* v_infoState_2847_; uint8_t v_enabled_2848_; 
v___x_2846_ = lean_st_ref_get(v___y_2844_);
v_infoState_2847_ = lean_ctor_get(v___x_2846_, 8);
lean_inc_ref(v_infoState_2847_);
lean_dec(v___x_2846_);
v_enabled_2848_ = lean_ctor_get_uint8(v_infoState_2847_, sizeof(void*)*3);
lean_dec_ref(v_infoState_2847_);
if (v_enabled_2848_ == 0)
{
lean_object* v___x_2849_; 
lean_dec_ref(v_mkInfoTree_2838_);
lean_inc(v___y_2844_);
lean_inc_ref(v___y_2843_);
lean_inc(v___y_2842_);
lean_inc_ref(v___y_2841_);
lean_inc(v___y_2840_);
lean_inc_ref(v___y_2839_);
v___x_2849_ = lean_apply_7(v_x_2837_, v___y_2839_, v___y_2840_, v___y_2841_, v___y_2842_, v___y_2843_, v___y_2844_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2849_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2849_);
lean_dec_ref(v___x_2849_);
return _res;
}
else
{
lean_object* v___y_2850_; uint8_t v___y_2851_; lean_object* v_r_2852_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf_spec__0___redArg(v___y_2844_);
v___y_2850_ = _res.v0;
v___y_2851_ = _res.v1;
}
lean_inc(v___y_2844_);
lean_inc_ref(v___y_2843_);
lean_inc(v___y_2842_);
lean_inc_ref(v___y_2841_);
lean_inc(v___y_2840_);
lean_inc_ref(v___y_2839_);
v_r_2852_ = lean_apply_7(v_x_2837_, v___y_2839_, v___y_2840_, v___y_2841_, v___y_2842_, v___y_2843_, v___y_2844_, lean_box(0));
if (lean_ptr_tag(v_r_2852_) == 0)
{
lean_object* v_a_2853_; lean_object* v___x_2855_; uint8_t v_isShared_2856_; uint8_t v_isSharedCheck_2864_; 
v_a_2853_ = lean_ctor_get(v_r_2852_, 0);
v_isSharedCheck_2864_ = !lean_is_exclusive(v_r_2852_);
if (v_isSharedCheck_2864_ == 0)
{
v___x_2855_ = v_r_2852_;
v_isShared_2856_ = v_isSharedCheck_2864_;
goto v_resetjp_2854_;
}
else
{
lean_inc(v_a_2853_);
lean_dec(v_r_2852_);
v___x_2855_ = lean_box(0);
v_isShared_2856_ = v_isSharedCheck_2864_;
goto v_resetjp_2854_;
}
v_resetjp_2854_:
{
lean_object* v___x_2858_; 
lean_inc(v_a_2853_);
if (v_isShared_2856_ == 0)
{
lean_ctor_set_tag(v___x_2855_, 1);
v___x_2858_ = v___x_2855_;
goto v_reusejp_2857_;
}
else
{
lean_object* v_reuseFailAlloc_2863_; 
v_reuseFailAlloc_2863_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2863_, 0, v_a_2853_);
v___x_2858_ = v_reuseFailAlloc_2863_;
goto v_reusejp_2857_;
}
v_reusejp_2857_:
{
lean_object* v___y_2859_; uint8_t v___y_2860_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0_spec__1___redArg___lam__0(v___y_2844_, v_mkInfoTree_2838_, v___y_2839_, v___y_2840_, v___y_2841_, v___y_2842_, v___y_2843_, v___y_2850_, v___x_2858_);
v___y_2859_ = _res.v0;
v___y_2860_ = _res.v1;
}
lean_dec_ref(v___x_2858_);
if (v___y_2860_ == 0)
{
uint8_t v_tag_2861_; 
lean_dec(v___y_2859_);
v_tag_2861_ = 0;
struct lean_results_1 _res = {v_a_2853_, v_tag_2861_};
return _res;
}
else
{
uint8_t v_tag_2862_; 
lean_dec(v_a_2853_);
v_tag_2862_ = 1;
struct lean_results_1 _res = {v___y_2859_, v_tag_2862_};
return _res;
}
}
}
}
else
{
lean_object* v_a_2865_; lean_object* v___x_2866_; lean_object* v___y_2867_; uint8_t v___y_2868_; 
v_a_2865_ = lean_ctor_get(v_r_2852_, 0);
lean_inc(v_a_2865_);
lean_dec_ref_known(v_r_2852_, 1);
v___x_2866_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0_spec__1___redArg___lam__0(v___y_2844_, v_mkInfoTree_2838_, v___y_2839_, v___y_2840_, v___y_2841_, v___y_2842_, v___y_2843_, v___y_2850_, v___x_2866_);
v___y_2867_ = _res.v0;
v___y_2868_ = _res.v1;
}
if (v___y_2868_ == 0)
{
uint8_t v_tag_2869_; 
lean_dec(v___y_2867_);
v_tag_2869_ = 1;
struct lean_results_1 _res = {v_a_2865_, v_tag_2869_};
return _res;
}
else
{
uint8_t v_tag_2870_; 
lean_dec(v_a_2865_);
v_tag_2870_ = 1;
struct lean_results_1 _res = {v___y_2867_, v_tag_2870_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_2871_, lean_object* v_mkInfoTree_2872_, lean_object* v___y_2873_, lean_object* v___y_2874_, lean_object* v___y_2875_, lean_object* v___y_2876_, lean_object* v___y_2877_, lean_object* v___y_2878_, lean_object* v___y_2879_){
_start:
{
lean_object* v_res_2880_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0_spec__1___redArg(v_x_2871_, v_mkInfoTree_2872_, v___y_2873_, v___y_2874_, v___y_2875_, v___y_2876_, v___y_2877_, v___y_2878_);
v_res_2880_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2880_, 0, _res.v0);
}
lean_dec(v___y_2878_);
lean_dec_ref(v___y_2877_);
lean_dec(v___y_2876_);
lean_dec_ref(v___y_2875_);
lean_dec(v___y_2874_);
lean_dec_ref(v___y_2873_);
return v_res_2880_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0___redArg___lam__0(lean_object* v_stx_2881_, lean_object* v_output_2882_, lean_object* v_trees_2883_, lean_object* v___y_2884_, lean_object* v___y_2885_, lean_object* v___y_2886_, lean_object* v___y_2887_, lean_object* v___y_2888_, lean_object* v___y_2889_){
_start:
{
lean_object* v_lctx_2891_; lean_object* v___x_2892_; lean_object* v___x_2893_; lean_object* v___x_2894_; uint8_t v_tag_2895_; 
v_lctx_2891_ = lean_ctor_get(v___y_2886_, 2);
lean_inc_ref(v_lctx_2891_);
v___x_2892_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2892_, 0, v_lctx_2891_);
lean_ctor_set(v___x_2892_, 1, v_stx_2881_);
lean_ctor_set(v___x_2892_, 2, v_output_2882_);
v___x_2893_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2893_, 0, v___x_2892_);
v___x_2894_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2894_, 0, v___x_2893_);
lean_ctor_set(v___x_2894_, 1, v_trees_2883_);
v_tag_2895_ = 0;
struct lean_results_1 _res = {v___x_2894_, v_tag_2895_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_stx_2896_, lean_object* v_output_2897_, lean_object* v_trees_2898_, lean_object* v___y_2899_, lean_object* v___y_2900_, lean_object* v___y_2901_, lean_object* v___y_2902_, lean_object* v___y_2903_, lean_object* v___y_2904_, lean_object* v___y_2905_){
_start:
{
lean_object* v_res_2906_; 
{
struct lean_results_1 _res = l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0___redArg___lam__0(v_stx_2896_, v_output_2897_, v_trees_2898_, v___y_2899_, v___y_2900_, v___y_2901_, v___y_2902_, v___y_2903_, v___y_2904_);
v_res_2906_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2906_, 0, _res.v0);
}
lean_dec(v___y_2904_);
lean_dec_ref(v___y_2903_);
lean_dec(v___y_2902_);
lean_dec_ref(v___y_2901_);
lean_dec(v___y_2900_);
lean_dec_ref(v___y_2899_);
return v_res_2906_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0___redArg(lean_object* v_stx_2907_, lean_object* v_output_2908_, lean_object* v_x_2909_, lean_object* v___y_2910_, lean_object* v___y_2911_, lean_object* v___y_2912_, lean_object* v___y_2913_, lean_object* v___y_2914_, lean_object* v___y_2915_){
_start:
{
lean_object* v___f_2917_; 
v___f_2917_ = lean_alloc_closure((void*)(l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0___redArg___lam__0___boxed), 10, 2);
lean_closure_set(v___f_2917_, 0, v_stx_2907_);
lean_closure_set(v___f_2917_, 1, v_output_2908_);
return l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0_spec__1___redArg(v_x_2909_, v___f_2917_, v___y_2910_, v___y_2911_, v___y_2912_, v___y_2913_, v___y_2914_, v___y_2915_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0___redArg___boxed(lean_object* v_stx_2920_, lean_object* v_output_2921_, lean_object* v_x_2922_, lean_object* v___y_2923_, lean_object* v___y_2924_, lean_object* v___y_2925_, lean_object* v___y_2926_, lean_object* v___y_2927_, lean_object* v___y_2928_, lean_object* v___y_2929_){
_start:
{
lean_object* v_res_2930_; 
{
struct lean_results_1 _res = l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0___redArg(v_stx_2920_, v_output_2921_, v_x_2922_, v___y_2923_, v___y_2924_, v___y_2925_, v___y_2926_, v___y_2927_, v___y_2928_);
v_res_2930_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2930_, 0, _res.v0);
}
lean_dec(v___y_2928_);
lean_dec_ref(v___y_2927_);
lean_dec(v___y_2926_);
lean_dec_ref(v___y_2925_);
lean_dec(v___y_2924_);
lean_dec_ref(v___y_2923_);
return v_res_2930_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0___redArg(lean_object* v_beforeStx_2931_, lean_object* v_afterStx_2932_, lean_object* v_x_2933_, lean_object* v___y_2934_, lean_object* v___y_2935_, lean_object* v___y_2936_, lean_object* v___y_2937_, lean_object* v___y_2938_, lean_object* v___y_2939_){
_start:
{
lean_object* v___x_2941_; lean_object* v___y_2942_; uint8_t v___y_2943_; 
lean_inc(v_afterStx_2932_);
lean_inc(v_beforeStx_2931_);
v___x_2941_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_withPushMacroExpansionStack___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go_spec__0___boxed), 11, 4);
lean_closure_set(v___x_2941_, 0, lean_box(0));
lean_closure_set(v___x_2941_, 1, v_beforeStx_2931_);
lean_closure_set(v___x_2941_, 2, v_afterStx_2932_);
lean_closure_set(v___x_2941_, 3, v_x_2933_);
{
struct lean_results_1 _res = l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0___redArg(v_beforeStx_2931_, v_afterStx_2932_, v___x_2941_, v___y_2934_, v___y_2935_, v___y_2936_, v___y_2937_, v___y_2938_, v___y_2939_);
v___y_2942_ = _res.v0;
v___y_2943_ = _res.v1;
}
if (v___y_2943_ == 0)
{
uint8_t v_tag_2944_; 
v_tag_2944_ = 0;
struct lean_results_1 _res = {v___y_2942_, v_tag_2944_};
return _res;
}
else
{
uint8_t v_tag_2945_; 
v_tag_2945_ = 1;
struct lean_results_1 _res = {v___y_2942_, v_tag_2945_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0___redArg___boxed(lean_object* v_beforeStx_2946_, lean_object* v_afterStx_2947_, lean_object* v_x_2948_, lean_object* v___y_2949_, lean_object* v___y_2950_, lean_object* v___y_2951_, lean_object* v___y_2952_, lean_object* v___y_2953_, lean_object* v___y_2954_, lean_object* v___y_2955_){
_start:
{
lean_object* v_res_2956_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0___redArg(v_beforeStx_2946_, v_afterStx_2947_, v_x_2948_, v___y_2949_, v___y_2950_, v___y_2951_, v___y_2952_, v___y_2953_, v___y_2954_);
v_res_2956_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2956_, 0, _res.v0);
}
lean_dec(v___y_2954_);
lean_dec_ref(v___y_2953_);
lean_dec(v___y_2952_);
lean_dec_ref(v___y_2951_);
lean_dec(v___y_2950_);
lean_dec_ref(v___y_2949_);
return v_res_2956_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0(lean_object* v_00_u03b1_2957_, lean_object* v_beforeStx_2958_, lean_object* v_afterStx_2959_, lean_object* v_x_2960_, lean_object* v___y_2961_, lean_object* v___y_2962_, lean_object* v___y_2963_, lean_object* v___y_2964_, lean_object* v___y_2965_, lean_object* v___y_2966_){
_start:
{
return l_Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0___redArg(v_beforeStx_2958_, v_afterStx_2959_, v_x_2960_, v___y_2961_, v___y_2962_, v___y_2963_, v___y_2964_, v___y_2965_, v___y_2966_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0___boxed(lean_object* v_00_u03b1_2970_, lean_object* v_beforeStx_2971_, lean_object* v_afterStx_2972_, lean_object* v_x_2973_, lean_object* v___y_2974_, lean_object* v___y_2975_, lean_object* v___y_2976_, lean_object* v___y_2977_, lean_object* v___y_2978_, lean_object* v___y_2979_, lean_object* v___y_2980_){
_start:
{
lean_object* v_res_2981_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0(v_00_u03b1_2970_, v_beforeStx_2971_, v_afterStx_2972_, v_x_2973_, v___y_2974_, v___y_2975_, v___y_2976_, v___y_2977_, v___y_2978_, v___y_2979_);
v_res_2981_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2981_, 0, _res.v0);
}
lean_dec(v___y_2979_);
lean_dec_ref(v___y_2978_);
lean_dec(v___y_2977_);
lean_dec_ref(v___y_2976_);
lean_dec(v___y_2975_);
lean_dec_ref(v___y_2974_);
return v_res_2981_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore___lam__0(lean_object* v_lhs_2982_, lean_object* v_rhs_2983_, uint8_t v_kind_2984_, lean_object* v_f_2985_, lean_object* v___y_2986_, lean_object* v___y_2987_, lean_object* v___y_2988_, lean_object* v___y_2989_, lean_object* v___y_2990_, lean_object* v___y_2991_){
_start:
{
lean_object* v___y_2993_; uint8_t v___y_2994_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore(v_lhs_2982_, v___y_2986_, v___y_2987_, v___y_2988_, v___y_2989_, v___y_2990_, v___y_2991_);
v___y_2993_ = _res.v0;
v___y_2994_ = _res.v1;
}
if (v___y_2994_ == 0)
{
lean_object* v___y_2995_; uint8_t v___y_2996_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore(v_rhs_2983_, v___y_2986_, v___y_2987_, v___y_2988_, v___y_2989_, v___y_2990_, v___y_2991_);
v___y_2995_ = _res.v0;
v___y_2996_ = _res.v1;
}
if (v___y_2996_ == 0)
{
uint8_t v___x_2997_; uint8_t v___x_2998_; 
v___x_2997_ = 1;
v___x_2998_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_instBEqBinOpKind_beq(v_kind_2984_, v___x_2997_);
return l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_mkBinOp(v___x_2998_, v_f_2985_, v___y_2993_, v___y_2995_, v___y_2986_, v___y_2987_, v___y_2988_, v___y_2989_, v___y_2990_, v___y_2991_);
}
else
{
lean_dec(v___y_2993_);
lean_dec_ref(v_f_2985_);
struct lean_results_1 _res = {v___y_2995_, v___y_2996_};
return _res;
}
}
else
{
lean_dec_ref(v_f_2985_);
lean_dec_ref(v_rhs_2983_);
struct lean_results_1 _res = {v___y_2993_, v___y_2994_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore___lam__0___boxed(lean_object* v_lhs_3001_, lean_object* v_rhs_3002_, lean_object* v_kind_3003_, lean_object* v_f_3004_, lean_object* v___y_3005_, lean_object* v___y_3006_, lean_object* v___y_3007_, lean_object* v___y_3008_, lean_object* v___y_3009_, lean_object* v___y_3010_, lean_object* v___y_3011_){
_start:
{
uint8_t v_kind_6485__boxed_3012_; lean_object* v_res_3013_; 
v_kind_6485__boxed_3012_ = lean_unbox(v_kind_3003_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore___lam__0(v_lhs_3001_, v_rhs_3002_, v_kind_6485__boxed_3012_, v_f_3004_, v___y_3005_, v___y_3006_, v___y_3007_, v___y_3008_, v___y_3009_, v___y_3010_);
v_res_3013_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3013_, 0, _res.v0);
}
lean_dec(v___y_3010_);
lean_dec_ref(v___y_3009_);
lean_dec(v___y_3008_);
lean_dec_ref(v___y_3007_);
lean_dec(v___y_3006_);
lean_dec_ref(v___y_3005_);
return v_res_3013_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore___lam__1___boxed(lean_object* v_arg_3014_, lean_object* v_f_3015_, lean_object* v___y_3016_, lean_object* v___y_3017_, lean_object* v___y_3018_, lean_object* v___y_3019_, lean_object* v___y_3020_, lean_object* v___y_3021_, lean_object* v___y_3022_){
_start:
{
lean_object* v_res_3023_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore___lam__1(v_arg_3014_, v_f_3015_, v___y_3016_, v___y_3017_, v___y_3018_, v___y_3019_, v___y_3020_, v___y_3021_);
v_res_3023_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3023_, 0, _res.v0);
}
lean_dec(v___y_3021_);
lean_dec_ref(v___y_3020_);
lean_dec(v___y_3019_);
lean_dec_ref(v___y_3018_);
lean_dec(v___y_3017_);
lean_dec_ref(v___y_3016_);
return v_res_3023_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore___boxed(lean_object* v_t_3024_, lean_object* v_a_3025_, lean_object* v_a_3026_, lean_object* v_a_3027_, lean_object* v_a_3028_, lean_object* v_a_3029_, lean_object* v_a_3030_, lean_object* v_a_3031_){
_start:
{
lean_object* v_res_3032_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore(v_t_3024_, v_a_3025_, v_a_3026_, v_a_3027_, v_a_3028_, v_a_3029_, v_a_3030_);
v_res_3032_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3032_, 0, _res.v0);
}
lean_dec(v_a_3030_);
lean_dec_ref(v_a_3029_);
lean_dec(v_a_3028_);
lean_dec_ref(v_a_3027_);
lean_dec(v_a_3026_);
lean_dec_ref(v_a_3025_);
return v_res_3032_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore(lean_object* v_t_3033_, lean_object* v_a_3034_, lean_object* v_a_3035_, lean_object* v_a_3036_, lean_object* v_a_3037_, lean_object* v_a_3038_, lean_object* v_a_3039_){
_start:
{
switch(lean_ptr_tag(v_t_3033_))
{
case 0:
{
lean_object* v_infoTrees_3041_; lean_object* v_val_3042_; lean_object* v___x_3043_; lean_object* v_infoState_3044_; lean_object* v_env_3045_; lean_object* v_nextMacroScope_3046_; lean_object* v_ngen_3047_; lean_object* v_auxDeclNGen_3048_; lean_object* v_traceState_3049_; lean_object* v_cache_3050_; lean_object* v_recordedDeps_3051_; lean_object* v_messages_3052_; lean_object* v_snapshotTasks_3053_; lean_object* v___x_3055_; uint8_t v_isShared_3056_; uint8_t v_isSharedCheck_3074_; 
v_infoTrees_3041_ = lean_ctor_get(v_t_3033_, 1);
lean_inc_ref(v_infoTrees_3041_);
v_val_3042_ = lean_ctor_get(v_t_3033_, 2);
lean_inc_ref(v_val_3042_);
lean_dec_ref_known(v_t_3033_, 3);
v___x_3043_ = lean_st_ref_take(v_a_3039_);
v_infoState_3044_ = lean_ctor_get(v___x_3043_, 8);
v_env_3045_ = lean_ctor_get(v___x_3043_, 0);
v_nextMacroScope_3046_ = lean_ctor_get(v___x_3043_, 1);
v_ngen_3047_ = lean_ctor_get(v___x_3043_, 2);
v_auxDeclNGen_3048_ = lean_ctor_get(v___x_3043_, 3);
v_traceState_3049_ = lean_ctor_get(v___x_3043_, 4);
v_cache_3050_ = lean_ctor_get(v___x_3043_, 5);
v_recordedDeps_3051_ = lean_ctor_get(v___x_3043_, 6);
v_messages_3052_ = lean_ctor_get(v___x_3043_, 7);
v_snapshotTasks_3053_ = lean_ctor_get(v___x_3043_, 9);
v_isSharedCheck_3074_ = !lean_is_exclusive(v___x_3043_);
if (v_isSharedCheck_3074_ == 0)
{
v___x_3055_ = v___x_3043_;
v_isShared_3056_ = v_isSharedCheck_3074_;
goto v_resetjp_3054_;
}
else
{
lean_inc(v_snapshotTasks_3053_);
lean_inc(v_infoState_3044_);
lean_inc(v_messages_3052_);
lean_inc(v_recordedDeps_3051_);
lean_inc(v_cache_3050_);
lean_inc(v_traceState_3049_);
lean_inc(v_auxDeclNGen_3048_);
lean_inc(v_ngen_3047_);
lean_inc(v_nextMacroScope_3046_);
lean_inc(v_env_3045_);
lean_dec(v___x_3043_);
v___x_3055_ = lean_box(0);
v_isShared_3056_ = v_isSharedCheck_3074_;
goto v_resetjp_3054_;
}
v_resetjp_3054_:
{
uint8_t v_enabled_3057_; lean_object* v_assignment_3058_; lean_object* v_lazyAssignment_3059_; lean_object* v_trees_3060_; lean_object* v___x_3062_; uint8_t v_isShared_3063_; uint8_t v_isSharedCheck_3073_; 
v_enabled_3057_ = lean_ctor_get_uint8(v_infoState_3044_, sizeof(void*)*3);
v_assignment_3058_ = lean_ctor_get(v_infoState_3044_, 0);
v_lazyAssignment_3059_ = lean_ctor_get(v_infoState_3044_, 1);
v_trees_3060_ = lean_ctor_get(v_infoState_3044_, 2);
v_isSharedCheck_3073_ = !lean_is_exclusive(v_infoState_3044_);
if (v_isSharedCheck_3073_ == 0)
{
v___x_3062_ = v_infoState_3044_;
v_isShared_3063_ = v_isSharedCheck_3073_;
goto v_resetjp_3061_;
}
else
{
lean_inc(v_trees_3060_);
lean_inc(v_lazyAssignment_3059_);
lean_inc(v_assignment_3058_);
lean_dec(v_infoState_3044_);
v___x_3062_ = lean_box(0);
v_isShared_3063_ = v_isSharedCheck_3073_;
goto v_resetjp_3061_;
}
v_resetjp_3061_:
{
lean_object* v___x_3064_; lean_object* v___x_3066_; 
v___x_3064_ = l_Lean_PersistentArray_append___redArg(v_trees_3060_, v_infoTrees_3041_);
lean_dec_ref(v_infoTrees_3041_);
if (v_isShared_3063_ == 0)
{
lean_ctor_set(v___x_3062_, 2, v___x_3064_);
v___x_3066_ = v___x_3062_;
goto v_reusejp_3065_;
}
else
{
lean_object* v_reuseFailAlloc_3072_; 
v_reuseFailAlloc_3072_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3072_, 0, v_assignment_3058_);
lean_ctor_set(v_reuseFailAlloc_3072_, 1, v_lazyAssignment_3059_);
lean_ctor_set(v_reuseFailAlloc_3072_, 2, v___x_3064_);
lean_ctor_set_uint8(v_reuseFailAlloc_3072_, sizeof(void*)*3, v_enabled_3057_);
v___x_3066_ = v_reuseFailAlloc_3072_;
goto v_reusejp_3065_;
}
v_reusejp_3065_:
{
lean_object* v___x_3068_; 
if (v_isShared_3056_ == 0)
{
lean_ctor_set(v___x_3055_, 8, v___x_3066_);
v___x_3068_ = v___x_3055_;
goto v_reusejp_3067_;
}
else
{
lean_object* v_reuseFailAlloc_3071_; 
v_reuseFailAlloc_3071_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3071_, 0, v_env_3045_);
lean_ctor_set(v_reuseFailAlloc_3071_, 1, v_nextMacroScope_3046_);
lean_ctor_set(v_reuseFailAlloc_3071_, 2, v_ngen_3047_);
lean_ctor_set(v_reuseFailAlloc_3071_, 3, v_auxDeclNGen_3048_);
lean_ctor_set(v_reuseFailAlloc_3071_, 4, v_traceState_3049_);
lean_ctor_set(v_reuseFailAlloc_3071_, 5, v_cache_3050_);
lean_ctor_set(v_reuseFailAlloc_3071_, 6, v_recordedDeps_3051_);
lean_ctor_set(v_reuseFailAlloc_3071_, 7, v_messages_3052_);
lean_ctor_set(v_reuseFailAlloc_3071_, 8, v___x_3066_);
lean_ctor_set(v_reuseFailAlloc_3071_, 9, v_snapshotTasks_3053_);
v___x_3068_ = v_reuseFailAlloc_3071_;
goto v_reusejp_3067_;
}
v_reusejp_3067_:
{
lean_object* v___x_3069_; uint8_t v_tag_3070_; 
v___x_3069_ = lean_st_ref_put(v_a_3039_, v___x_3068_);
v_tag_3070_ = 0;
struct lean_results_1 _res = {v_val_3042_, v_tag_3070_};
return _res;
}
}
}
}
}
case 1:
{
lean_object* v_ref_3075_; uint8_t v_kind_3076_; lean_object* v_f_3077_; lean_object* v_lhs_3078_; lean_object* v_rhs_3079_; lean_object* v_toCold_3080_; lean_object* v_currRecDepth_3081_; lean_object* v_ref_3082_; uint16_t v_optionFlags_3083_; uint8_t v_suppressElabErrors_3084_; uint8_t v_checkDeprecated_3085_; uint8_t v_isRecordingDeps_3086_; lean_object* v___x_3087_; lean_object* v___f_3088_; lean_object* v___x_3089_; lean_object* v___x_3090_; uint8_t v___x_3091_; lean_object* v_ref_3092_; lean_object* v___x_3093_; lean_object* v___y_3094_; uint8_t v___y_3095_; 
v_ref_3075_ = lean_ctor_get(v_t_3033_, 0);
lean_inc(v_ref_3075_);
v_kind_3076_ = lean_ctor_get_uint8(v_t_3033_, sizeof(void*)*4);
v_f_3077_ = lean_ctor_get(v_t_3033_, 1);
lean_inc_ref(v_f_3077_);
v_lhs_3078_ = lean_ctor_get(v_t_3033_, 2);
lean_inc_ref(v_lhs_3078_);
v_rhs_3079_ = lean_ctor_get(v_t_3033_, 3);
lean_inc_ref(v_rhs_3079_);
lean_dec_ref_known(v_t_3033_, 4);
v_toCold_3080_ = lean_ctor_get(v_a_3038_, 0);
v_currRecDepth_3081_ = lean_ctor_get(v_a_3038_, 1);
v_ref_3082_ = lean_ctor_get(v_a_3038_, 2);
v_optionFlags_3083_ = lean_ctor_get_uint16(v_a_3038_, sizeof(void*)*3);
v_suppressElabErrors_3084_ = lean_ctor_get_uint8(v_a_3038_, sizeof(void*)*3 + 2);
v_checkDeprecated_3085_ = lean_ctor_get_uint8(v_a_3038_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3086_ = lean_ctor_get_uint8(v_a_3038_, sizeof(void*)*3 + 4);
v___x_3087_ = lean_box(v_kind_3076_);
v___f_3088_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore___lam__0___boxed), 11, 4);
lean_closure_set(v___f_3088_, 0, v_lhs_3078_);
lean_closure_set(v___f_3088_, 1, v_rhs_3079_);
lean_closure_set(v___f_3088_, 2, v___x_3087_);
lean_closure_set(v___f_3088_, 3, v_f_3077_);
v___x_3089_ = lean_box(0);
v___x_3090_ = lean_box(0);
v___x_3091_ = 0;
v_ref_3092_ = l_Lean_replaceRef(v_ref_3075_, v_ref_3082_);
lean_inc(v_currRecDepth_3081_);
lean_inc_ref(v_toCold_3080_);
v___x_3093_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3093_, 0, v_toCold_3080_);
lean_ctor_set(v___x_3093_, 1, v_currRecDepth_3081_);
lean_ctor_set(v___x_3093_, 2, v_ref_3092_);
lean_ctor_set_uint16(v___x_3093_, sizeof(void*)*3, v_optionFlags_3083_);
lean_ctor_set_uint8(v___x_3093_, sizeof(void*)*3 + 2, v_suppressElabErrors_3084_);
lean_ctor_set_uint8(v___x_3093_, sizeof(void*)*3 + 3, v_checkDeprecated_3085_);
lean_ctor_set_uint8(v___x_3093_, sizeof(void*)*3 + 4, v_isRecordingDeps_3086_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_withTermInfoContext_x27(v___x_3089_, v_ref_3075_, v___f_3088_, v___x_3090_, v___x_3090_, v___x_3091_, v___x_3091_, v_a_3034_, v_a_3035_, v_a_3036_, v_a_3037_, v___x_3093_, v_a_3039_);
v___y_3094_ = _res.v0;
v___y_3095_ = _res.v1;
}
lean_dec_ref_known(v___x_3093_, 3);
struct lean_results_1 _res = {v___y_3094_, v___y_3095_};
return _res;
}
case 2:
{
lean_object* v_ref_3096_; lean_object* v_f_3097_; lean_object* v_arg_3098_; lean_object* v_toCold_3099_; lean_object* v_currRecDepth_3100_; lean_object* v_ref_3101_; uint16_t v_optionFlags_3102_; uint8_t v_suppressElabErrors_3103_; uint8_t v_checkDeprecated_3104_; uint8_t v_isRecordingDeps_3105_; lean_object* v___f_3106_; lean_object* v___x_3107_; lean_object* v___x_3108_; uint8_t v___x_3109_; lean_object* v_ref_3110_; lean_object* v___x_3111_; lean_object* v___y_3112_; uint8_t v___y_3113_; 
v_ref_3096_ = lean_ctor_get(v_t_3033_, 0);
lean_inc(v_ref_3096_);
v_f_3097_ = lean_ctor_get(v_t_3033_, 1);
lean_inc_ref(v_f_3097_);
v_arg_3098_ = lean_ctor_get(v_t_3033_, 2);
lean_inc_ref(v_arg_3098_);
lean_dec_ref_known(v_t_3033_, 3);
v_toCold_3099_ = lean_ctor_get(v_a_3038_, 0);
v_currRecDepth_3100_ = lean_ctor_get(v_a_3038_, 1);
v_ref_3101_ = lean_ctor_get(v_a_3038_, 2);
v_optionFlags_3102_ = lean_ctor_get_uint16(v_a_3038_, sizeof(void*)*3);
v_suppressElabErrors_3103_ = lean_ctor_get_uint8(v_a_3038_, sizeof(void*)*3 + 2);
v_checkDeprecated_3104_ = lean_ctor_get_uint8(v_a_3038_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3105_ = lean_ctor_get_uint8(v_a_3038_, sizeof(void*)*3 + 4);
v___f_3106_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore___lam__1___boxed), 9, 2);
lean_closure_set(v___f_3106_, 0, v_arg_3098_);
lean_closure_set(v___f_3106_, 1, v_f_3097_);
v___x_3107_ = lean_box(0);
v___x_3108_ = lean_box(0);
v___x_3109_ = 0;
v_ref_3110_ = l_Lean_replaceRef(v_ref_3096_, v_ref_3101_);
lean_inc(v_currRecDepth_3100_);
lean_inc_ref(v_toCold_3099_);
v___x_3111_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3111_, 0, v_toCold_3099_);
lean_ctor_set(v___x_3111_, 1, v_currRecDepth_3100_);
lean_ctor_set(v___x_3111_, 2, v_ref_3110_);
lean_ctor_set_uint16(v___x_3111_, sizeof(void*)*3, v_optionFlags_3102_);
lean_ctor_set_uint8(v___x_3111_, sizeof(void*)*3 + 2, v_suppressElabErrors_3103_);
lean_ctor_set_uint8(v___x_3111_, sizeof(void*)*3 + 3, v_checkDeprecated_3104_);
lean_ctor_set_uint8(v___x_3111_, sizeof(void*)*3 + 4, v_isRecordingDeps_3105_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_withTermInfoContext_x27(v___x_3107_, v_ref_3096_, v___f_3106_, v___x_3108_, v___x_3108_, v___x_3109_, v___x_3109_, v_a_3034_, v_a_3035_, v_a_3036_, v_a_3037_, v___x_3111_, v_a_3039_);
v___y_3112_ = _res.v0;
v___y_3113_ = _res.v1;
}
lean_dec_ref_known(v___x_3111_, 3);
struct lean_results_1 _res = {v___y_3112_, v___y_3113_};
return _res;
}
case 3:
{
lean_object* v_macroName_3114_; lean_object* v_stx_3115_; lean_object* v_stx_x27_3116_; lean_object* v_nested_3117_; lean_object* v_toCold_3118_; lean_object* v_currRecDepth_3119_; lean_object* v_ref_3120_; uint16_t v_optionFlags_3121_; uint8_t v_suppressElabErrors_3122_; uint8_t v_checkDeprecated_3123_; uint8_t v_isRecordingDeps_3124_; lean_object* v___x_3125_; lean_object* v___x_3126_; lean_object* v___x_3127_; uint8_t v___x_3128_; lean_object* v_ref_3129_; lean_object* v___x_3130_; lean_object* v___y_3131_; uint8_t v___y_3132_; 
v_macroName_3114_ = lean_ctor_get(v_t_3033_, 0);
lean_inc(v_macroName_3114_);
v_stx_3115_ = lean_ctor_get(v_t_3033_, 1);
lean_inc_n(v_stx_3115_, 2);
v_stx_x27_3116_ = lean_ctor_get(v_t_3033_, 2);
lean_inc(v_stx_x27_3116_);
v_nested_3117_ = lean_ctor_get(v_t_3033_, 3);
lean_inc_ref(v_nested_3117_);
lean_dec_ref_known(v_t_3033_, 4);
v_toCold_3118_ = lean_ctor_get(v_a_3038_, 0);
v_currRecDepth_3119_ = lean_ctor_get(v_a_3038_, 1);
v_ref_3120_ = lean_ctor_get(v_a_3038_, 2);
v_optionFlags_3121_ = lean_ctor_get_uint16(v_a_3038_, sizeof(void*)*3);
v_suppressElabErrors_3122_ = lean_ctor_get_uint8(v_a_3038_, sizeof(void*)*3 + 2);
v_checkDeprecated_3123_ = lean_ctor_get_uint8(v_a_3038_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3124_ = lean_ctor_get_uint8(v_a_3038_, sizeof(void*)*3 + 4);
v___x_3125_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore___boxed), 8, 1);
lean_closure_set(v___x_3125_, 0, v_nested_3117_);
v___x_3126_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0___boxed), 11, 4);
lean_closure_set(v___x_3126_, 0, lean_box(0));
lean_closure_set(v___x_3126_, 1, v_stx_3115_);
lean_closure_set(v___x_3126_, 2, v_stx_x27_3116_);
lean_closure_set(v___x_3126_, 3, v___x_3125_);
v___x_3127_ = lean_box(0);
v___x_3128_ = 0;
v_ref_3129_ = l_Lean_replaceRef(v_stx_3115_, v_ref_3120_);
lean_inc(v_currRecDepth_3119_);
lean_inc_ref(v_toCold_3118_);
v___x_3130_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3130_, 0, v_toCold_3118_);
lean_ctor_set(v___x_3130_, 1, v_currRecDepth_3119_);
lean_ctor_set(v___x_3130_, 2, v_ref_3129_);
lean_ctor_set_uint16(v___x_3130_, sizeof(void*)*3, v_optionFlags_3121_);
lean_ctor_set_uint8(v___x_3130_, sizeof(void*)*3 + 2, v_suppressElabErrors_3122_);
lean_ctor_set_uint8(v___x_3130_, sizeof(void*)*3 + 3, v_checkDeprecated_3123_);
lean_ctor_set_uint8(v___x_3130_, sizeof(void*)*3 + 4, v_isRecordingDeps_3124_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_withTermInfoContext_x27(v_macroName_3114_, v_stx_3115_, v___x_3126_, v___x_3127_, v___x_3127_, v___x_3128_, v___x_3128_, v_a_3034_, v_a_3035_, v_a_3036_, v_a_3037_, v___x_3130_, v_a_3039_);
v___y_3131_ = _res.v0;
v___y_3132_ = _res.v1;
}
lean_dec_ref_known(v___x_3130_, 3);
struct lean_results_1 _res = {v___y_3131_, v___y_3132_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore___lam__1(lean_object* v_arg_3133_, lean_object* v_f_3134_, lean_object* v___y_3135_, lean_object* v___y_3136_, lean_object* v___y_3137_, lean_object* v___y_3138_, lean_object* v___y_3139_, lean_object* v___y_3140_){
_start:
{
lean_object* v___y_3142_; uint8_t v___y_3143_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore(v_arg_3133_, v___y_3135_, v___y_3136_, v___y_3137_, v___y_3138_, v___y_3139_, v___y_3140_);
v___y_3142_ = _res.v0;
v___y_3143_ = _res.v1;
}
if (v___y_3143_ == 0)
{
return l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_mkUnOp(v_f_3134_, v___y_3142_, v___y_3135_, v___y_3136_, v___y_3137_, v___y_3138_, v___y_3139_, v___y_3140_);
}
else
{
lean_dec_ref(v_f_3134_);
struct lean_results_1 _res = {v___y_3142_, v___y_3143_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0(lean_object* v_00_u03b1_3146_, lean_object* v_stx_3147_, lean_object* v_output_3148_, lean_object* v_x_3149_, lean_object* v___y_3150_, lean_object* v___y_3151_, lean_object* v___y_3152_, lean_object* v___y_3153_, lean_object* v___y_3154_, lean_object* v___y_3155_){
_start:
{
return l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0___redArg(v_stx_3147_, v_output_3148_, v_x_3149_, v___y_3150_, v___y_3151_, v___y_3152_, v___y_3153_, v___y_3154_, v___y_3155_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0___boxed(lean_object* v_00_u03b1_3159_, lean_object* v_stx_3160_, lean_object* v_output_3161_, lean_object* v_x_3162_, lean_object* v___y_3163_, lean_object* v___y_3164_, lean_object* v___y_3165_, lean_object* v___y_3166_, lean_object* v___y_3167_, lean_object* v___y_3168_, lean_object* v___y_3169_){
_start:
{
lean_object* v_res_3170_; 
{
struct lean_results_1 _res = l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0(v_00_u03b1_3159_, v_stx_3160_, v_output_3161_, v_x_3162_, v___y_3163_, v___y_3164_, v___y_3165_, v___y_3166_, v___y_3167_, v___y_3168_);
v_res_3170_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3170_, 0, _res.v0);
}
lean_dec(v___y_3168_);
lean_dec_ref(v___y_3167_);
lean_dec(v___y_3166_);
lean_dec_ref(v___y_3165_);
lean_dec(v___y_3164_);
lean_dec_ref(v___y_3163_);
return v_res_3170_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3171_, lean_object* v_x_3172_, lean_object* v_mkInfoTree_3173_, lean_object* v___y_3174_, lean_object* v___y_3175_, lean_object* v___y_3176_, lean_object* v___y_3177_, lean_object* v___y_3178_, lean_object* v___y_3179_){
_start:
{
return l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0_spec__1___redArg(v_x_3172_, v_mkInfoTree_3173_, v___y_3174_, v___y_3175_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_3183_, lean_object* v_x_3184_, lean_object* v_mkInfoTree_3185_, lean_object* v___y_3186_, lean_object* v___y_3187_, lean_object* v___y_3188_, lean_object* v___y_3189_, lean_object* v___y_3190_, lean_object* v___y_3191_, lean_object* v___y_3192_){
_start:
{
lean_object* v_res_3193_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore_spec__0_spec__0_spec__1(v_00_u03b1_3183_, v_x_3184_, v_mkInfoTree_3185_, v___y_3186_, v___y_3187_, v___y_3188_, v___y_3189_, v___y_3190_, v___y_3191_);
v_res_3193_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3193_, 0, _res.v0);
}
lean_dec(v___y_3191_);
lean_dec_ref(v___y_3190_);
lean_dec(v___y_3189_);
lean_dec_ref(v___y_3188_);
lean_dec(v___y_3187_);
lean_dec_ref(v___y_3186_);
return v_res_3193_;
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0_spec__0(lean_object* v___x_3194_, uint8_t v___x_3195_, lean_object* v_a_3196_, lean_object* v_a_3197_){
_start:
{
if (!lean_is_scalar(v_a_3196_))
{
lean_object* v_head_3199_; lean_object* v_tail_3200_; lean_object* v___x_3202_; uint8_t v_isShared_3203_; uint8_t v_isSharedCheck_3211_; 
v_head_3199_ = lean_ctor_get(v_a_3196_, 0);
v_tail_3200_ = lean_ctor_get(v_a_3196_, 1);
v_isSharedCheck_3211_ = !lean_is_exclusive(v_a_3196_);
if (v_isSharedCheck_3211_ == 0)
{
v___x_3202_ = v_a_3196_;
v_isShared_3203_ = v_isSharedCheck_3211_;
goto v_resetjp_3201_;
}
else
{
lean_inc(v_tail_3200_);
lean_inc(v_head_3199_);
lean_dec(v_a_3196_);
v___x_3202_ = lean_box(0);
v_isShared_3203_ = v_isSharedCheck_3211_;
goto v_resetjp_3201_;
}
v_resetjp_3201_:
{
lean_object* v_fst_3204_; uint8_t v___x_3205_; 
v_fst_3204_ = lean_ctor_get(v_head_3199_, 0);
v___x_3205_ = l_Lean_Environment_contains(v___x_3194_, v_fst_3204_, v___x_3195_);
if (v___x_3205_ == 0)
{
lean_del_object(v___x_3202_);
lean_dec(v_head_3199_);
v_a_3196_ = v_tail_3200_;
goto _start;
}
else
{
lean_object* v___x_3208_; 
if (v_isShared_3203_ == 0)
{
lean_ctor_set(v___x_3202_, 1, v_a_3197_);
v___x_3208_ = v___x_3202_;
goto v_reusejp_3207_;
}
else
{
lean_object* v_reuseFailAlloc_3210_; 
v_reuseFailAlloc_3210_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3210_, 0, v_head_3199_);
lean_ctor_set(v_reuseFailAlloc_3210_, 1, v_a_3197_);
v___x_3208_ = v_reuseFailAlloc_3210_;
goto v_reusejp_3207_;
}
v_reusejp_3207_:
{
v_a_3196_ = v_tail_3200_;
v_a_3197_ = v___x_3208_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3198_; 
v___x_3198_ = l_List_reverse___redArg(v_a_3197_);
return v___x_3198_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0_spec__0___boxed(lean_object* v___x_3212_, lean_object* v___x_3213_, lean_object* v_a_3214_, lean_object* v_a_3215_){
_start:
{
uint8_t v___x_4060__boxed_3216_; lean_object* v_res_3217_; 
v___x_4060__boxed_3216_ = lean_unbox(v___x_3213_);
v_res_3217_ = l_List_filterTR_loop___at___00Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0_spec__0(v___x_3212_, v___x_4060__boxed_3216_, v_a_3214_, v_a_3215_);
lean_dec_ref(v___x_3212_);
return v_res_3217_;
}
}
static lean_object* _init_l_Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_3218_; lean_object* v___x_3219_; 
v___x_3218_ = l_Lean_Meta_instInhabitedDefaultInstances_default;
v___x_3219_ = lean_thunk_pure(v___x_3218_);
return v___x_3219_;
}
}
static lean_object* _init_l_Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_3220_; lean_object* v___x_3221_; lean_object* v___x_3222_; 
v___x_3220_ = lean_obj_once(&l_Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0___redArg___closed__0, &l_Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0___redArg___closed__0_once, _init_l_Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0___redArg___closed__0);
v___x_3221_ = lean_box(0);
v___x_3222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3222_, 0, v___x_3221_);
lean_ctor_set(v___x_3222_, 1, v___x_3220_);
return v___x_3222_;
}
}
static lean_object* _init_l_Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_3223_; lean_object* v___x_3224_; 
v___x_3223_ = lean_obj_once(&l_Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0___redArg___closed__1, &l_Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0___redArg___closed__1_once, _init_l_Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0___redArg___closed__1);
v___x_3224_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_3223_);
return v___x_3224_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0___redArg(lean_object* v_className_3225_, lean_object* v___y_3226_){
_start:
{
lean_object* v___x_3228_; lean_object* v_env_3229_; lean_object* v___y_3231_; lean_object* v___x_3237_; lean_object* v_toEnvExtension_3238_; lean_object* v_asyncMode_3239_; lean_object* v___x_3240_; lean_object* v___x_3241_; uint8_t v___x_3242_; lean_object* v___x_3243_; lean_object* v___x_3244_; lean_object* v_state_3245_; lean_object* v_snd_3246_; lean_object* v___x_3247_; lean_object* v_defaultInstances_3248_; lean_object* v___x_3249_; 
v___x_3228_ = lean_st_ref_get(v___y_3226_);
v_env_3229_ = lean_ctor_get(v___x_3228_, 0);
lean_inc_ref(v_env_3229_);
lean_dec(v___x_3228_);
v___x_3237_ = l_Lean_Meta_defaultInstanceExtension;
v_toEnvExtension_3238_ = lean_ctor_get(v___x_3237_, 0);
v_asyncMode_3239_ = lean_ctor_get(v_toEnvExtension_3238_, 2);
v___x_3240_ = lean_box(0);
v___x_3241_ = lean_box(0);
v___x_3242_ = 0;
v___x_3243_ = lean_obj_once(&l_Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0___redArg___closed__2, &l_Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0___redArg___closed__2_once, _init_l_Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0___redArg___closed__2);
v___x_3244_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3243_, v_toEnvExtension_3238_, v_env_3229_, v_asyncMode_3239_, v___x_3240_, v___x_3242_);
v_state_3245_ = lean_ctor_get(v___x_3244_, 1);
lean_inc(v_state_3245_);
lean_dec(v___x_3244_);
v_snd_3246_ = lean_ctor_get(v_state_3245_, 1);
lean_inc(v_snd_3246_);
lean_dec(v_state_3245_);
v___x_3247_ = lean_thunk_get_own(v_snd_3246_);
lean_dec(v_snd_3246_);
v_defaultInstances_3248_ = lean_ctor_get(v___x_3247_, 0);
lean_inc(v_defaultInstances_3248_);
lean_dec(v___x_3247_);
v___x_3249_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_defaultInstances_3248_, v_className_3225_);
lean_dec(v_defaultInstances_3248_);
if (!lean_is_scalar(v___x_3249_))
{
lean_object* v_val_3250_; 
v_val_3250_ = lean_ctor_get(v___x_3249_, 0);
lean_inc(v_val_3250_);
lean_dec_ref_known(v___x_3249_, 1);
v___y_3231_ = v_val_3250_;
goto v___jp_3230_;
}
else
{
v___y_3231_ = v___x_3241_;
goto v___jp_3230_;
}
v___jp_3230_:
{
uint8_t v_isExporting_3232_; 
v_isExporting_3232_ = lean_ctor_get_uint8(v_env_3229_, sizeof(void*)*13);
if (v_isExporting_3232_ == 0)
{
uint8_t v_tag_3233_; 
lean_dec_ref(v_env_3229_);
v_tag_3233_ = 0;
struct lean_results_1 _res = {v___y_3231_, v_tag_3233_};
return _res;
}
else
{
lean_object* v___x_3234_; lean_object* v___x_3235_; uint8_t v_tag_3236_; 
v___x_3234_ = lean_box(0);
v___x_3235_ = l_List_filterTR_loop___at___00Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0_spec__0(v_env_3229_, v_isExporting_3232_, v___y_3231_, v___x_3234_);
lean_dec_ref(v_env_3229_);
v_tag_3236_ = 0;
struct lean_results_1 _res = {v___x_3235_, v_tag_3236_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0___redArg___boxed(lean_object* v_className_3251_, lean_object* v___y_3252_, lean_object* v___y_3253_){
_start:
{
lean_object* v_res_3254_; 
{
struct lean_results_1 _res = l_Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0___redArg(v_className_3251_, v___y_3252_);
v_res_3254_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3254_, 0, _res.v0);
}
lean_dec(v___y_3252_);
lean_dec(v_className_3251_);
return v_res_3254_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__6_spec__7___redArg(lean_object* v_msg_3255_, lean_object* v_declHint_3256_, lean_object* v___y_3257_){
_start:
{
lean_object* v___x_3259_; lean_object* v___x_3260_; lean_object* v_env_3261_; uint8_t v___x_3262_; 
v___x_3259_ = lean_box(0);
v___x_3260_ = lean_st_ref_get(v___y_3257_);
v_env_3261_ = lean_ctor_get(v___x_3260_, 0);
lean_inc_ref(v_env_3261_);
lean_dec(v___x_3260_);
v___x_3262_ = l_Lean_Name_isAnonymous(v_declHint_3256_);
if (v___x_3262_ == 0)
{
uint8_t v_isExporting_3263_; 
v_isExporting_3263_ = lean_ctor_get_uint8(v_env_3261_, sizeof(void*)*13);
if (v_isExporting_3263_ == 0)
{
uint8_t v_tag_3264_; 
lean_dec_ref(v_env_3261_);
lean_dec(v_declHint_3256_);
v_tag_3264_ = 0;
struct lean_results_1 _res = {v_msg_3255_, v_tag_3264_};
return _res;
}
else
{
lean_object* v___x_3265_; uint8_t v___x_3266_; 
lean_inc_ref(v_env_3261_);
v___x_3265_ = l_Lean_Environment_setExporting(v_env_3261_, v___x_3262_);
v___x_3266_ = l_Lean_Environment_contains(v___x_3265_, v_declHint_3256_, v_isExporting_3263_);
if (v___x_3266_ == 0)
{
uint8_t v_tag_3267_; 
lean_dec_ref(v___x_3265_);
lean_dec_ref(v_env_3261_);
lean_dec(v_declHint_3256_);
v_tag_3267_ = 0;
struct lean_results_1 _res = {v_msg_3255_, v_tag_3267_};
return _res;
}
else
{
lean_object* v___x_3268_; lean_object* v___x_3269_; lean_object* v___x_3270_; lean_object* v___x_3271_; lean_object* v___x_3272_; lean_object* v___x_3273_; lean_object* v___x_3274_; lean_object* v_c_3275_; lean_object* v___x_3276_; 
v___x_3268_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__2);
v___x_3269_ = lean_unsigned_to_nat(32u);
v___x_3270_ = lean_mk_empty_array_with_capacity(v___x_3269_);
lean_dec_ref(v___x_3270_);
v___x_3271_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__5);
v___x_3272_ = l_Lean_Options_empty;
lean_inc_ref(v___x_3265_);
v___x_3273_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3273_, 0, v___x_3265_);
lean_ctor_set(v___x_3273_, 1, v___x_3268_);
lean_ctor_set(v___x_3273_, 2, v___x_3271_);
lean_ctor_set(v___x_3273_, 3, v___x_3272_);
lean_inc(v_declHint_3256_);
v___x_3274_ = l_Lean_MessageData_ofConstName(v_declHint_3256_, v___x_3262_);
v_c_3275_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_3275_, 0, v___x_3273_);
lean_ctor_set(v_c_3275_, 1, v___x_3274_);
v___x_3276_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_3265_, v_declHint_3256_);
lean_dec_ref(v___x_3265_);
if (!lean_is_scalar(v___x_3276_))
{
lean_object* v_val_3284_; lean_object* v___x_3285_; lean_object* v_modules_3286_; lean_object* v_moduleNames_3287_; lean_object* v_mod_3288_; uint8_t v___x_3301_; 
v_val_3284_ = lean_ctor_get(v___x_3276_, 0);
lean_inc(v_val_3284_);
lean_dec_ref_known(v___x_3276_, 1);
v___x_3285_ = l_Lean_Environment_header(v_env_3261_);
lean_dec_ref(v_env_3261_);
v_modules_3286_ = lean_ctor_get(v___x_3285_, 3);
lean_inc_ref(v_modules_3286_);
v_moduleNames_3287_ = lean_ctor_get(v___x_3285_, 4);
lean_inc_ref(v_moduleNames_3287_);
lean_dec_ref(v___x_3285_);
v_mod_3288_ = lean_array_get(v___x_3259_, v_moduleNames_3287_, v_val_3284_);
lean_dec_ref(v_moduleNames_3287_);
v___x_3301_ = l_Lean_isPrivateName(v_declHint_3256_);
lean_dec(v_declHint_3256_);
if (v___x_3301_ == 0)
{
lean_object* v___x_3302_; uint8_t v___x_3303_; 
v___x_3302_ = lean_array_get_size(v_modules_3286_);
v___x_3303_ = lean_nat_dec_lt(v_val_3284_, v___x_3302_);
if (v___x_3303_ == 0)
{
lean_dec_ref(v_modules_3286_);
lean_dec(v_val_3284_);
goto v___jp_3289_;
}
else
{
lean_object* v___x_3304_; lean_object* v_toImport_3305_; uint8_t v_isExported_3306_; 
v___x_3304_ = lean_array_fget(v_modules_3286_, v_val_3284_);
lean_dec(v_val_3284_);
lean_dec_ref(v_modules_3286_);
v_toImport_3305_ = lean_ctor_get(v___x_3304_, 0);
lean_inc_ref(v_toImport_3305_);
lean_dec(v___x_3304_);
v_isExported_3306_ = lean_ctor_get_uint8(v_toImport_3305_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_3305_);
if (v_isExported_3306_ == 0)
{
goto v___jp_3289_;
}
else
{
lean_object* v___x_3307_; lean_object* v___x_3308_; lean_object* v___x_3309_; lean_object* v___x_3310_; lean_object* v___x_3311_; lean_object* v___x_3312_; lean_object* v___x_3313_; lean_object* v___x_3314_; lean_object* v___x_3315_; lean_object* v___x_3316_; lean_object* v___x_3317_; lean_object* v___x_3318_; lean_object* v___x_3319_; uint8_t v_tag_3320_; 
v___x_3307_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__17);
v___x_3308_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3308_, 0, v___x_3307_);
lean_ctor_set(v___x_3308_, 1, v_c_3275_);
v___x_3309_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__19);
v___x_3310_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3310_, 0, v___x_3308_);
lean_ctor_set(v___x_3310_, 1, v___x_3309_);
v___x_3311_ = l_Lean_MessageData_ofName(v_mod_3288_);
lean_inc_ref(v___x_3311_);
v___x_3312_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3312_, 0, v___x_3310_);
lean_ctor_set(v___x_3312_, 1, v___x_3311_);
v___x_3313_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__21);
v___x_3314_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3314_, 0, v___x_3312_);
lean_ctor_set(v___x_3314_, 1, v___x_3313_);
v___x_3315_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3315_, 0, v___x_3314_);
lean_ctor_set(v___x_3315_, 1, v___x_3311_);
v___x_3316_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__23);
v___x_3317_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3317_, 0, v___x_3315_);
lean_ctor_set(v___x_3317_, 1, v___x_3316_);
v___x_3318_ = l_Lean_MessageData_note(v___x_3317_);
v___x_3319_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3319_, 0, v_msg_3255_);
lean_ctor_set(v___x_3319_, 1, v___x_3318_);
v_tag_3320_ = 0;
struct lean_results_1 _res = {v___x_3319_, v_tag_3320_};
return _res;
}
}
}
else
{
lean_object* v___x_3321_; lean_object* v___x_3322_; lean_object* v___x_3323_; lean_object* v___x_3324_; lean_object* v___x_3325_; lean_object* v___x_3326_; lean_object* v___x_3327_; lean_object* v___x_3328_; lean_object* v___x_3329_; lean_object* v___x_3330_; uint8_t v_tag_3331_; 
lean_dec_ref(v_modules_3286_);
lean_dec(v_val_3284_);
v___x_3321_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__7);
v___x_3322_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3322_, 0, v___x_3321_);
lean_ctor_set(v___x_3322_, 1, v_c_3275_);
v___x_3323_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__25);
v___x_3324_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3324_, 0, v___x_3322_);
lean_ctor_set(v___x_3324_, 1, v___x_3323_);
v___x_3325_ = l_Lean_MessageData_ofName(v_mod_3288_);
v___x_3326_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3326_, 0, v___x_3324_);
lean_ctor_set(v___x_3326_, 1, v___x_3325_);
v___x_3327_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__27);
v___x_3328_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3328_, 0, v___x_3326_);
lean_ctor_set(v___x_3328_, 1, v___x_3327_);
v___x_3329_ = l_Lean_MessageData_note(v___x_3328_);
v___x_3330_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3330_, 0, v_msg_3255_);
lean_ctor_set(v___x_3330_, 1, v___x_3329_);
v_tag_3331_ = 0;
struct lean_results_1 _res = {v___x_3330_, v_tag_3331_};
return _res;
}
v___jp_3289_:
{
lean_object* v___x_3290_; lean_object* v___x_3291_; lean_object* v___x_3292_; lean_object* v___x_3293_; lean_object* v___x_3294_; lean_object* v___x_3295_; lean_object* v___x_3296_; lean_object* v___x_3297_; lean_object* v___x_3298_; lean_object* v___x_3299_; uint8_t v_tag_3300_; 
v___x_3290_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__11);
v___x_3291_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3291_, 0, v___x_3290_);
lean_ctor_set(v___x_3291_, 1, v_c_3275_);
v___x_3292_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__13);
v___x_3293_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3293_, 0, v___x_3291_);
lean_ctor_set(v___x_3293_, 1, v___x_3292_);
v___x_3294_ = l_Lean_MessageData_ofName(v_mod_3288_);
v___x_3295_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3295_, 0, v___x_3293_);
lean_ctor_set(v___x_3295_, 1, v___x_3294_);
v___x_3296_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__15);
v___x_3297_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3297_, 0, v___x_3295_);
lean_ctor_set(v___x_3297_, 1, v___x_3296_);
v___x_3298_ = l_Lean_MessageData_note(v___x_3297_);
v___x_3299_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3299_, 0, v_msg_3255_);
lean_ctor_set(v___x_3299_, 1, v___x_3298_);
v_tag_3300_ = 0;
struct lean_results_1 _res = {v___x_3299_, v_tag_3300_};
return _res;
}
}
else
{
lean_object* v___x_3277_; lean_object* v___x_3278_; lean_object* v___x_3279_; lean_object* v___x_3280_; lean_object* v___x_3281_; lean_object* v___x_3282_; uint8_t v_tag_3283_; 
lean_dec_ref(v_env_3261_);
lean_dec(v_declHint_3256_);
v___x_3277_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__7);
v___x_3278_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3278_, 0, v___x_3277_);
lean_ctor_set(v___x_3278_, 1, v_c_3275_);
v___x_3279_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2_spec__2_spec__4_spec__5___redArg___closed__9);
v___x_3280_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3280_, 0, v___x_3278_);
lean_ctor_set(v___x_3280_, 1, v___x_3279_);
v___x_3281_ = l_Lean_MessageData_note(v___x_3280_);
v___x_3282_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3282_, 0, v_msg_3255_);
lean_ctor_set(v___x_3282_, 1, v___x_3281_);
v_tag_3283_ = 0;
struct lean_results_1 _res = {v___x_3282_, v_tag_3283_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3332_; 
lean_dec_ref(v_env_3261_);
lean_dec(v_declHint_3256_);
v_tag_3332_ = 0;
struct lean_results_1 _res = {v_msg_3255_, v_tag_3332_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__6_spec__7___redArg___boxed(lean_object* v_msg_3333_, lean_object* v_declHint_3334_, lean_object* v___y_3335_, lean_object* v___y_3336_){
_start:
{
lean_object* v_res_3337_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__6_spec__7___redArg(v_msg_3333_, v_declHint_3334_, v___y_3335_);
v_res_3337_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3337_, 0, _res.v0);
}
lean_dec(v___y_3335_);
return v_res_3337_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__6(lean_object* v_msg_3338_, lean_object* v_declHint_3339_, lean_object* v___y_3340_, lean_object* v___y_3341_, lean_object* v___y_3342_, lean_object* v___y_3343_){
_start:
{
lean_object* v___y_3345_; uint8_t v___y_3346_; lean_object* v___x_3347_; lean_object* v___x_3348_; uint8_t v_tag_3349_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__6_spec__7___redArg(v_msg_3338_, v_declHint_3339_, v___y_3343_);
v___y_3345_ = _res.v0;
v___y_3346_ = _res.v1;
}
v___x_3347_ = l_Lean_unknownIdentifierMessageTag;
v___x_3348_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_3348_, 0, v___x_3347_);
lean_ctor_set(v___x_3348_, 1, v___y_3345_);
v_tag_3349_ = 0;
struct lean_results_1 _res = {v___x_3348_, v_tag_3349_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__6___boxed(lean_object* v_msg_3350_, lean_object* v_declHint_3351_, lean_object* v___y_3352_, lean_object* v___y_3353_, lean_object* v___y_3354_, lean_object* v___y_3355_, lean_object* v___y_3356_){
_start:
{
lean_object* v_res_3357_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__6(v_msg_3350_, v_declHint_3351_, v___y_3352_, v___y_3353_, v___y_3354_, v___y_3355_);
v_res_3357_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3357_, 0, _res.v0);
}
lean_dec(v___y_3355_);
lean_dec_ref(v___y_3354_);
lean_dec(v___y_3353_);
lean_dec_ref(v___y_3352_);
return v_res_3357_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__7_spec__9___redArg(lean_object* v_msg_3358_, lean_object* v___y_3359_, lean_object* v___y_3360_, lean_object* v___y_3361_, lean_object* v___y_3362_){
_start:
{
lean_object* v_ref_3364_; lean_object* v___y_3365_; uint8_t v___y_3366_; lean_object* v___x_3367_; uint8_t v_tag_3368_; 
v_ref_3364_ = lean_ctor_get(v___y_3361_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__0(v_msg_3358_, v___y_3359_, v___y_3360_, v___y_3361_, v___y_3362_);
v___y_3365_ = _res.v0;
v___y_3366_ = _res.v1;
}
lean_inc(v_ref_3364_);
v___x_3367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3367_, 0, v_ref_3364_);
lean_ctor_set(v___x_3367_, 1, v___y_3365_);
v_tag_3368_ = 1;
struct lean_results_1 _res = {v___x_3367_, v_tag_3368_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__7_spec__9___redArg___boxed(lean_object* v_msg_3369_, lean_object* v___y_3370_, lean_object* v___y_3371_, lean_object* v___y_3372_, lean_object* v___y_3373_, lean_object* v___y_3374_){
_start:
{
lean_object* v_res_3375_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__7_spec__9___redArg(v_msg_3369_, v___y_3370_, v___y_3371_, v___y_3372_, v___y_3373_);
v_res_3375_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3375_, 0, _res.v0);
}
lean_dec(v___y_3373_);
lean_dec_ref(v___y_3372_);
lean_dec(v___y_3371_);
lean_dec_ref(v___y_3370_);
return v_res_3375_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__7___redArg(lean_object* v_ref_3376_, lean_object* v_msg_3377_, lean_object* v___y_3378_, lean_object* v___y_3379_, lean_object* v___y_3380_, lean_object* v___y_3381_){
_start:
{
lean_object* v_toCold_3383_; lean_object* v_currRecDepth_3384_; lean_object* v_ref_3385_; uint16_t v_optionFlags_3386_; uint8_t v_suppressElabErrors_3387_; uint8_t v_checkDeprecated_3388_; uint8_t v_isRecordingDeps_3389_; lean_object* v_ref_3390_; lean_object* v___x_3391_; lean_object* v___y_3392_; uint8_t v___y_3393_; 
v_toCold_3383_ = lean_ctor_get(v___y_3380_, 0);
v_currRecDepth_3384_ = lean_ctor_get(v___y_3380_, 1);
v_ref_3385_ = lean_ctor_get(v___y_3380_, 2);
v_optionFlags_3386_ = lean_ctor_get_uint16(v___y_3380_, sizeof(void*)*3);
v_suppressElabErrors_3387_ = lean_ctor_get_uint8(v___y_3380_, sizeof(void*)*3 + 2);
v_checkDeprecated_3388_ = lean_ctor_get_uint8(v___y_3380_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3389_ = lean_ctor_get_uint8(v___y_3380_, sizeof(void*)*3 + 4);
v_ref_3390_ = l_Lean_replaceRef(v_ref_3376_, v_ref_3385_);
lean_inc(v_currRecDepth_3384_);
lean_inc_ref(v_toCold_3383_);
v___x_3391_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3391_, 0, v_toCold_3383_);
lean_ctor_set(v___x_3391_, 1, v_currRecDepth_3384_);
lean_ctor_set(v___x_3391_, 2, v_ref_3390_);
lean_ctor_set_uint16(v___x_3391_, sizeof(void*)*3, v_optionFlags_3386_);
lean_ctor_set_uint8(v___x_3391_, sizeof(void*)*3 + 2, v_suppressElabErrors_3387_);
lean_ctor_set_uint8(v___x_3391_, sizeof(void*)*3 + 3, v_checkDeprecated_3388_);
lean_ctor_set_uint8(v___x_3391_, sizeof(void*)*3 + 4, v_isRecordingDeps_3389_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__7_spec__9___redArg(v_msg_3377_, v___y_3378_, v___y_3379_, v___x_3391_, v___y_3381_);
v___y_3392_ = _res.v0;
v___y_3393_ = _res.v1;
}
lean_dec_ref_known(v___x_3391_, 3);
struct lean_results_1 _res = {v___y_3392_, v___y_3393_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__7___redArg___boxed(lean_object* v_ref_3394_, lean_object* v_msg_3395_, lean_object* v___y_3396_, lean_object* v___y_3397_, lean_object* v___y_3398_, lean_object* v___y_3399_, lean_object* v___y_3400_){
_start:
{
lean_object* v_res_3401_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__7___redArg(v_ref_3394_, v_msg_3395_, v___y_3396_, v___y_3397_, v___y_3398_, v___y_3399_);
v_res_3401_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3401_, 0, _res.v0);
}
lean_dec(v___y_3399_);
lean_dec_ref(v___y_3398_);
lean_dec(v___y_3397_);
lean_dec_ref(v___y_3396_);
lean_dec(v_ref_3394_);
return v_res_3401_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5___redArg(lean_object* v_ref_3402_, lean_object* v_msg_3403_, lean_object* v_declHint_3404_, lean_object* v___y_3405_, lean_object* v___y_3406_, lean_object* v___y_3407_, lean_object* v___y_3408_){
_start:
{
lean_object* v___y_3410_; uint8_t v___y_3411_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__6(v_msg_3403_, v_declHint_3404_, v___y_3405_, v___y_3406_, v___y_3407_, v___y_3408_);
v___y_3410_ = _res.v0;
v___y_3411_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__7___redArg(v_ref_3402_, v___y_3410_, v___y_3405_, v___y_3406_, v___y_3407_, v___y_3408_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5___redArg___boxed(lean_object* v_ref_3414_, lean_object* v_msg_3415_, lean_object* v_declHint_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_, lean_object* v___y_3419_, lean_object* v___y_3420_, lean_object* v___y_3421_){
_start:
{
lean_object* v_res_3422_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5___redArg(v_ref_3414_, v_msg_3415_, v_declHint_3416_, v___y_3417_, v___y_3418_, v___y_3419_, v___y_3420_);
v_res_3422_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3422_, 0, _res.v0);
}
lean_dec(v___y_3420_);
lean_dec_ref(v___y_3419_);
lean_dec(v___y_3418_);
lean_dec_ref(v___y_3417_);
lean_dec(v_ref_3414_);
return v_res_3422_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3___redArg(lean_object* v_ref_3423_, lean_object* v_constName_3424_, lean_object* v___y_3425_, lean_object* v___y_3426_, lean_object* v___y_3427_, lean_object* v___y_3428_){
_start:
{
lean_object* v___x_3430_; uint8_t v___x_3431_; lean_object* v___x_3432_; lean_object* v___x_3433_; lean_object* v___x_3434_; lean_object* v___x_3435_; 
v___x_3430_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg___closed__1);
v___x_3431_ = 0;
lean_inc(v_constName_3424_);
v___x_3432_ = l_Lean_MessageData_ofConstName(v_constName_3424_, v___x_3431_);
v___x_3433_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3433_, 0, v___x_3430_);
lean_ctor_set(v___x_3433_, 1, v___x_3432_);
v___x_3434_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg___closed__3);
v___x_3435_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3435_, 0, v___x_3433_);
lean_ctor_set(v___x_3435_, 1, v___x_3434_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5___redArg(v_ref_3423_, v___x_3435_, v_constName_3424_, v___y_3425_, v___y_3426_, v___y_3427_, v___y_3428_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3___redArg___boxed(lean_object* v_ref_3438_, lean_object* v_constName_3439_, lean_object* v___y_3440_, lean_object* v___y_3441_, lean_object* v___y_3442_, lean_object* v___y_3443_, lean_object* v___y_3444_){
_start:
{
lean_object* v_res_3445_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3___redArg(v_ref_3438_, v_constName_3439_, v___y_3440_, v___y_3441_, v___y_3442_, v___y_3443_);
v_res_3445_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3445_, 0, _res.v0);
}
lean_dec(v___y_3443_);
lean_dec_ref(v___y_3442_);
lean_dec(v___y_3441_);
lean_dec_ref(v___y_3440_);
lean_dec(v_ref_3438_);
return v_res_3445_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2___redArg(lean_object* v_constName_3446_, lean_object* v___y_3447_, lean_object* v___y_3448_, lean_object* v___y_3449_, lean_object* v___y_3450_){
_start:
{
lean_object* v_ref_3452_; 
v_ref_3452_ = lean_ctor_get(v___y_3449_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3___redArg(v_ref_3452_, v_constName_3446_, v___y_3447_, v___y_3448_, v___y_3449_, v___y_3450_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2___redArg___boxed(lean_object* v_constName_3455_, lean_object* v___y_3456_, lean_object* v___y_3457_, lean_object* v___y_3458_, lean_object* v___y_3459_, lean_object* v___y_3460_){
_start:
{
lean_object* v_res_3461_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2___redArg(v_constName_3455_, v___y_3456_, v___y_3457_, v___y_3458_, v___y_3459_);
v_res_3461_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3461_, 0, _res.v0);
}
lean_dec(v___y_3459_);
lean_dec_ref(v___y_3458_);
lean_dec(v___y_3457_);
lean_dec_ref(v___y_3456_);
return v_res_3461_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1(lean_object* v_constName_3462_, lean_object* v___y_3463_, lean_object* v___y_3464_, lean_object* v___y_3465_, lean_object* v___y_3466_){
_start:
{
lean_object* v___x_3468_; lean_object* v_env_3469_; uint8_t v___x_3470_; lean_object* v___x_3471_; 
v___x_3468_ = lean_st_ref_get(v___y_3466_);
v_env_3469_ = lean_ctor_get(v___x_3468_, 0);
lean_inc_ref(v_env_3469_);
lean_dec(v___x_3468_);
v___x_3470_ = 0;
v___x_3471_ = l_Lean_Environment_find_x3f(v_env_3469_, v_constName_3462_, v___x_3470_);
lean_dec_ref(v_env_3469_);
if (!lean_is_scalar(v___x_3471_))
{
lean_object* v_val_3474_; uint8_t v_tag_3475_; 
lean_dec(v_constName_3462_);
v_val_3474_ = lean_ctor_get(v___x_3471_, 0);
lean_inc(v_val_3474_);
lean_dec_ref_known(v___x_3471_, 1);
v_tag_3475_ = 0;
struct lean_results_1 _res = {v_val_3474_, v_tag_3475_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2___redArg(v_constName_3462_, v___y_3463_, v___y_3464_, v___y_3465_, v___y_3466_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1___boxed(lean_object* v_constName_3476_, lean_object* v___y_3477_, lean_object* v___y_3478_, lean_object* v___y_3479_, lean_object* v___y_3480_, lean_object* v___y_3481_){
_start:
{
lean_object* v_res_3482_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1(v_constName_3476_, v___y_3477_, v___y_3478_, v___y_3479_, v___y_3480_);
v_res_3482_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3482_, 0, _res.v0);
}
lean_dec(v___y_3480_);
lean_dec_ref(v___y_3479_);
lean_dec(v___y_3478_);
lean_dec_ref(v___y_3477_);
return v_res_3482_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__2___redArg(lean_object* v_declName_3486_, uint8_t v_lhs_3487_, lean_object* v___x_3488_, lean_object* v_as_x27_3489_, lean_object* v_b_3490_, lean_object* v___y_3491_, lean_object* v___y_3492_, lean_object* v___y_3493_, lean_object* v___y_3494_){
_start:
{
if (!lean_is_scalar(v_as_x27_3489_))
{
lean_object* v_head_3497_; lean_object* v_tail_3498_; lean_object* v_fst_3499_; lean_object* v___x_3500_; lean_object* v___x_3501_; lean_object* v___x_3502_; uint8_t v___x_3503_; lean_object* v___y_3504_; uint8_t v___y_3505_; 
lean_dec_ref(v_b_3490_);
v_head_3497_ = lean_ctor_get(v_as_x27_3489_, 0);
v_tail_3498_ = lean_ctor_get(v_as_x27_3489_, 1);
v_fst_3499_ = lean_ctor_get(v_head_3497_, 0);
v___x_3500_ = lean_box(0);
v___x_3501_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__2___redArg___closed__0));
v___x_3502_ = lean_unsigned_to_nat(1u);
v___x_3503_ = lean_nat_dec_le(v___x_3488_, v___x_3502_);
lean_inc(v_fst_3499_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1(v_fst_3499_, v___y_3491_, v___y_3492_, v___y_3493_, v___y_3494_);
v___y_3504_ = _res.v0;
v___y_3505_ = _res.v1;
}
if (v___y_3505_ == 0)
{
lean_object* v___x_3506_; lean_object* v___x_3507_; 
v___x_3506_ = l_Lean_ConstantInfo_type(v___y_3504_);
lean_dec(v___y_3504_);
v___x_3507_ = l_Lean_Expr_getForallBody(v___x_3506_);
lean_dec_ref(v___x_3506_);
if (lean_ptr_tag(v___x_3507_) == 5)
{
lean_object* v_fn_3508_; 
v_fn_3508_ = lean_ctor_get(v___x_3507_, 0);
lean_inc_ref(v_fn_3508_);
lean_dec_ref_known(v___x_3507_, 2);
if (lean_ptr_tag(v_fn_3508_) == 5)
{
lean_object* v_fn_3509_; 
v_fn_3509_ = lean_ctor_get(v_fn_3508_, 0);
lean_inc_ref(v_fn_3509_);
if (lean_ptr_tag(v_fn_3509_) == 5)
{
lean_object* v_arg_3510_; lean_object* v_arg_3511_; uint8_t v___y_3513_; uint8_t v___y_3522_; 
v_arg_3510_ = lean_ctor_get(v_fn_3508_, 1);
lean_inc_ref(v_arg_3510_);
lean_dec_ref_known(v_fn_3508_, 2);
v_arg_3511_ = lean_ctor_get(v_fn_3509_, 1);
lean_inc_ref(v_arg_3511_);
lean_dec_ref_known(v_fn_3509_, 2);
if (v_lhs_3487_ == 0)
{
lean_dec_ref(v_arg_3510_);
v___y_3522_ = v___x_3503_;
goto v___jp_3521_;
}
else
{
uint8_t v___x_3526_; 
v___x_3526_ = l_Lean_Expr_isAppOf(v_arg_3510_, v_declName_3486_);
lean_dec_ref(v_arg_3510_);
if (v___x_3526_ == 0)
{
v___y_3522_ = v___x_3526_;
goto v___jp_3521_;
}
else
{
lean_object* v___x_3527_; lean_object* v___x_3528_; lean_object* v___x_3529_; uint8_t v_tag_3530_; 
lean_dec_ref(v_arg_3511_);
v___x_3527_ = lean_box(v_lhs_3487_);
v___x_3528_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3528_, 0, v___x_3527_);
v___x_3529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3529_, 0, v___x_3528_);
lean_ctor_set(v___x_3529_, 1, v___x_3500_);
v_tag_3530_ = 0;
struct lean_results_1 _res = {v___x_3529_, v_tag_3530_};
return _res;
}
}
v___jp_3512_:
{
uint8_t v___x_3514_; 
v___x_3514_ = l_Lean_Expr_isAppOf(v_arg_3511_, v_declName_3486_);
lean_dec_ref(v_arg_3511_);
if (v___x_3514_ == 0)
{
v_as_x27_3489_ = v_tail_3498_;
v_b_3490_ = v___x_3501_;
goto _start;
}
else
{
lean_object* v___x_3517_; lean_object* v___x_3518_; lean_object* v___x_3519_; uint8_t v_tag_3520_; 
v___x_3517_ = lean_box(v___y_3513_);
v___x_3518_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3518_, 0, v___x_3517_);
v___x_3519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3519_, 0, v___x_3518_);
lean_ctor_set(v___x_3519_, 1, v___x_3500_);
v_tag_3520_ = 0;
struct lean_results_1 _res = {v___x_3519_, v_tag_3520_};
return _res;
}
}
v___jp_3521_:
{
uint8_t v___x_3523_; 
v___x_3523_ = 1;
if (v_lhs_3487_ == 0)
{
v___y_3513_ = v___x_3523_;
goto v___jp_3512_;
}
else
{
if (v___y_3522_ == 0)
{
lean_dec_ref(v_arg_3511_);
v_as_x27_3489_ = v_tail_3498_;
v_b_3490_ = v___x_3501_;
goto _start;
}
else
{
v___y_3513_ = v___x_3523_;
goto v___jp_3512_;
}
}
}
}
else
{
lean_dec_ref_known(v_fn_3508_, 2);
lean_dec_ref(v_fn_3509_);
v_as_x27_3489_ = v_tail_3498_;
v_b_3490_ = v___x_3501_;
goto _start;
}
}
else
{
lean_dec_ref(v_fn_3508_);
v_as_x27_3489_ = v_tail_3498_;
v_b_3490_ = v___x_3501_;
goto _start;
}
}
else
{
lean_dec_ref(v___x_3507_);
v_as_x27_3489_ = v_tail_3498_;
v_b_3490_ = v___x_3501_;
goto _start;
}
}
else
{
uint8_t v_tag_3537_; 
v_tag_3537_ = 1;
struct lean_results_1 _res = {v___y_3504_, v_tag_3537_};
return _res;
}
}
else
{
uint8_t v_tag_3496_; 
v_tag_3496_ = 0;
struct lean_results_1 _res = {v_b_3490_, v_tag_3496_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__2___redArg___boxed(lean_object* v_declName_3538_, lean_object* v_lhs_3539_, lean_object* v___x_3540_, lean_object* v_as_x27_3541_, lean_object* v_b_3542_, lean_object* v___y_3543_, lean_object* v___y_3544_, lean_object* v___y_3545_, lean_object* v___y_3546_, lean_object* v___y_3547_){
_start:
{
uint8_t v_lhs_boxed_3548_; lean_object* v_res_3549_; 
v_lhs_boxed_3548_ = lean_unbox(v_lhs_3539_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__2___redArg(v_declName_3538_, v_lhs_boxed_3548_, v___x_3540_, v_as_x27_3541_, v_b_3542_, v___y_3543_, v___y_3544_, v___y_3545_, v___y_3546_);
v_res_3549_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3549_, 0, _res.v0);
}
lean_dec(v___y_3546_);
lean_dec_ref(v___y_3545_);
lean_dec(v___y_3544_);
lean_dec_ref(v___y_3543_);
lean_dec(v_as_x27_3541_);
lean_dec(v___x_3540_);
lean_dec(v_declName_3538_);
return v_res_3549_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances(lean_object* v_f_3550_, lean_object* v_maxType_3551_, uint8_t v_lhs_3552_, lean_object* v_a_3553_, lean_object* v_a_3554_, lean_object* v_a_3555_, lean_object* v_a_3556_){
_start:
{
if (lean_ptr_tag(v_f_3550_) == 4)
{
lean_object* v_declName_3558_; lean_object* v___x_3559_; 
v_declName_3558_ = lean_ctor_get(v_f_3550_, 0);
v___x_3559_ = l_Lean_Expr_getAppFn(v_maxType_3551_);
if (lean_ptr_tag(v___x_3559_) == 4)
{
lean_object* v_declName_3560_; lean_object* v_className_3561_; lean_object* v___y_3562_; uint8_t v___y_3563_; lean_object* v___x_3564_; lean_object* v___x_3565_; uint8_t v___x_3566_; 
v_declName_3560_ = lean_ctor_get(v___x_3559_, 0);
lean_inc(v_declName_3560_);
lean_dec_ref_known(v___x_3559_, 2);
v_className_3561_ = l_Lean_Name_getPrefix(v_declName_3558_);
{
struct lean_results_1 _res = l_Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0___redArg(v_className_3561_, v_a_3556_);
v___y_3562_ = _res.v0;
v___y_3563_ = _res.v1;
}
lean_dec(v_className_3561_);
v___x_3564_ = l_List_lengthTR___redArg(v___y_3562_);
v___x_3565_ = lean_unsigned_to_nat(1u);
v___x_3566_ = lean_nat_dec_le(v___x_3564_, v___x_3565_);
if (v___x_3566_ == 0)
{
lean_object* v___x_3567_; lean_object* v___y_3568_; uint8_t v___y_3569_; 
v___x_3567_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__2___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__2___redArg(v_declName_3560_, v_lhs_3552_, v___x_3564_, v___y_3562_, v___x_3567_, v_a_3553_, v_a_3554_, v_a_3555_, v_a_3556_);
v___y_3568_ = _res.v0;
v___y_3569_ = _res.v1;
}
lean_dec(v___y_3562_);
lean_dec(v___x_3564_);
lean_dec(v_declName_3560_);
if (v___y_3569_ == 0)
{
lean_object* v_fst_3570_; 
v_fst_3570_ = lean_ctor_get(v___y_3568_, 0);
lean_inc(v_fst_3570_);
lean_dec(v___y_3568_);
if (!lean_is_scalar(v_fst_3570_))
{
lean_object* v_val_3573_; uint8_t v_tag_3574_; 
v_val_3573_ = lean_ctor_get(v_fst_3570_, 0);
lean_inc(v_val_3573_);
lean_dec_ref_known(v_fst_3570_, 1);
v_tag_3574_ = 0;
struct lean_results_1 _res = {v_val_3573_, v_tag_3574_};
return _res;
}
else
{
uint8_t v_tag_3571_; lean_object* v___x_3572_; 
v_tag_3571_ = 0;
v___x_3572_ = lean_box(v___x_3566_);
struct lean_results_1 _res = {v___x_3572_, v_tag_3571_};
return _res;
}
}
else
{
uint8_t v_tag_3575_; 
v_tag_3575_ = 1;
struct lean_results_1 _res = {v___y_3568_, v_tag_3575_};
return _res;
}
}
else
{
uint8_t v___x_3576_; uint8_t v_tag_3577_; lean_object* v___x_3578_; 
lean_dec(v___x_3564_);
lean_dec(v___y_3562_);
lean_dec(v_declName_3560_);
v___x_3576_ = 0;
v_tag_3577_ = 0;
v___x_3578_ = lean_box(v___x_3576_);
struct lean_results_1 _res = {v___x_3578_, v_tag_3577_};
return _res;
}
}
else
{
uint8_t v___x_3579_; uint8_t v_tag_3580_; lean_object* v___x_3581_; 
lean_dec_ref(v___x_3559_);
v___x_3579_ = 0;
v_tag_3580_ = 0;
v___x_3581_ = lean_box(v___x_3579_);
struct lean_results_1 _res = {v___x_3581_, v_tag_3580_};
return _res;
}
}
else
{
uint8_t v___x_3582_; uint8_t v_tag_3583_; lean_object* v___x_3584_; 
v___x_3582_ = 0;
v_tag_3583_ = 0;
v___x_3584_ = lean_box(v___x_3582_);
struct lean_results_1 _res = {v___x_3584_, v_tag_3583_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances___boxed(lean_object* v_f_3585_, lean_object* v_maxType_3586_, lean_object* v_lhs_3587_, lean_object* v_a_3588_, lean_object* v_a_3589_, lean_object* v_a_3590_, lean_object* v_a_3591_, lean_object* v_a_3592_){
_start:
{
uint8_t v_lhs_boxed_3593_; lean_object* v_res_3594_; 
v_lhs_boxed_3593_ = lean_unbox(v_lhs_3587_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances(v_f_3585_, v_maxType_3586_, v_lhs_boxed_3593_, v_a_3588_, v_a_3589_, v_a_3590_, v_a_3591_);
v_res_3594_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3594_, 0, _res.v0);
}
lean_dec(v_a_3591_);
lean_dec_ref(v_a_3590_);
lean_dec(v_a_3589_);
lean_dec_ref(v_a_3588_);
lean_dec_ref(v_maxType_3586_);
lean_dec_ref(v_f_3585_);
return v_res_3594_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0(lean_object* v_className_3595_, lean_object* v___y_3596_, lean_object* v___y_3597_, lean_object* v___y_3598_, lean_object* v___y_3599_){
_start:
{
return l_Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0___redArg(v_className_3595_, v___y_3599_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0___boxed(lean_object* v_className_3603_, lean_object* v___y_3604_, lean_object* v___y_3605_, lean_object* v___y_3606_, lean_object* v___y_3607_, lean_object* v___y_3608_){
_start:
{
lean_object* v_res_3609_; 
{
struct lean_results_1 _res = l_Lean_Meta_getDefaultInstances___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__0(v_className_3603_, v___y_3604_, v___y_3605_, v___y_3606_, v___y_3607_);
v_res_3609_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3609_, 0, _res.v0);
}
lean_dec(v___y_3607_);
lean_dec_ref(v___y_3606_);
lean_dec(v___y_3605_);
lean_dec_ref(v___y_3604_);
lean_dec(v_className_3603_);
return v_res_3609_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__2(lean_object* v_declName_3610_, uint8_t v_lhs_3611_, lean_object* v___x_3612_, lean_object* v_as_3613_, lean_object* v_as_x27_3614_, lean_object* v_b_3615_, lean_object* v_a_3616_, lean_object* v___y_3617_, lean_object* v___y_3618_, lean_object* v___y_3619_, lean_object* v___y_3620_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__2___redArg(v_declName_3610_, v_lhs_3611_, v___x_3612_, v_as_x27_3614_, v_b_3615_, v___y_3617_, v___y_3618_, v___y_3619_, v___y_3620_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__2___boxed(lean_object* v_declName_3624_, lean_object* v_lhs_3625_, lean_object* v___x_3626_, lean_object* v_as_3627_, lean_object* v_as_x27_3628_, lean_object* v_b_3629_, lean_object* v_a_3630_, lean_object* v___y_3631_, lean_object* v___y_3632_, lean_object* v___y_3633_, lean_object* v___y_3634_, lean_object* v___y_3635_){
_start:
{
uint8_t v_lhs_boxed_3636_; lean_object* v_res_3637_; 
v_lhs_boxed_3636_ = lean_unbox(v_lhs_3625_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__2(v_declName_3624_, v_lhs_boxed_3636_, v___x_3626_, v_as_3627_, v_as_x27_3628_, v_b_3629_, v_a_3630_, v___y_3631_, v___y_3632_, v___y_3633_, v___y_3634_);
v_res_3637_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3637_, 0, _res.v0);
}
lean_dec(v___y_3634_);
lean_dec_ref(v___y_3633_);
lean_dec(v___y_3632_);
lean_dec_ref(v___y_3631_);
lean_dec(v_as_x27_3628_);
lean_dec(v_as_3627_);
lean_dec(v___x_3626_);
lean_dec(v_declName_3624_);
return v_res_3637_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2(lean_object* v_00_u03b1_3638_, lean_object* v_constName_3639_, lean_object* v___y_3640_, lean_object* v___y_3641_, lean_object* v___y_3642_, lean_object* v___y_3643_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2___redArg(v_constName_3639_, v___y_3640_, v___y_3641_, v___y_3642_, v___y_3643_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3647_, lean_object* v_constName_3648_, lean_object* v___y_3649_, lean_object* v___y_3650_, lean_object* v___y_3651_, lean_object* v___y_3652_, lean_object* v___y_3653_){
_start:
{
lean_object* v_res_3654_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2(v_00_u03b1_3647_, v_constName_3648_, v___y_3649_, v___y_3650_, v___y_3651_, v___y_3652_);
v_res_3654_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3654_, 0, _res.v0);
}
lean_dec(v___y_3652_);
lean_dec_ref(v___y_3651_);
lean_dec(v___y_3650_);
lean_dec_ref(v___y_3649_);
return v_res_3654_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3(lean_object* v_00_u03b1_3655_, lean_object* v_ref_3656_, lean_object* v_constName_3657_, lean_object* v___y_3658_, lean_object* v___y_3659_, lean_object* v___y_3660_, lean_object* v___y_3661_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3___redArg(v_ref_3656_, v_constName_3657_, v___y_3658_, v___y_3659_, v___y_3660_, v___y_3661_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3___boxed(lean_object* v_00_u03b1_3665_, lean_object* v_ref_3666_, lean_object* v_constName_3667_, lean_object* v___y_3668_, lean_object* v___y_3669_, lean_object* v___y_3670_, lean_object* v___y_3671_, lean_object* v___y_3672_){
_start:
{
lean_object* v_res_3673_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3(v_00_u03b1_3665_, v_ref_3666_, v_constName_3667_, v___y_3668_, v___y_3669_, v___y_3670_, v___y_3671_);
v_res_3673_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3673_, 0, _res.v0);
}
lean_dec(v___y_3671_);
lean_dec_ref(v___y_3670_);
lean_dec(v___y_3669_);
lean_dec_ref(v___y_3668_);
lean_dec(v_ref_3666_);
return v_res_3673_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5(lean_object* v_00_u03b1_3674_, lean_object* v_ref_3675_, lean_object* v_msg_3676_, lean_object* v_declHint_3677_, lean_object* v___y_3678_, lean_object* v___y_3679_, lean_object* v___y_3680_, lean_object* v___y_3681_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5___redArg(v_ref_3675_, v_msg_3676_, v_declHint_3677_, v___y_3678_, v___y_3679_, v___y_3680_, v___y_3681_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5___boxed(lean_object* v_00_u03b1_3685_, lean_object* v_ref_3686_, lean_object* v_msg_3687_, lean_object* v_declHint_3688_, lean_object* v___y_3689_, lean_object* v___y_3690_, lean_object* v___y_3691_, lean_object* v___y_3692_, lean_object* v___y_3693_){
_start:
{
lean_object* v_res_3694_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5(v_00_u03b1_3685_, v_ref_3686_, v_msg_3687_, v_declHint_3688_, v___y_3689_, v___y_3690_, v___y_3691_, v___y_3692_);
v_res_3694_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3694_, 0, _res.v0);
}
lean_dec(v___y_3692_);
lean_dec_ref(v___y_3691_);
lean_dec(v___y_3690_);
lean_dec_ref(v___y_3689_);
lean_dec(v_ref_3686_);
return v_res_3694_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__6_spec__7(lean_object* v_msg_3695_, lean_object* v_declHint_3696_, lean_object* v___y_3697_, lean_object* v___y_3698_, lean_object* v___y_3699_, lean_object* v___y_3700_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__6_spec__7___redArg(v_msg_3695_, v_declHint_3696_, v___y_3700_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__6_spec__7___boxed(lean_object* v_msg_3704_, lean_object* v_declHint_3705_, lean_object* v___y_3706_, lean_object* v___y_3707_, lean_object* v___y_3708_, lean_object* v___y_3709_, lean_object* v___y_3710_){
_start:
{
lean_object* v_res_3711_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__6_spec__7(v_msg_3704_, v_declHint_3705_, v___y_3706_, v___y_3707_, v___y_3708_, v___y_3709_);
v_res_3711_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3711_, 0, _res.v0);
}
lean_dec(v___y_3709_);
lean_dec_ref(v___y_3708_);
lean_dec(v___y_3707_);
lean_dec_ref(v___y_3706_);
return v_res_3711_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__7(lean_object* v_00_u03b1_3712_, lean_object* v_ref_3713_, lean_object* v_msg_3714_, lean_object* v___y_3715_, lean_object* v___y_3716_, lean_object* v___y_3717_, lean_object* v___y_3718_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__7___redArg(v_ref_3713_, v_msg_3714_, v___y_3715_, v___y_3716_, v___y_3717_, v___y_3718_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__7___boxed(lean_object* v_00_u03b1_3722_, lean_object* v_ref_3723_, lean_object* v_msg_3724_, lean_object* v___y_3725_, lean_object* v___y_3726_, lean_object* v___y_3727_, lean_object* v___y_3728_, lean_object* v___y_3729_){
_start:
{
lean_object* v_res_3730_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__7(v_00_u03b1_3722_, v_ref_3723_, v_msg_3724_, v___y_3725_, v___y_3726_, v___y_3727_, v___y_3728_);
v_res_3730_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3730_, 0, _res.v0);
}
lean_dec(v___y_3728_);
lean_dec_ref(v___y_3727_);
lean_dec(v___y_3726_);
lean_dec_ref(v___y_3725_);
lean_dec(v_ref_3723_);
return v_res_3730_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__7_spec__9(lean_object* v_00_u03b1_3731_, lean_object* v_msg_3732_, lean_object* v___y_3733_, lean_object* v___y_3734_, lean_object* v___y_3735_, lean_object* v___y_3736_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__7_spec__9___redArg(v_msg_3732_, v___y_3733_, v___y_3734_, v___y_3735_, v___y_3736_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__7_spec__9___boxed(lean_object* v_00_u03b1_3740_, lean_object* v_msg_3741_, lean_object* v___y_3742_, lean_object* v___y_3743_, lean_object* v___y_3744_, lean_object* v___y_3745_, lean_object* v___y_3746_){
_start:
{
lean_object* v_res_3747_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances_spec__1_spec__2_spec__3_spec__5_spec__7_spec__9(v_00_u03b1_3740_, v_msg_3741_, v___y_3742_, v___y_3743_, v___y_3744_, v___y_3745_);
v_res_3747_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3747_, 0, _res.v0);
}
lean_dec(v___y_3745_);
lean_dec_ref(v___y_3744_);
lean_dec(v___y_3743_);
lean_dec_ref(v___y_3742_);
return v_res_3747_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHomogeneousInstance(lean_object* v_f_3748_, lean_object* v_maxType_3749_, lean_object* v_a_3750_, lean_object* v_a_3751_, lean_object* v_a_3752_, lean_object* v_a_3753_){
_start:
{
lean_object* v_a_3756_; 
if (lean_ptr_tag(v_f_3748_) == 4)
{
lean_object* v_declName_3763_; lean_object* v_className_3764_; lean_object* v___x_3765_; lean_object* v___x_3766_; lean_object* v___x_3767_; lean_object* v___x_3768_; lean_object* v___x_3769_; lean_object* v___y_3770_; uint8_t v___y_3771_; 
v_declName_3763_ = lean_ctor_get(v_f_3748_, 0);
v_className_3764_ = l_Lean_Name_getPrefix(v_declName_3763_);
v___x_3765_ = lean_unsigned_to_nat(3u);
v___x_3766_ = lean_mk_empty_array_with_capacity(v___x_3765_);
lean_inc_ref_n(v_maxType_3749_, 2);
v___x_3767_ = lean_array_push(v___x_3766_, v_maxType_3749_);
v___x_3768_ = lean_array_push(v___x_3767_, v_maxType_3749_);
v___x_3769_ = lean_array_push(v___x_3768_, v_maxType_3749_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v_className_3764_, v___x_3769_, v_a_3750_, v_a_3751_, v_a_3752_, v_a_3753_);
v___y_3770_ = _res.v0;
v___y_3771_ = _res.v1;
}
if (v___y_3771_ == 0)
{
lean_object* v___x_3772_; lean_object* v___y_3773_; uint8_t v___y_3774_; 
v___x_3772_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_trySynthInstance(v___y_3770_, v___x_3772_, v_a_3750_, v_a_3751_, v_a_3752_, v_a_3753_);
v___y_3773_ = _res.v0;
v___y_3774_ = _res.v1;
}
if (v___y_3774_ == 0)
{
if (lean_obj_tag(v___y_3773_) == 1)
{
uint8_t v___x_3775_; uint8_t v_tag_3776_; lean_object* v___x_3777_; 
lean_dec_ref_known(v___y_3773_, 1);
v___x_3775_ = 1;
v_tag_3776_ = 0;
v___x_3777_ = lean_box(v___x_3775_);
struct lean_results_1 _res = {v___x_3777_, v_tag_3776_};
return _res;
}
else
{
uint8_t v___x_3778_; uint8_t v_tag_3779_; lean_object* v___x_3780_; 
lean_dec(v___y_3773_);
v___x_3778_ = 0;
v_tag_3779_ = 0;
v___x_3780_ = lean_box(v___x_3778_);
struct lean_results_1 _res = {v___x_3780_, v_tag_3779_};
return _res;
}
}
else
{
v_a_3756_ = v___y_3773_;
goto v___jp_3755_;
}
}
else
{
v_a_3756_ = v___y_3770_;
goto v___jp_3755_;
}
}
else
{
uint8_t v___x_3781_; uint8_t v_tag_3782_; lean_object* v___x_3783_; 
lean_dec_ref(v_maxType_3749_);
v___x_3781_ = 0;
v_tag_3782_ = 0;
v___x_3783_ = lean_box(v___x_3781_);
struct lean_results_1 _res = {v___x_3783_, v_tag_3782_};
return _res;
}
v___jp_3755_:
{
uint8_t v___x_3757_; 
v___x_3757_ = l_Lean_Exception_isInterrupt(v_a_3756_);
if (v___x_3757_ == 0)
{
uint8_t v___x_3758_; 
lean_inc_ref(v_a_3756_);
v___x_3758_ = l_Lean_Exception_isRuntime(v_a_3756_);
if (v___x_3758_ == 0)
{
uint8_t v_tag_3759_; lean_object* v___x_3760_; 
lean_dec_ref(v_a_3756_);
v_tag_3759_ = 0;
v___x_3760_ = lean_box(v___x_3758_);
struct lean_results_1 _res = {v___x_3760_, v_tag_3759_};
return _res;
}
else
{
uint8_t v_tag_3761_; 
v_tag_3761_ = 1;
struct lean_results_1 _res = {v_a_3756_, v_tag_3761_};
return _res;
}
}
else
{
uint8_t v_tag_3762_; 
v_tag_3762_ = 1;
struct lean_results_1 _res = {v_a_3756_, v_tag_3762_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHomogeneousInstance___boxed(lean_object* v_f_3784_, lean_object* v_maxType_3785_, lean_object* v_a_3786_, lean_object* v_a_3787_, lean_object* v_a_3788_, lean_object* v_a_3789_, lean_object* v_a_3790_){
_start:
{
lean_object* v_res_3791_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHomogeneousInstance(v_f_3784_, v_maxType_3785_, v_a_3786_, v_a_3787_, v_a_3788_, v_a_3789_);
v_res_3791_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3791_, 0, _res.v0);
}
lean_dec(v_a_3789_);
lean_dec_ref(v_a_3788_);
lean_dec(v_a_3787_);
lean_dec_ref(v_a_3786_);
lean_dec_ref(v_f_3784_);
return v_res_3791_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go_spec__0___redArg(lean_object* v_cls_3792_, lean_object* v_msg_3793_, lean_object* v___y_3794_, lean_object* v___y_3795_, lean_object* v___y_3796_, lean_object* v___y_3797_){
_start:
{
lean_object* v_ref_3799_; lean_object* v___y_3800_; uint8_t v___y_3801_; lean_object* v___x_3802_; lean_object* v_traceState_3803_; lean_object* v_env_3804_; lean_object* v_nextMacroScope_3805_; lean_object* v_ngen_3806_; lean_object* v_auxDeclNGen_3807_; lean_object* v_cache_3808_; lean_object* v_recordedDeps_3809_; lean_object* v_messages_3810_; lean_object* v_infoState_3811_; lean_object* v_snapshotTasks_3812_; lean_object* v___x_3814_; uint8_t v_isShared_3815_; uint8_t v_isSharedCheck_3840_; 
v_ref_3799_ = lean_ctor_get(v___y_3796_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0_spec__0(v_msg_3793_, v___y_3794_, v___y_3795_, v___y_3796_, v___y_3797_);
v___y_3800_ = _res.v0;
v___y_3801_ = _res.v1;
}
v___x_3802_ = lean_st_ref_take(v___y_3797_);
v_traceState_3803_ = lean_ctor_get(v___x_3802_, 4);
v_env_3804_ = lean_ctor_get(v___x_3802_, 0);
v_nextMacroScope_3805_ = lean_ctor_get(v___x_3802_, 1);
v_ngen_3806_ = lean_ctor_get(v___x_3802_, 2);
v_auxDeclNGen_3807_ = lean_ctor_get(v___x_3802_, 3);
v_cache_3808_ = lean_ctor_get(v___x_3802_, 5);
v_recordedDeps_3809_ = lean_ctor_get(v___x_3802_, 6);
v_messages_3810_ = lean_ctor_get(v___x_3802_, 7);
v_infoState_3811_ = lean_ctor_get(v___x_3802_, 8);
v_snapshotTasks_3812_ = lean_ctor_get(v___x_3802_, 9);
v_isSharedCheck_3840_ = !lean_is_exclusive(v___x_3802_);
if (v_isSharedCheck_3840_ == 0)
{
v___x_3814_ = v___x_3802_;
v_isShared_3815_ = v_isSharedCheck_3840_;
goto v_resetjp_3813_;
}
else
{
lean_inc(v_snapshotTasks_3812_);
lean_inc(v_infoState_3811_);
lean_inc(v_messages_3810_);
lean_inc(v_recordedDeps_3809_);
lean_inc(v_cache_3808_);
lean_inc(v_traceState_3803_);
lean_inc(v_auxDeclNGen_3807_);
lean_inc(v_ngen_3806_);
lean_inc(v_nextMacroScope_3805_);
lean_inc(v_env_3804_);
lean_dec(v___x_3802_);
v___x_3814_ = lean_box(0);
v_isShared_3815_ = v_isSharedCheck_3840_;
goto v_resetjp_3813_;
}
v_resetjp_3813_:
{
uint64_t v_tid_3816_; lean_object* v_traces_3817_; lean_object* v___x_3819_; uint8_t v_isShared_3820_; uint8_t v_isSharedCheck_3839_; 
v_tid_3816_ = lean_ctor_get_uint64(v_traceState_3803_, sizeof(void*)*1);
v_traces_3817_ = lean_ctor_get(v_traceState_3803_, 0);
v_isSharedCheck_3839_ = !lean_is_exclusive(v_traceState_3803_);
if (v_isSharedCheck_3839_ == 0)
{
v___x_3819_ = v_traceState_3803_;
v_isShared_3820_ = v_isSharedCheck_3839_;
goto v_resetjp_3818_;
}
else
{
lean_inc(v_traces_3817_);
lean_dec(v_traceState_3803_);
v___x_3819_ = lean_box(0);
v_isShared_3820_ = v_isSharedCheck_3839_;
goto v_resetjp_3818_;
}
v_resetjp_3818_:
{
lean_object* v___x_3821_; lean_object* v___x_3822_; double v___x_3823_; uint8_t v___x_3824_; lean_object* v___x_3825_; lean_object* v___x_3826_; lean_object* v___x_3827_; lean_object* v___x_3828_; lean_object* v___x_3829_; lean_object* v___x_3830_; lean_object* v___x_3832_; 
v___x_3821_ = lean_box(0);
v___x_3822_ = lean_box(0);
v___x_3823_ = lean_float_of_bits(0ULL);
v___x_3824_ = 0;
v___x_3825_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__2___redArg___closed__0));
v___x_3826_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_3826_, 0, v_cls_3792_);
lean_ctor_set(v___x_3826_, 1, v___x_3822_);
lean_ctor_set(v___x_3826_, 2, v___x_3825_);
lean_ctor_set_float(v___x_3826_, sizeof(void*)*3, v___x_3823_);
lean_ctor_set_float(v___x_3826_, sizeof(void*)*3 + 8, v___x_3823_);
lean_ctor_set_uint8(v___x_3826_, sizeof(void*)*3 + 16, v___x_3824_);
v___x_3827_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go_spec__2___redArg___closed__1));
v___x_3828_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_3828_, 0, v___x_3826_);
lean_ctor_set(v___x_3828_, 1, v___y_3800_);
lean_ctor_set(v___x_3828_, 2, v___x_3827_);
lean_inc(v_ref_3799_);
v___x_3829_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3829_, 0, v_ref_3799_);
lean_ctor_set(v___x_3829_, 1, v___x_3828_);
v___x_3830_ = l_Lean_PersistentArray_push___redArg(v_traces_3817_, v___x_3829_);
if (v_isShared_3820_ == 0)
{
lean_ctor_set(v___x_3819_, 0, v___x_3830_);
v___x_3832_ = v___x_3819_;
goto v_reusejp_3831_;
}
else
{
lean_object* v_reuseFailAlloc_3838_; 
v_reuseFailAlloc_3838_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3838_, 0, v___x_3830_);
lean_ctor_set_uint64(v_reuseFailAlloc_3838_, sizeof(void*)*1, v_tid_3816_);
v___x_3832_ = v_reuseFailAlloc_3838_;
goto v_reusejp_3831_;
}
v_reusejp_3831_:
{
lean_object* v___x_3834_; 
if (v_isShared_3815_ == 0)
{
lean_ctor_set(v___x_3814_, 4, v___x_3832_);
v___x_3834_ = v___x_3814_;
goto v_reusejp_3833_;
}
else
{
lean_object* v_reuseFailAlloc_3837_; 
v_reuseFailAlloc_3837_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3837_, 0, v_env_3804_);
lean_ctor_set(v_reuseFailAlloc_3837_, 1, v_nextMacroScope_3805_);
lean_ctor_set(v_reuseFailAlloc_3837_, 2, v_ngen_3806_);
lean_ctor_set(v_reuseFailAlloc_3837_, 3, v_auxDeclNGen_3807_);
lean_ctor_set(v_reuseFailAlloc_3837_, 4, v___x_3832_);
lean_ctor_set(v_reuseFailAlloc_3837_, 5, v_cache_3808_);
lean_ctor_set(v_reuseFailAlloc_3837_, 6, v_recordedDeps_3809_);
lean_ctor_set(v_reuseFailAlloc_3837_, 7, v_messages_3810_);
lean_ctor_set(v_reuseFailAlloc_3837_, 8, v_infoState_3811_);
lean_ctor_set(v_reuseFailAlloc_3837_, 9, v_snapshotTasks_3812_);
v___x_3834_ = v_reuseFailAlloc_3837_;
goto v_reusejp_3833_;
}
v_reusejp_3833_:
{
lean_object* v___x_3835_; uint8_t v_tag_3836_; 
v___x_3835_ = lean_st_ref_put(v___y_3797_, v___x_3834_);
v_tag_3836_ = 0;
struct lean_results_1 _res = {v___x_3821_, v_tag_3836_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go_spec__0___redArg___boxed(lean_object* v_cls_3841_, lean_object* v_msg_3842_, lean_object* v___y_3843_, lean_object* v___y_3844_, lean_object* v___y_3845_, lean_object* v___y_3846_, lean_object* v___y_3847_){
_start:
{
lean_object* v_res_3848_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go_spec__0___redArg(v_cls_3841_, v_msg_3842_, v___y_3843_, v___y_3844_, v___y_3845_, v___y_3846_);
v_res_3848_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3848_, 0, _res.v0);
}
lean_dec(v___y_3846_);
lean_dec_ref(v___y_3845_);
lean_dec(v___y_3844_);
lean_dec_ref(v___y_3843_);
return v_res_3848_;
}
}
static lean_object* _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__1(void){
_start:
{
lean_object* v___x_3850_; lean_object* v___x_3851_; 
v___x_3850_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__0));
v___x_3851_ = l_Lean_stringToMessageData(v___x_3850_);
return v___x_3851_;
}
}
static lean_object* _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__3(void){
_start:
{
lean_object* v___x_3853_; lean_object* v___x_3854_; 
v___x_3853_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__2));
v___x_3854_ = l_Lean_stringToMessageData(v___x_3853_);
return v___x_3854_;
}
}
static lean_object* _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__5(void){
_start:
{
lean_object* v___x_3856_; lean_object* v___x_3857_; 
v___x_3856_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__4));
v___x_3857_ = l_Lean_stringToMessageData(v___x_3856_);
return v___x_3857_;
}
}
static lean_object* _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__7(void){
_start:
{
lean_object* v___x_3859_; lean_object* v___x_3860_; 
v___x_3859_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__6));
v___x_3860_ = l_Lean_stringToMessageData(v___x_3859_);
return v___x_3860_;
}
}
static lean_object* _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__9(void){
_start:
{
lean_object* v___x_3862_; lean_object* v___x_3863_; 
v___x_3862_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__8));
v___x_3863_ = l_Lean_stringToMessageData(v___x_3862_);
return v___x_3863_;
}
}
static lean_object* _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__1(void){
_start:
{
lean_object* v___x_3865_; lean_object* v___x_3866_; 
v___x_3865_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__0));
v___x_3866_ = l_Lean_stringToMessageData(v___x_3865_);
return v___x_3866_;
}
}
static lean_object* _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__3(void){
_start:
{
lean_object* v___x_3868_; lean_object* v___x_3869_; 
v___x_3868_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__2));
v___x_3869_ = l_Lean_stringToMessageData(v___x_3868_);
return v___x_3869_;
}
}
static lean_object* _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__8(void){
_start:
{
lean_object* v___x_3876_; lean_object* v___x_3877_; 
v___x_3876_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__7));
v___x_3877_ = l_Lean_stringToMessageData(v___x_3876_);
return v___x_3877_;
}
}
static lean_object* _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__10(void){
_start:
{
lean_object* v___x_3879_; lean_object* v___x_3880_; 
v___x_3879_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__9));
v___x_3880_ = l_Lean_stringToMessageData(v___x_3879_);
return v___x_3880_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr(lean_object* v_tree_3883_, lean_object* v_expectedType_x3f_3884_, lean_object* v_a_3885_, lean_object* v_a_3886_, lean_object* v_a_3887_, lean_object* v_a_3888_, lean_object* v_a_3889_, lean_object* v_a_3890_){
_start:
{
lean_object* v___y_3893_; lean_object* v___y_3894_; lean_object* v___y_3895_; lean_object* v___y_3896_; lean_object* v___y_3897_; lean_object* v___y_3898_; lean_object* v___y_3905_; lean_object* v___y_3906_; lean_object* v___y_3907_; lean_object* v___y_3908_; lean_object* v___y_3909_; lean_object* v___y_3910_; lean_object* v___y_3911_; lean_object* v___y_3915_; uint8_t v___y_3916_; 
lean_inc(v_expectedType_x3f_3884_);
lean_inc_ref(v_tree_3883_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze(v_tree_3883_, v_expectedType_x3f_3884_, v_a_3885_, v_a_3886_, v_a_3887_, v_a_3888_, v_a_3889_, v_a_3890_);
v___y_3915_ = _res.v0;
v___y_3916_ = _res.v1;
}
if (v___y_3916_ == 0)
{
lean_object* v_toCold_3917_; lean_object* v_options_3918_; lean_object* v_inheritedTraceOptions_3919_; uint8_t v_hasTrace_3920_; lean_object* v___x_3921_; lean_object* v___y_3923_; lean_object* v___y_3924_; lean_object* v___y_3925_; lean_object* v___y_3926_; lean_object* v___y_3927_; lean_object* v___y_3928_; lean_object* v___y_3929_; lean_object* v___y_3943_; lean_object* v___y_3944_; lean_object* v___y_3945_; lean_object* v___y_3946_; lean_object* v___y_3947_; lean_object* v___y_3948_; lean_object* v___y_3964_; lean_object* v___y_3965_; 
v_toCold_3917_ = lean_ctor_get(v_a_3889_, 0);
v_options_3918_ = lean_ctor_get(v_toCold_3917_, 2);
v_inheritedTraceOptions_3919_ = lean_ctor_get(v_toCold_3917_, 11);
v_hasTrace_3920_ = lean_ctor_get_uint8(v_options_3918_, sizeof(void*)*1);
v___x_3921_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__0));
if (v_hasTrace_3920_ == 0)
{
v___y_3943_ = v_a_3885_;
v___y_3944_ = v_a_3886_;
v___y_3945_ = v_a_3887_;
v___y_3946_ = v_a_3888_;
v___y_3947_ = v_a_3889_;
v___y_3948_ = v_a_3890_;
goto v___jp_3942_;
}
else
{
lean_object* v___x_3970_; uint8_t v___x_3971_; 
v___x_3970_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__3, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__3_once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__3);
v___x_3971_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3919_, v_options_3918_, v___x_3970_);
if (v___x_3971_ == 0)
{
v___y_3943_ = v_a_3885_;
v___y_3944_ = v_a_3886_;
v___y_3945_ = v_a_3887_;
v___y_3946_ = v_a_3888_;
v___y_3947_ = v_a_3889_;
v___y_3948_ = v_a_3890_;
goto v___jp_3942_;
}
else
{
lean_object* v_max_x3f_3972_; uint8_t v_hasUncomparable_3973_; uint8_t v_hasUnknown_3974_; lean_object* v___y_3976_; lean_object* v___y_3977_; lean_object* v___x_3986_; lean_object* v___y_3988_; 
v_max_x3f_3972_ = lean_ctor_get(v___y_3915_, 0);
v_hasUncomparable_3973_ = lean_ctor_get_uint8(v___y_3915_, sizeof(void*)*1);
v_hasUnknown_3974_ = lean_ctor_get_uint8(v___y_3915_, sizeof(void*)*1 + 1);
v___x_3986_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__8, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__8_once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__8);
if (v_hasUncomparable_3973_ == 0)
{
lean_object* v___x_3996_; 
v___x_3996_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__11));
v___y_3988_ = v___x_3996_;
goto v___jp_3987_;
}
else
{
lean_object* v___x_3997_; 
v___x_3997_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__12));
v___y_3988_ = v___x_3997_;
goto v___jp_3987_;
}
v___jp_3975_:
{
lean_object* v___x_3978_; lean_object* v___x_3979_; lean_object* v___x_3980_; lean_object* v___x_3981_; lean_object* v___x_3982_; 
lean_inc_ref(v___y_3977_);
v___x_3978_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3978_, 0, v___y_3977_);
v___x_3979_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3979_, 0, v___x_3978_);
v___x_3980_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3980_, 0, v___y_3976_);
lean_ctor_set(v___x_3980_, 1, v___x_3979_);
v___x_3981_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__3, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__3_once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__3);
v___x_3982_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3982_, 0, v___x_3980_);
lean_ctor_set(v___x_3982_, 1, v___x_3981_);
if (!lean_is_scalar(v_max_x3f_3972_))
{
lean_object* v_val_3984_; lean_object* v___x_3985_; 
v_val_3984_ = lean_ctor_get(v_max_x3f_3972_, 0);
lean_inc(v_val_3984_);
v___x_3985_ = l_Lean_MessageData_ofExpr(v_val_3984_);
v___y_3964_ = v___x_3982_;
v___y_3965_ = v___x_3985_;
goto v___jp_3963_;
}
else
{
lean_object* v___x_3983_; 
v___x_3983_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__6));
v___y_3964_ = v___x_3982_;
v___y_3965_ = v___x_3983_;
goto v___jp_3963_;
}
}
v___jp_3987_:
{
lean_object* v___x_3989_; lean_object* v___x_3990_; lean_object* v___x_3991_; lean_object* v___x_3992_; lean_object* v___x_3993_; 
lean_inc_ref(v___y_3988_);
v___x_3989_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3989_, 0, v___y_3988_);
v___x_3990_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3990_, 0, v___x_3989_);
v___x_3991_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3991_, 0, v___x_3986_);
lean_ctor_set(v___x_3991_, 1, v___x_3990_);
v___x_3992_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__10, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__10_once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__10);
v___x_3993_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3993_, 0, v___x_3991_);
lean_ctor_set(v___x_3993_, 1, v___x_3992_);
if (v_hasUnknown_3974_ == 0)
{
lean_object* v___x_3994_; 
v___x_3994_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__11));
v___y_3976_ = v___x_3993_;
v___y_3977_ = v___x_3994_;
goto v___jp_3975_;
}
else
{
lean_object* v___x_3995_; 
v___x_3995_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__12));
v___y_3976_ = v___x_3993_;
v___y_3977_ = v___x_3995_;
goto v___jp_3975_;
}
}
}
}
v___jp_3922_:
{
lean_object* v_toCold_3930_; lean_object* v_options_3931_; uint8_t v_hasTrace_3932_; 
v_toCold_3930_ = lean_ctor_get(v___y_3928_, 0);
v_options_3931_ = lean_ctor_get(v_toCold_3930_, 2);
v_hasTrace_3932_ = lean_ctor_get_uint8(v_options_3931_, sizeof(void*)*1);
if (v_hasTrace_3932_ == 0)
{
v___y_3905_ = v___y_3923_;
v___y_3906_ = v___y_3924_;
v___y_3907_ = v___y_3925_;
v___y_3908_ = v___y_3926_;
v___y_3909_ = v___y_3927_;
v___y_3910_ = v___y_3928_;
v___y_3911_ = v___y_3929_;
goto v___jp_3904_;
}
else
{
lean_object* v_inheritedTraceOptions_3933_; lean_object* v___x_3934_; uint8_t v___x_3935_; 
v_inheritedTraceOptions_3933_ = lean_ctor_get(v_toCold_3930_, 11);
v___x_3934_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__3, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__3_once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__3);
v___x_3935_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3933_, v_options_3931_, v___x_3934_);
if (v___x_3935_ == 0)
{
v___y_3905_ = v___y_3923_;
v___y_3906_ = v___y_3924_;
v___y_3907_ = v___y_3925_;
v___y_3908_ = v___y_3926_;
v___y_3909_ = v___y_3927_;
v___y_3910_ = v___y_3928_;
v___y_3911_ = v___y_3929_;
goto v___jp_3904_;
}
else
{
lean_object* v___x_3936_; lean_object* v___x_3937_; lean_object* v___x_3938_; lean_object* v___y_3939_; uint8_t v___y_3940_; 
v___x_3936_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__1, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__1_once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__1);
lean_inc_ref(v___y_3923_);
v___x_3937_ = l_Lean_MessageData_ofExpr(v___y_3923_);
v___x_3938_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3938_, 0, v___x_3936_);
lean_ctor_set(v___x_3938_, 1, v___x_3937_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go_spec__0___redArg(v___x_3921_, v___x_3938_, v___y_3926_, v___y_3927_, v___y_3928_, v___y_3929_);
v___y_3939_ = _res.v0;
v___y_3940_ = _res.v1;
}
if (v___y_3940_ == 0)
{
lean_dec(v___y_3939_);
v___y_3905_ = v___y_3923_;
v___y_3906_ = v___y_3924_;
v___y_3907_ = v___y_3925_;
v___y_3908_ = v___y_3926_;
v___y_3909_ = v___y_3927_;
v___y_3910_ = v___y_3928_;
v___y_3911_ = v___y_3929_;
goto v___jp_3904_;
}
else
{
uint8_t v_tag_3941_; 
lean_dec_ref(v___y_3923_);
lean_dec(v_expectedType_x3f_3884_);
v_tag_3941_ = 1;
struct lean_results_1 _res = {v___y_3939_, v_tag_3941_};
return _res;
}
}
}
}
v___jp_3942_:
{
uint8_t v_hasUncomparable_3949_; 
v_hasUncomparable_3949_ = lean_ctor_get_uint8(v___y_3915_, sizeof(void*)*1);
if (v_hasUncomparable_3949_ == 0)
{
lean_object* v_max_x3f_3950_; 
v_max_x3f_3950_ = lean_ctor_get(v___y_3915_, 0);
lean_inc(v_max_x3f_3950_);
if (!lean_is_scalar(v_max_x3f_3950_))
{
uint8_t v_hasUnknown_3951_; lean_object* v_val_3952_; lean_object* v___y_3953_; uint8_t v___y_3954_; 
v_hasUnknown_3951_ = lean_ctor_get_uint8(v___y_3915_, sizeof(void*)*1 + 1);
lean_dec(v___y_3915_);
v_val_3952_ = lean_ctor_get(v_max_x3f_3950_, 0);
lean_inc_n(v_val_3952_, 2);
lean_dec_ref_known(v_max_x3f_3950_, 1);
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe(v_tree_3883_, v_val_3952_, v_hasUncomparable_3949_, v___y_3943_, v___y_3944_, v___y_3945_, v___y_3946_, v___y_3947_, v___y_3948_);
v___y_3953_ = _res.v0;
v___y_3954_ = _res.v1;
}
if (v___y_3954_ == 0)
{
lean_object* v___y_3955_; uint8_t v___y_3956_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore(v___y_3953_, v___y_3943_, v___y_3944_, v___y_3945_, v___y_3946_, v___y_3947_, v___y_3948_);
v___y_3955_ = _res.v0;
v___y_3956_ = _res.v1;
}
if (v___y_3956_ == 0)
{
if (v_hasUnknown_3951_ == 0)
{
lean_object* v___x_3957_; 
lean_inc(v___y_3955_);
v___x_3957_ = lean_infer_type(v___y_3955_, v___y_3945_, v___y_3946_, v___y_3947_, v___y_3948_);
if (lean_ptr_tag(v___x_3957_) == 0)
{
lean_object* v_a_3958_; lean_object* v___y_3959_; uint8_t v___y_3960_; 
v_a_3958_ = lean_ctor_get(v___x_3957_, 0);
lean_inc(v_a_3958_);
lean_dec_ref_known(v___x_3957_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEqGuarded(v_a_3958_, v_val_3952_, v___y_3945_, v___y_3946_, v___y_3947_, v___y_3948_);
v___y_3959_ = _res.v0;
v___y_3960_ = _res.v1;
}
if (v___y_3960_ == 0)
{
lean_dec(v___y_3959_);
v___y_3923_ = v___y_3955_;
v___y_3924_ = v___y_3943_;
v___y_3925_ = v___y_3944_;
v___y_3926_ = v___y_3945_;
v___y_3927_ = v___y_3946_;
v___y_3928_ = v___y_3947_;
v___y_3929_ = v___y_3948_;
goto v___jp_3922_;
}
else
{
uint8_t v_tag_3961_; 
lean_dec(v___y_3955_);
lean_dec(v_expectedType_x3f_3884_);
v_tag_3961_ = 1;
struct lean_results_1 _res = {v___y_3959_, v_tag_3961_};
return _res;
}
}
else
{
lean_dec(v___y_3955_);
lean_dec(v_val_3952_);
lean_dec(v_expectedType_x3f_3884_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3957_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3957_);
lean_dec_ref(v___x_3957_);
return _res;
}
}
else
{
lean_dec(v_val_3952_);
v___y_3923_ = v___y_3955_;
v___y_3924_ = v___y_3943_;
v___y_3925_ = v___y_3944_;
v___y_3926_ = v___y_3945_;
v___y_3927_ = v___y_3946_;
v___y_3928_ = v___y_3947_;
v___y_3929_ = v___y_3948_;
goto v___jp_3922_;
}
}
else
{
lean_dec(v_val_3952_);
lean_dec(v_expectedType_x3f_3884_);
struct lean_results_1 _res = {v___y_3955_, v___y_3956_};
return _res;
}
}
else
{
uint8_t v_tag_3962_; 
lean_dec(v_val_3952_);
lean_dec(v_expectedType_x3f_3884_);
v_tag_3962_ = 1;
struct lean_results_1 _res = {v___y_3953_, v_tag_3962_};
return _res;
}
}
else
{
lean_dec(v___y_3915_);
v___y_3893_ = v___y_3946_;
v___y_3894_ = v___y_3945_;
v___y_3895_ = v___y_3943_;
v___y_3896_ = v___y_3947_;
v___y_3897_ = v___y_3948_;
v___y_3898_ = v___y_3944_;
goto v___jp_3892_;
}
}
else
{
lean_dec(v___y_3915_);
v___y_3893_ = v___y_3946_;
v___y_3894_ = v___y_3945_;
v___y_3895_ = v___y_3943_;
v___y_3896_ = v___y_3947_;
v___y_3897_ = v___y_3948_;
v___y_3898_ = v___y_3944_;
goto v___jp_3892_;
}
}
v___jp_3963_:
{
lean_object* v___x_3966_; lean_object* v___y_3967_; uint8_t v___y_3968_; 
v___x_3966_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3966_, 0, v___y_3964_);
lean_ctor_set(v___x_3966_, 1, v___y_3965_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go_spec__0___redArg(v___x_3921_, v___x_3966_, v_a_3887_, v_a_3888_, v_a_3889_, v_a_3890_);
v___y_3967_ = _res.v0;
v___y_3968_ = _res.v1;
}
if (v___y_3968_ == 0)
{
lean_dec(v___y_3967_);
v___y_3943_ = v_a_3885_;
v___y_3944_ = v_a_3886_;
v___y_3945_ = v_a_3887_;
v___y_3946_ = v_a_3888_;
v___y_3947_ = v_a_3889_;
v___y_3948_ = v_a_3890_;
goto v___jp_3942_;
}
else
{
uint8_t v_tag_3969_; 
lean_dec(v___y_3915_);
lean_dec(v_expectedType_x3f_3884_);
lean_dec_ref(v_tree_3883_);
v_tag_3969_ = 1;
struct lean_results_1 _res = {v___y_3967_, v_tag_3969_};
return _res;
}
}
}
else
{
uint8_t v_tag_3998_; 
lean_dec(v_expectedType_x3f_3884_);
lean_dec_ref(v_tree_3883_);
v_tag_3998_ = 1;
struct lean_results_1 _res = {v___y_3915_, v_tag_3998_};
return _res;
}
v___jp_3892_:
{
lean_object* v___y_3899_; uint8_t v___y_3900_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore(v_tree_3883_, v___y_3895_, v___y_3898_, v___y_3894_, v___y_3893_, v___y_3896_, v___y_3897_);
v___y_3899_ = _res.v0;
v___y_3900_ = _res.v1;
}
if (v___y_3900_ == 0)
{
lean_object* v___x_3901_; 
v___x_3901_ = lean_box(0);
return l_Lean_Elab_Term_ensureHasType(v_expectedType_x3f_3884_, v___y_3899_, v___x_3901_, v___x_3901_, v___y_3895_, v___y_3898_, v___y_3894_, v___y_3893_, v___y_3896_, v___y_3897_);
}
else
{
lean_dec(v_expectedType_x3f_3884_);
struct lean_results_1 _res = {v___y_3899_, v___y_3900_};
return _res;
}
}
v___jp_3904_:
{
lean_object* v___x_3912_; 
v___x_3912_ = lean_box(0);
return l_Lean_Elab_Term_ensureHasType(v_expectedType_x3f_3884_, v___y_3905_, v___x_3912_, v___x_3912_, v___y_3906_, v___y_3907_, v___y_3908_, v___y_3909_, v___y_3910_, v___y_3911_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___lam__0(lean_object* v_maxType_3999_, lean_object* v_nested_4000_, lean_object* v_f_x3f_4001_, uint8_t v_lhs_4002_, uint8_t v_isPred_4003_, lean_object* v_macroName_4004_, lean_object* v_stx_4005_, lean_object* v_stx_x27_4006_, lean_object* v___y_4007_, lean_object* v___y_4008_, lean_object* v___y_4009_, lean_object* v___y_4010_, lean_object* v___y_4011_, lean_object* v___y_4012_){
_start:
{
lean_object* v___y_4014_; uint8_t v___y_4015_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go(v_maxType_3999_, v_nested_4000_, v_f_x3f_4001_, v_lhs_4002_, v_isPred_4003_, v___y_4007_, v___y_4008_, v___y_4009_, v___y_4010_, v___y_4011_, v___y_4012_);
v___y_4014_ = _res.v0;
v___y_4015_ = _res.v1;
}
if (v___y_4015_ == 0)
{
lean_object* v___x_4016_; uint8_t v_tag_4017_; 
v___x_4016_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4016_, 0, v_macroName_4004_);
lean_ctor_set(v___x_4016_, 1, v_stx_4005_);
lean_ctor_set(v___x_4016_, 2, v_stx_x27_4006_);
lean_ctor_set(v___x_4016_, 3, v___y_4014_);
v_tag_4017_ = 0;
struct lean_results_1 _res = {v___x_4016_, v_tag_4017_};
return _res;
}
else
{
lean_dec(v_stx_x27_4006_);
lean_dec(v_stx_4005_);
lean_dec(v_macroName_4004_);
struct lean_results_1 _res = {v___y_4014_, v___y_4015_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___lam__0___boxed(lean_object* v_maxType_4018_, lean_object* v_nested_4019_, lean_object* v_f_x3f_4020_, lean_object* v_lhs_4021_, lean_object* v_isPred_4022_, lean_object* v_macroName_4023_, lean_object* v_stx_4024_, lean_object* v_stx_x27_4025_, lean_object* v___y_4026_, lean_object* v___y_4027_, lean_object* v___y_4028_, lean_object* v___y_4029_, lean_object* v___y_4030_, lean_object* v___y_4031_, lean_object* v___y_4032_){
_start:
{
uint8_t v_lhs_boxed_4033_; uint8_t v_isPred_boxed_4034_; lean_object* v_res_4035_; 
v_lhs_boxed_4033_ = lean_unbox(v_lhs_4021_);
v_isPred_boxed_4034_ = lean_unbox(v_isPred_4022_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___lam__0(v_maxType_4018_, v_nested_4019_, v_f_x3f_4020_, v_lhs_boxed_4033_, v_isPred_boxed_4034_, v_macroName_4023_, v_stx_4024_, v_stx_x27_4025_, v___y_4026_, v___y_4027_, v___y_4028_, v___y_4029_, v___y_4030_, v___y_4031_);
v_res_4035_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4035_, 0, _res.v0);
}
lean_dec(v___y_4031_);
lean_dec_ref(v___y_4030_);
lean_dec(v___y_4029_);
lean_dec_ref(v___y_4028_);
lean_dec(v___y_4027_);
lean_dec_ref(v___y_4026_);
return v_res_4035_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go(lean_object* v_maxType_4036_, lean_object* v_t_4037_, lean_object* v_f_x3f_4038_, uint8_t v_lhs_4039_, uint8_t v_isPred_4040_, lean_object* v_a_4041_, lean_object* v_a_4042_, lean_object* v_a_4043_, lean_object* v_a_4044_, lean_object* v_a_4045_, lean_object* v_a_4046_){
_start:
{
switch(lean_ptr_tag(v_t_4037_))
{
case 0:
{
lean_object* v_ref_4048_; lean_object* v_infoTrees_4049_; lean_object* v_val_4050_; lean_object* v___y_4052_; lean_object* v___y_4053_; lean_object* v___y_4054_; lean_object* v___y_4055_; lean_object* v_toCold_4056_; lean_object* v_currRecDepth_4057_; lean_object* v_ref_4058_; uint16_t v_optionFlags_4059_; uint8_t v_suppressElabErrors_4060_; uint8_t v_checkDeprecated_4061_; uint8_t v_isRecordingDeps_4062_; lean_object* v___y_4063_; lean_object* v___x_4072_; 
v_ref_4048_ = lean_ctor_get(v_t_4037_, 0);
v_infoTrees_4049_ = lean_ctor_get(v_t_4037_, 1);
v_val_4050_ = lean_ctor_get(v_t_4037_, 2);
lean_inc_ref(v_val_4050_);
v___x_4072_ = lean_infer_type(v_val_4050_, v_a_4043_, v_a_4044_, v_a_4045_, v_a_4046_);
if (lean_ptr_tag(v___x_4072_) == 0)
{
lean_object* v_a_4073_; lean_object* v___y_4074_; uint8_t v___y_4075_; 
v_a_4073_ = lean_ctor_get(v___x_4072_, 0);
lean_inc(v_a_4073_);
lean_dec_ref_known(v___x_4072_, 1);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux_getListInfo_spec__1___redArg(v_a_4073_, v_a_4044_);
v___y_4074_ = _res.v0;
v___y_4075_ = _res.v1;
}
if (v___y_4075_ == 0)
{
lean_object* v_toCold_4076_; lean_object* v_options_4077_; lean_object* v_inheritedTraceOptions_4078_; uint8_t v_hasTrace_4079_; lean_object* v___x_4080_; lean_object* v___x_4081_; lean_object* v___y_4083_; lean_object* v___y_4084_; lean_object* v___y_4085_; lean_object* v___y_4086_; lean_object* v___y_4087_; lean_object* v___y_4088_; lean_object* v___y_4127_; lean_object* v___y_4128_; lean_object* v___y_4129_; lean_object* v___y_4130_; lean_object* v___y_4131_; lean_object* v___y_4132_; 
v_toCold_4076_ = lean_ctor_get(v_a_4045_, 0);
v_options_4077_ = lean_ctor_get(v_toCold_4076_, 2);
v_inheritedTraceOptions_4078_ = lean_ctor_get(v_toCold_4076_, 11);
v_hasTrace_4079_ = lean_ctor_get_uint8(v_options_4077_, sizeof(void*)*1);
v___x_4080_ = l_Lean_Expr_cleanupAnnotations(v___y_4074_);
lean_dec(v___y_4074_);
v___x_4081_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__0));
if (v_hasTrace_4079_ == 0)
{
v___y_4127_ = v_a_4041_;
v___y_4128_ = v_a_4042_;
v___y_4129_ = v_a_4043_;
v___y_4130_ = v_a_4044_;
v___y_4131_ = v_a_4045_;
v___y_4132_ = v_a_4046_;
goto v___jp_4126_;
}
else
{
lean_object* v___x_4140_; uint8_t v___x_4141_; 
v___x_4140_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__3, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__3_once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__3);
v___x_4141_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4078_, v_options_4077_, v___x_4140_);
if (v___x_4141_ == 0)
{
v___y_4127_ = v_a_4041_;
v___y_4128_ = v_a_4042_;
v___y_4129_ = v_a_4043_;
v___y_4130_ = v_a_4044_;
v___y_4131_ = v_a_4045_;
v___y_4132_ = v_a_4046_;
goto v___jp_4126_;
}
else
{
lean_object* v___x_4142_; lean_object* v___x_4143_; lean_object* v___x_4144_; lean_object* v___x_4145_; lean_object* v___x_4146_; lean_object* v___x_4147_; lean_object* v___x_4148_; lean_object* v___x_4149_; lean_object* v___x_4150_; lean_object* v___x_4151_; lean_object* v___x_4152_; lean_object* v___y_4153_; uint8_t v___y_4154_; 
v___x_4142_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__7, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__7_once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__7);
lean_inc_ref(v_val_4050_);
v___x_4143_ = l_Lean_MessageData_ofExpr(v_val_4050_);
v___x_4144_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4144_, 0, v___x_4142_);
lean_ctor_set(v___x_4144_, 1, v___x_4143_);
v___x_4145_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__3, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__3_once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__3);
v___x_4146_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4146_, 0, v___x_4144_);
lean_ctor_set(v___x_4146_, 1, v___x_4145_);
lean_inc_ref(v___x_4080_);
v___x_4147_ = l_Lean_MessageData_ofExpr(v___x_4080_);
v___x_4148_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4148_, 0, v___x_4146_);
lean_ctor_set(v___x_4148_, 1, v___x_4147_);
v___x_4149_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__9, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__9_once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__9);
v___x_4150_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4150_, 0, v___x_4148_);
lean_ctor_set(v___x_4150_, 1, v___x_4149_);
lean_inc_ref(v_maxType_4036_);
v___x_4151_ = l_Lean_MessageData_ofExpr(v_maxType_4036_);
v___x_4152_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4152_, 0, v___x_4150_);
lean_ctor_set(v___x_4152_, 1, v___x_4151_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go_spec__0___redArg(v___x_4081_, v___x_4152_, v_a_4043_, v_a_4044_, v_a_4045_, v_a_4046_);
v___y_4153_ = _res.v0;
v___y_4154_ = _res.v1;
}
if (v___y_4154_ == 0)
{
lean_dec(v___y_4153_);
v___y_4127_ = v_a_4041_;
v___y_4128_ = v_a_4042_;
v___y_4129_ = v_a_4043_;
v___y_4130_ = v_a_4044_;
v___y_4131_ = v_a_4045_;
v___y_4132_ = v_a_4046_;
goto v___jp_4126_;
}
else
{
uint8_t v_tag_4155_; 
lean_dec_ref(v___x_4080_);
lean_dec_ref_known(v_t_4037_, 3);
lean_dec(v_f_x3f_4038_);
lean_dec_ref(v_maxType_4036_);
v_tag_4155_ = 1;
struct lean_results_1 _res = {v___y_4153_, v_tag_4155_};
return _res;
}
}
}
v___jp_4082_:
{
lean_object* v___y_4089_; uint8_t v___y_4090_; 
lean_inc_ref(v___x_4080_);
lean_inc_ref(v_maxType_4036_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEqGuarded(v_maxType_4036_, v___x_4080_, v___y_4085_, v___y_4086_, v___y_4087_, v___y_4088_);
v___y_4089_ = _res.v0;
v___y_4090_ = _res.v1;
}
if (v___y_4090_ == 0)
{
uint8_t v___x_4091_; 
v___x_4091_ = lean_unbox(v___y_4089_);
lean_dec(v___y_4089_);
if (v___x_4091_ == 0)
{
lean_object* v_toCold_4092_; lean_object* v_options_4093_; uint8_t v_hasTrace_4094_; 
lean_inc_ref(v_val_4050_);
lean_inc_ref(v_infoTrees_4049_);
lean_inc(v_ref_4048_);
lean_dec_ref_known(v_t_4037_, 3);
v_toCold_4092_ = lean_ctor_get(v___y_4087_, 0);
v_options_4093_ = lean_ctor_get(v_toCold_4092_, 2);
v_hasTrace_4094_ = lean_ctor_get_uint8(v_options_4093_, sizeof(void*)*1);
if (v_hasTrace_4094_ == 0)
{
lean_object* v_currRecDepth_4095_; lean_object* v_ref_4096_; uint16_t v_optionFlags_4097_; uint8_t v_suppressElabErrors_4098_; uint8_t v_checkDeprecated_4099_; uint8_t v_isRecordingDeps_4100_; 
lean_dec_ref(v___x_4080_);
v_currRecDepth_4095_ = lean_ctor_get(v___y_4087_, 1);
v_ref_4096_ = lean_ctor_get(v___y_4087_, 2);
v_optionFlags_4097_ = lean_ctor_get_uint16(v___y_4087_, sizeof(void*)*3);
v_suppressElabErrors_4098_ = lean_ctor_get_uint8(v___y_4087_, sizeof(void*)*3 + 2);
v_checkDeprecated_4099_ = lean_ctor_get_uint8(v___y_4087_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4100_ = lean_ctor_get_uint8(v___y_4087_, sizeof(void*)*3 + 4);
v___y_4052_ = v___y_4083_;
v___y_4053_ = v___y_4084_;
v___y_4054_ = v___y_4085_;
v___y_4055_ = v___y_4086_;
v_toCold_4056_ = v_toCold_4092_;
v_currRecDepth_4057_ = v_currRecDepth_4095_;
v_ref_4058_ = v_ref_4096_;
v_optionFlags_4059_ = v_optionFlags_4097_;
v_suppressElabErrors_4060_ = v_suppressElabErrors_4098_;
v_checkDeprecated_4061_ = v_checkDeprecated_4099_;
v_isRecordingDeps_4062_ = v_isRecordingDeps_4100_;
v___y_4063_ = v___y_4088_;
goto v___jp_4051_;
}
else
{
lean_object* v_currRecDepth_4101_; lean_object* v_ref_4102_; uint16_t v_optionFlags_4103_; uint8_t v_suppressElabErrors_4104_; uint8_t v_checkDeprecated_4105_; uint8_t v_isRecordingDeps_4106_; lean_object* v_inheritedTraceOptions_4107_; lean_object* v___x_4108_; uint8_t v___x_4109_; 
v_currRecDepth_4101_ = lean_ctor_get(v___y_4087_, 1);
v_ref_4102_ = lean_ctor_get(v___y_4087_, 2);
v_optionFlags_4103_ = lean_ctor_get_uint16(v___y_4087_, sizeof(void*)*3);
v_suppressElabErrors_4104_ = lean_ctor_get_uint8(v___y_4087_, sizeof(void*)*3 + 2);
v_checkDeprecated_4105_ = lean_ctor_get_uint8(v___y_4087_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4106_ = lean_ctor_get_uint8(v___y_4087_, sizeof(void*)*3 + 4);
v_inheritedTraceOptions_4107_ = lean_ctor_get(v_toCold_4092_, 11);
v___x_4108_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__3, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__3_once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__3);
v___x_4109_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4107_, v_options_4093_, v___x_4108_);
if (v___x_4109_ == 0)
{
lean_dec_ref(v___x_4080_);
v___y_4052_ = v___y_4083_;
v___y_4053_ = v___y_4084_;
v___y_4054_ = v___y_4085_;
v___y_4055_ = v___y_4086_;
v_toCold_4056_ = v_toCold_4092_;
v_currRecDepth_4057_ = v_currRecDepth_4101_;
v_ref_4058_ = v_ref_4102_;
v_optionFlags_4059_ = v_optionFlags_4103_;
v_suppressElabErrors_4060_ = v_suppressElabErrors_4104_;
v_checkDeprecated_4061_ = v_checkDeprecated_4105_;
v_isRecordingDeps_4062_ = v_isRecordingDeps_4106_;
v___y_4063_ = v___y_4088_;
goto v___jp_4051_;
}
else
{
lean_object* v___x_4110_; lean_object* v___x_4111_; lean_object* v___x_4112_; lean_object* v___x_4113_; lean_object* v___x_4114_; lean_object* v___x_4115_; lean_object* v___x_4116_; lean_object* v___x_4117_; lean_object* v___x_4118_; lean_object* v___x_4119_; lean_object* v___x_4120_; lean_object* v___y_4121_; uint8_t v___y_4122_; 
v___x_4110_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__1, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__1_once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__1);
lean_inc_ref(v_val_4050_);
v___x_4111_ = l_Lean_MessageData_ofExpr(v_val_4050_);
v___x_4112_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4112_, 0, v___x_4110_);
lean_ctor_set(v___x_4112_, 1, v___x_4111_);
v___x_4113_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__3, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__3_once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__3);
v___x_4114_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4114_, 0, v___x_4112_);
lean_ctor_set(v___x_4114_, 1, v___x_4113_);
v___x_4115_ = l_Lean_MessageData_ofExpr(v___x_4080_);
v___x_4116_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4116_, 0, v___x_4114_);
lean_ctor_set(v___x_4116_, 1, v___x_4115_);
v___x_4117_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__5, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__5_once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___closed__5);
v___x_4118_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4118_, 0, v___x_4116_);
lean_ctor_set(v___x_4118_, 1, v___x_4117_);
lean_inc_ref(v_maxType_4036_);
v___x_4119_ = l_Lean_MessageData_ofExpr(v_maxType_4036_);
v___x_4120_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4120_, 0, v___x_4118_);
lean_ctor_set(v___x_4120_, 1, v___x_4119_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go_spec__0___redArg(v___x_4081_, v___x_4120_, v___y_4085_, v___y_4086_, v___y_4087_, v___y_4088_);
v___y_4121_ = _res.v0;
v___y_4122_ = _res.v1;
}
if (v___y_4122_ == 0)
{
lean_dec(v___y_4121_);
v___y_4052_ = v___y_4083_;
v___y_4053_ = v___y_4084_;
v___y_4054_ = v___y_4085_;
v___y_4055_ = v___y_4086_;
v_toCold_4056_ = v_toCold_4092_;
v_currRecDepth_4057_ = v_currRecDepth_4101_;
v_ref_4058_ = v_ref_4102_;
v_optionFlags_4059_ = v_optionFlags_4103_;
v_suppressElabErrors_4060_ = v_suppressElabErrors_4104_;
v_checkDeprecated_4061_ = v_checkDeprecated_4105_;
v_isRecordingDeps_4062_ = v_isRecordingDeps_4106_;
v___y_4063_ = v___y_4088_;
goto v___jp_4051_;
}
else
{
uint8_t v_tag_4123_; 
lean_dec_ref(v_val_4050_);
lean_dec_ref(v_infoTrees_4049_);
lean_dec(v_ref_4048_);
lean_dec_ref(v_maxType_4036_);
v_tag_4123_ = 1;
struct lean_results_1 _res = {v___y_4121_, v_tag_4123_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_4124_; 
lean_dec_ref(v___x_4080_);
lean_dec_ref(v_maxType_4036_);
v_tag_4124_ = 0;
struct lean_results_1 _res = {v_t_4037_, v_tag_4124_};
return _res;
}
}
else
{
uint8_t v_tag_4125_; 
lean_dec_ref(v___x_4080_);
lean_dec_ref_known(v_t_4037_, 3);
lean_dec_ref(v_maxType_4036_);
v_tag_4125_ = 1;
struct lean_results_1 _res = {v___y_4089_, v_tag_4125_};
return _res;
}
}
v___jp_4126_:
{
uint8_t v___x_4133_; 
v___x_4133_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_isUnknown(v___x_4080_);
if (v___x_4133_ == 0)
{
lean_dec(v_f_x3f_4038_);
v___y_4083_ = v___y_4127_;
v___y_4084_ = v___y_4128_;
v___y_4085_ = v___y_4129_;
v___y_4086_ = v___y_4130_;
v___y_4087_ = v___y_4131_;
v___y_4088_ = v___y_4132_;
goto v___jp_4082_;
}
else
{
if (lean_obj_tag(v_f_x3f_4038_) == 1)
{
lean_object* v_val_4134_; lean_object* v___y_4135_; uint8_t v___y_4136_; 
v_val_4134_ = lean_ctor_get(v_f_x3f_4038_, 0);
lean_inc(v_val_4134_);
lean_dec_ref_known(v_f_x3f_4038_, 1);
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHeterogeneousDefaultInstances(v_val_4134_, v_maxType_4036_, v_lhs_4039_, v___y_4129_, v___y_4130_, v___y_4131_, v___y_4132_);
v___y_4135_ = _res.v0;
v___y_4136_ = _res.v1;
}
lean_dec(v_val_4134_);
if (v___y_4136_ == 0)
{
uint8_t v___x_4137_; 
v___x_4137_ = lean_unbox(v___y_4135_);
lean_dec(v___y_4135_);
if (v___x_4137_ == 0)
{
v___y_4083_ = v___y_4127_;
v___y_4084_ = v___y_4128_;
v___y_4085_ = v___y_4129_;
v___y_4086_ = v___y_4130_;
v___y_4087_ = v___y_4131_;
v___y_4088_ = v___y_4132_;
goto v___jp_4082_;
}
else
{
uint8_t v_tag_4138_; 
lean_dec_ref(v___x_4080_);
lean_dec_ref(v_maxType_4036_);
v_tag_4138_ = 0;
struct lean_results_1 _res = {v_t_4037_, v_tag_4138_};
return _res;
}
}
else
{
uint8_t v_tag_4139_; 
lean_dec_ref(v___x_4080_);
lean_dec_ref_known(v_t_4037_, 3);
lean_dec_ref(v_maxType_4036_);
v_tag_4139_ = 1;
struct lean_results_1 _res = {v___y_4135_, v_tag_4139_};
return _res;
}
}
else
{
lean_dec(v_f_x3f_4038_);
v___y_4083_ = v___y_4127_;
v___y_4084_ = v___y_4128_;
v___y_4085_ = v___y_4129_;
v___y_4086_ = v___y_4130_;
v___y_4087_ = v___y_4131_;
v___y_4088_ = v___y_4132_;
goto v___jp_4082_;
}
}
}
}
else
{
uint8_t v_tag_4156_; 
lean_dec_ref_known(v_t_4037_, 3);
lean_dec(v_f_x3f_4038_);
lean_dec_ref(v_maxType_4036_);
v_tag_4156_ = 1;
struct lean_results_1 _res = {v___y_4074_, v_tag_4156_};
return _res;
}
}
else
{
lean_object* v_a_4157_; uint8_t v_tag_4158_; 
lean_dec_ref_known(v_t_4037_, 3);
lean_dec(v_f_x3f_4038_);
lean_dec_ref(v_maxType_4036_);
v_a_4157_ = lean_ctor_get(v___x_4072_, 0);
lean_inc(v_a_4157_);
lean_dec_ref_known(v___x_4072_, 1);
v_tag_4158_ = 1;
struct lean_results_1 _res = {v_a_4157_, v_tag_4158_};
return _res;
}
v___jp_4051_:
{
lean_object* v___x_4064_; lean_object* v_ref_4065_; lean_object* v___x_4066_; lean_object* v___y_4067_; uint8_t v___y_4068_; 
v___x_4064_ = lean_box(0);
v_ref_4065_ = l_Lean_replaceRef(v_ref_4048_, v_ref_4058_);
lean_inc(v_currRecDepth_4057_);
lean_inc_ref(v_toCold_4056_);
v___x_4066_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4066_, 0, v_toCold_4056_);
lean_ctor_set(v___x_4066_, 1, v_currRecDepth_4057_);
lean_ctor_set(v___x_4066_, 2, v_ref_4065_);
lean_ctor_set_uint16(v___x_4066_, sizeof(void*)*3, v_optionFlags_4059_);
lean_ctor_set_uint8(v___x_4066_, sizeof(void*)*3 + 2, v_suppressElabErrors_4060_);
lean_ctor_set_uint8(v___x_4066_, sizeof(void*)*3 + 3, v_checkDeprecated_4061_);
lean_ctor_set_uint8(v___x_4066_, sizeof(void*)*3 + 4, v_isRecordingDeps_4062_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_mkCoe(v_maxType_4036_, v_val_4050_, v___x_4064_, v___x_4064_, v___x_4064_, v___x_4064_, v___y_4052_, v___y_4053_, v___y_4054_, v___y_4055_, v___x_4066_, v___y_4063_);
v___y_4067_ = _res.v0;
v___y_4068_ = _res.v1;
}
lean_dec_ref_known(v___x_4066_, 3);
if (v___y_4068_ == 0)
{
lean_object* v___x_4069_; uint8_t v_tag_4070_; 
v___x_4069_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4069_, 0, v_ref_4048_);
lean_ctor_set(v___x_4069_, 1, v_infoTrees_4049_);
lean_ctor_set(v___x_4069_, 2, v___y_4067_);
v_tag_4070_ = 0;
struct lean_results_1 _res = {v___x_4069_, v_tag_4070_};
return _res;
}
else
{
uint8_t v_tag_4071_; 
lean_dec_ref(v_infoTrees_4049_);
lean_dec(v_ref_4048_);
v_tag_4071_ = 1;
struct lean_results_1 _res = {v___y_4067_, v_tag_4071_};
return _res;
}
}
}
case 1:
{
lean_object* v_ref_4159_; uint8_t v_kind_4160_; lean_object* v_f_4161_; lean_object* v_lhs_4162_; lean_object* v_rhs_4163_; lean_object* v___x_4165_; uint8_t v_isShared_4166_; uint8_t v_isSharedCheck_4221_; 
lean_dec(v_f_x3f_4038_);
v_ref_4159_ = lean_ctor_get(v_t_4037_, 0);
v_kind_4160_ = lean_ctor_get_uint8(v_t_4037_, sizeof(void*)*4);
v_f_4161_ = lean_ctor_get(v_t_4037_, 1);
v_lhs_4162_ = lean_ctor_get(v_t_4037_, 2);
v_rhs_4163_ = lean_ctor_get(v_t_4037_, 3);
v_isSharedCheck_4221_ = !lean_is_exclusive(v_t_4037_);
if (v_isSharedCheck_4221_ == 0)
{
v___x_4165_ = v_t_4037_;
v_isShared_4166_ = v_isSharedCheck_4221_;
goto v_resetjp_4164_;
}
else
{
lean_inc(v_rhs_4163_);
lean_inc(v_lhs_4162_);
lean_inc(v_f_4161_);
lean_inc(v_ref_4159_);
lean_dec(v_t_4037_);
v___x_4165_ = lean_box(0);
v_isShared_4166_ = v_isSharedCheck_4221_;
goto v_resetjp_4164_;
}
v_resetjp_4164_:
{
switch(v_kind_4160_)
{
case 2:
{
lean_object* v___x_4179_; uint8_t v___x_4180_; lean_object* v___y_4181_; uint8_t v___y_4182_; 
lean_del_object(v___x_4165_);
v___x_4179_ = lean_box(0);
v___x_4180_ = 0;
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go(v_maxType_4036_, v_rhs_4163_, v___x_4179_, v___x_4180_, v___x_4180_, v_a_4041_, v_a_4042_, v_a_4043_, v_a_4044_, v_a_4045_, v_a_4046_);
v___y_4181_ = _res.v0;
v___y_4182_ = _res.v1;
}
if (v___y_4182_ == 0)
{
lean_object* v___x_4183_; uint8_t v_tag_4184_; 
v___x_4183_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_4183_, 0, v_ref_4159_);
lean_ctor_set(v___x_4183_, 1, v_f_4161_);
lean_ctor_set(v___x_4183_, 2, v_lhs_4162_);
lean_ctor_set(v___x_4183_, 3, v___y_4181_);
lean_ctor_set_uint8(v___x_4183_, sizeof(void*)*4, v_kind_4160_);
v_tag_4184_ = 0;
struct lean_results_1 _res = {v___x_4183_, v_tag_4184_};
return _res;
}
else
{
lean_dec_ref(v_lhs_4162_);
lean_dec_ref(v_f_4161_);
lean_dec(v_ref_4159_);
struct lean_results_1 _res = {v___y_4181_, v___y_4182_};
return _res;
}
}
case 3:
{
lean_object* v___x_4185_; uint8_t v___x_4186_; lean_object* v___y_4187_; uint8_t v___y_4188_; 
lean_del_object(v___x_4165_);
v___x_4185_ = lean_box(0);
v___x_4186_ = 0;
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go(v_maxType_4036_, v_lhs_4162_, v___x_4185_, v___x_4186_, v___x_4186_, v_a_4041_, v_a_4042_, v_a_4043_, v_a_4044_, v_a_4045_, v_a_4046_);
v___y_4187_ = _res.v0;
v___y_4188_ = _res.v1;
}
if (v___y_4188_ == 0)
{
lean_object* v___x_4189_; uint8_t v_tag_4190_; 
v___x_4189_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_4189_, 0, v_ref_4159_);
lean_ctor_set(v___x_4189_, 1, v_f_4161_);
lean_ctor_set(v___x_4189_, 2, v___y_4187_);
lean_ctor_set(v___x_4189_, 3, v_rhs_4163_);
lean_ctor_set_uint8(v___x_4189_, sizeof(void*)*4, v_kind_4160_);
v_tag_4190_ = 0;
struct lean_results_1 _res = {v___x_4189_, v_tag_4190_};
return _res;
}
else
{
lean_dec_ref(v_rhs_4163_);
lean_dec_ref(v_f_4161_);
lean_dec(v_ref_4159_);
struct lean_results_1 _res = {v___y_4187_, v___y_4188_};
return _res;
}
}
default: 
{
if (v_isPred_4040_ == 0)
{
lean_object* v___y_4191_; uint8_t v___y_4192_; 
lean_inc_ref(v_maxType_4036_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_hasHomogeneousInstance(v_f_4161_, v_maxType_4036_, v_a_4043_, v_a_4044_, v_a_4045_, v_a_4046_);
v___y_4191_ = _res.v0;
v___y_4192_ = _res.v1;
}
if (v___y_4192_ == 0)
{
uint8_t v___x_4193_; 
v___x_4193_ = lean_unbox(v___y_4191_);
lean_dec(v___y_4191_);
if (v___x_4193_ == 0)
{
lean_object* v_toCold_4194_; lean_object* v_currRecDepth_4195_; lean_object* v_ref_4196_; uint16_t v_optionFlags_4197_; uint8_t v_suppressElabErrors_4198_; uint8_t v_checkDeprecated_4199_; uint8_t v_isRecordingDeps_4200_; lean_object* v___x_4201_; lean_object* v_ref_4202_; lean_object* v___x_4203_; lean_object* v___y_4204_; uint8_t v___y_4205_; 
lean_del_object(v___x_4165_);
lean_dec_ref(v_maxType_4036_);
v_toCold_4194_ = lean_ctor_get(v_a_4045_, 0);
v_currRecDepth_4195_ = lean_ctor_get(v_a_4045_, 1);
v_ref_4196_ = lean_ctor_get(v_a_4045_, 2);
v_optionFlags_4197_ = lean_ctor_get_uint16(v_a_4045_, sizeof(void*)*3);
v_suppressElabErrors_4198_ = lean_ctor_get_uint8(v_a_4045_, sizeof(void*)*3 + 2);
v_checkDeprecated_4199_ = lean_ctor_get_uint8(v_a_4045_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4200_ = lean_ctor_get_uint8(v_a_4045_, sizeof(void*)*3 + 4);
v___x_4201_ = lean_box(0);
v_ref_4202_ = l_Lean_replaceRef(v_ref_4159_, v_ref_4196_);
lean_inc(v_currRecDepth_4195_);
lean_inc_ref(v_toCold_4194_);
v___x_4203_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4203_, 0, v_toCold_4194_);
lean_ctor_set(v___x_4203_, 1, v_currRecDepth_4195_);
lean_ctor_set(v___x_4203_, 2, v_ref_4202_);
lean_ctor_set_uint16(v___x_4203_, sizeof(void*)*3, v_optionFlags_4197_);
lean_ctor_set_uint8(v___x_4203_, sizeof(void*)*3 + 2, v_suppressElabErrors_4198_);
lean_ctor_set_uint8(v___x_4203_, sizeof(void*)*3 + 3, v_checkDeprecated_4199_);
lean_ctor_set_uint8(v___x_4203_, sizeof(void*)*3 + 4, v_isRecordingDeps_4200_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr(v_lhs_4162_, v___x_4201_, v_a_4041_, v_a_4042_, v_a_4043_, v_a_4044_, v___x_4203_, v_a_4046_);
v___y_4204_ = _res.v0;
v___y_4205_ = _res.v1;
}
if (v___y_4205_ == 0)
{
lean_object* v___y_4206_; uint8_t v___y_4207_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr(v_rhs_4163_, v___x_4201_, v_a_4041_, v_a_4042_, v_a_4043_, v_a_4044_, v___x_4203_, v_a_4046_);
v___y_4206_ = _res.v0;
v___y_4207_ = _res.v1;
}
if (v___y_4207_ == 0)
{
uint8_t v___x_4208_; uint8_t v___x_4209_; lean_object* v___y_4210_; uint8_t v___y_4211_; 
v___x_4208_ = 1;
v___x_4209_ = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_instBEqBinOpKind_beq(v_kind_4160_, v___x_4208_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_mkBinOp(v___x_4209_, v_f_4161_, v___y_4204_, v___y_4206_, v_a_4041_, v_a_4042_, v_a_4043_, v_a_4044_, v___x_4203_, v_a_4046_);
v___y_4210_ = _res.v0;
v___y_4211_ = _res.v1;
}
lean_dec_ref_known(v___x_4203_, 3);
if (v___y_4211_ == 0)
{
lean_object* v___y_4212_; uint8_t v___y_4213_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processLeaf_spec__0___redArg(v_a_4046_);
v___y_4212_ = _res.v0;
v___y_4213_ = _res.v1;
}
if (v___y_4213_ == 0)
{
lean_object* v___x_4214_; uint8_t v_tag_4215_; 
v___x_4214_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4214_, 0, v_ref_4159_);
lean_ctor_set(v___x_4214_, 1, v___y_4212_);
lean_ctor_set(v___x_4214_, 2, v___y_4210_);
v_tag_4215_ = 0;
struct lean_results_1 _res = {v___x_4214_, v_tag_4215_};
return _res;
}
else
{
uint8_t v_tag_4216_; 
lean_dec(v___y_4210_);
lean_dec(v_ref_4159_);
v_tag_4216_ = 1;
struct lean_results_1 _res = {v___y_4212_, v_tag_4216_};
return _res;
}
}
else
{
uint8_t v_tag_4217_; 
lean_dec(v_ref_4159_);
v_tag_4217_ = 1;
struct lean_results_1 _res = {v___y_4210_, v_tag_4217_};
return _res;
}
}
else
{
uint8_t v_tag_4218_; 
lean_dec(v___y_4204_);
lean_dec_ref_known(v___x_4203_, 3);
lean_dec_ref(v_f_4161_);
lean_dec(v_ref_4159_);
v_tag_4218_ = 1;
struct lean_results_1 _res = {v___y_4206_, v_tag_4218_};
return _res;
}
}
else
{
uint8_t v_tag_4219_; 
lean_dec_ref_known(v___x_4203_, 3);
lean_dec_ref(v_rhs_4163_);
lean_dec_ref(v_f_4161_);
lean_dec(v_ref_4159_);
v_tag_4219_ = 1;
struct lean_results_1 _res = {v___y_4204_, v_tag_4219_};
return _res;
}
}
else
{
goto v___jp_4167_;
}
}
else
{
uint8_t v_tag_4220_; 
lean_del_object(v___x_4165_);
lean_dec_ref(v_rhs_4163_);
lean_dec_ref(v_lhs_4162_);
lean_dec_ref(v_f_4161_);
lean_dec(v_ref_4159_);
lean_dec_ref(v_maxType_4036_);
v_tag_4220_ = 1;
struct lean_results_1 _res = {v___y_4191_, v_tag_4220_};
return _res;
}
}
else
{
goto v___jp_4167_;
}
}
}
v___jp_4167_:
{
uint8_t v___x_4168_; lean_object* v___x_4169_; uint8_t v___x_4170_; lean_object* v___y_4171_; uint8_t v___y_4172_; 
v___x_4168_ = 1;
lean_inc_ref(v_f_4161_);
v___x_4169_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4169_, 0, v_f_4161_);
v___x_4170_ = 0;
lean_inc_ref(v___x_4169_);
lean_inc_ref(v_maxType_4036_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go(v_maxType_4036_, v_lhs_4162_, v___x_4169_, v___x_4168_, v___x_4170_, v_a_4041_, v_a_4042_, v_a_4043_, v_a_4044_, v_a_4045_, v_a_4046_);
v___y_4171_ = _res.v0;
v___y_4172_ = _res.v1;
}
if (v___y_4172_ == 0)
{
lean_object* v___y_4173_; uint8_t v___y_4174_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go(v_maxType_4036_, v_rhs_4163_, v___x_4169_, v___x_4170_, v___x_4170_, v_a_4041_, v_a_4042_, v_a_4043_, v_a_4044_, v_a_4045_, v_a_4046_);
v___y_4173_ = _res.v0;
v___y_4174_ = _res.v1;
}
if (v___y_4174_ == 0)
{
lean_object* v___x_4176_; 
if (v_isShared_4166_ == 0)
{
lean_ctor_set(v___x_4165_, 3, v___y_4173_);
lean_ctor_set(v___x_4165_, 2, v___y_4171_);
v___x_4176_ = v___x_4165_;
goto v_reusejp_4175_;
}
else
{
lean_object* v_reuseFailAlloc_4178_; 
v_reuseFailAlloc_4178_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_4178_, 0, v_ref_4159_);
lean_ctor_set(v_reuseFailAlloc_4178_, 1, v_f_4161_);
lean_ctor_set(v_reuseFailAlloc_4178_, 2, v___y_4171_);
lean_ctor_set(v_reuseFailAlloc_4178_, 3, v___y_4173_);
lean_ctor_set_uint8(v_reuseFailAlloc_4178_, sizeof(void*)*4, v_kind_4160_);
v___x_4176_ = v_reuseFailAlloc_4178_;
goto v_reusejp_4175_;
}
v_reusejp_4175_:
{
uint8_t v_tag_4177_; 
v_tag_4177_ = 0;
struct lean_results_1 _res = {v___x_4176_, v_tag_4177_};
return _res;
}
}
else
{
lean_dec(v___y_4171_);
lean_del_object(v___x_4165_);
lean_dec_ref(v_f_4161_);
lean_dec(v_ref_4159_);
struct lean_results_1 _res = {v___y_4173_, v___y_4174_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_4169_, 1);
lean_del_object(v___x_4165_);
lean_dec_ref(v_rhs_4163_);
lean_dec_ref(v_f_4161_);
lean_dec(v_ref_4159_);
lean_dec_ref(v_maxType_4036_);
struct lean_results_1 _res = {v___y_4171_, v___y_4172_};
return _res;
}
}
}
}
case 2:
{
lean_object* v_ref_4222_; lean_object* v_f_4223_; lean_object* v_arg_4224_; lean_object* v___x_4226_; uint8_t v_isShared_4227_; uint8_t v_isSharedCheck_4236_; 
lean_dec(v_f_x3f_4038_);
v_ref_4222_ = lean_ctor_get(v_t_4037_, 0);
v_f_4223_ = lean_ctor_get(v_t_4037_, 1);
v_arg_4224_ = lean_ctor_get(v_t_4037_, 2);
v_isSharedCheck_4236_ = !lean_is_exclusive(v_t_4037_);
if (v_isSharedCheck_4236_ == 0)
{
v___x_4226_ = v_t_4037_;
v_isShared_4227_ = v_isSharedCheck_4236_;
goto v_resetjp_4225_;
}
else
{
lean_inc(v_arg_4224_);
lean_inc(v_f_4223_);
lean_inc(v_ref_4222_);
lean_dec(v_t_4037_);
v___x_4226_ = lean_box(0);
v_isShared_4227_ = v_isSharedCheck_4236_;
goto v_resetjp_4225_;
}
v_resetjp_4225_:
{
lean_object* v___x_4228_; uint8_t v___x_4229_; lean_object* v___y_4230_; uint8_t v___y_4231_; 
v___x_4228_ = lean_box(0);
v___x_4229_ = 0;
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go(v_maxType_4036_, v_arg_4224_, v___x_4228_, v___x_4229_, v___x_4229_, v_a_4041_, v_a_4042_, v_a_4043_, v_a_4044_, v_a_4045_, v_a_4046_);
v___y_4230_ = _res.v0;
v___y_4231_ = _res.v1;
}
if (v___y_4231_ == 0)
{
lean_object* v___x_4233_; 
if (v_isShared_4227_ == 0)
{
lean_ctor_set(v___x_4226_, 2, v___y_4230_);
v___x_4233_ = v___x_4226_;
goto v_reusejp_4232_;
}
else
{
lean_object* v_reuseFailAlloc_4235_; 
v_reuseFailAlloc_4235_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4235_, 0, v_ref_4222_);
lean_ctor_set(v_reuseFailAlloc_4235_, 1, v_f_4223_);
lean_ctor_set(v_reuseFailAlloc_4235_, 2, v___y_4230_);
v___x_4233_ = v_reuseFailAlloc_4235_;
goto v_reusejp_4232_;
}
v_reusejp_4232_:
{
uint8_t v_tag_4234_; 
v_tag_4234_ = 0;
struct lean_results_1 _res = {v___x_4233_, v_tag_4234_};
return _res;
}
}
else
{
lean_del_object(v___x_4226_);
lean_dec_ref(v_f_4223_);
lean_dec(v_ref_4222_);
struct lean_results_1 _res = {v___y_4230_, v___y_4231_};
return _res;
}
}
}
case 3:
{
lean_object* v_macroName_4237_; lean_object* v_stx_4238_; lean_object* v_stx_x27_4239_; lean_object* v_nested_4240_; lean_object* v_toCold_4241_; lean_object* v_currRecDepth_4242_; lean_object* v_ref_4243_; uint16_t v_optionFlags_4244_; uint8_t v_suppressElabErrors_4245_; uint8_t v_checkDeprecated_4246_; uint8_t v_isRecordingDeps_4247_; lean_object* v___x_4248_; lean_object* v___x_4249_; lean_object* v___f_4250_; lean_object* v_ref_4251_; lean_object* v___x_4252_; lean_object* v___y_4253_; uint8_t v___y_4254_; 
v_macroName_4237_ = lean_ctor_get(v_t_4037_, 0);
lean_inc(v_macroName_4237_);
v_stx_4238_ = lean_ctor_get(v_t_4037_, 1);
lean_inc_n(v_stx_4238_, 2);
v_stx_x27_4239_ = lean_ctor_get(v_t_4037_, 2);
lean_inc_n(v_stx_x27_4239_, 2);
v_nested_4240_ = lean_ctor_get(v_t_4037_, 3);
lean_inc_ref(v_nested_4240_);
lean_dec_ref_known(v_t_4037_, 4);
v_toCold_4241_ = lean_ctor_get(v_a_4045_, 0);
v_currRecDepth_4242_ = lean_ctor_get(v_a_4045_, 1);
v_ref_4243_ = lean_ctor_get(v_a_4045_, 2);
v_optionFlags_4244_ = lean_ctor_get_uint16(v_a_4045_, sizeof(void*)*3);
v_suppressElabErrors_4245_ = lean_ctor_get_uint8(v_a_4045_, sizeof(void*)*3 + 2);
v_checkDeprecated_4246_ = lean_ctor_get_uint8(v_a_4045_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4247_ = lean_ctor_get_uint8(v_a_4045_, sizeof(void*)*3 + 4);
v___x_4248_ = lean_box(v_lhs_4039_);
v___x_4249_ = lean_box(v_isPred_4040_);
v___f_4250_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___lam__0___boxed), 15, 8);
lean_closure_set(v___f_4250_, 0, v_maxType_4036_);
lean_closure_set(v___f_4250_, 1, v_nested_4240_);
lean_closure_set(v___f_4250_, 2, v_f_x3f_4038_);
lean_closure_set(v___f_4250_, 3, v___x_4248_);
lean_closure_set(v___f_4250_, 4, v___x_4249_);
lean_closure_set(v___f_4250_, 5, v_macroName_4237_);
lean_closure_set(v___f_4250_, 6, v_stx_4238_);
lean_closure_set(v___f_4250_, 7, v_stx_x27_4239_);
v_ref_4251_ = l_Lean_replaceRef(v_stx_4238_, v_ref_4243_);
lean_inc(v_currRecDepth_4242_);
lean_inc_ref(v_toCold_4241_);
v___x_4252_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4252_, 0, v_toCold_4241_);
lean_ctor_set(v___x_4252_, 1, v_currRecDepth_4242_);
lean_ctor_set(v___x_4252_, 2, v_ref_4251_);
lean_ctor_set_uint16(v___x_4252_, sizeof(void*)*3, v_optionFlags_4244_);
lean_ctor_set_uint8(v___x_4252_, sizeof(void*)*3 + 2, v_suppressElabErrors_4245_);
lean_ctor_set_uint8(v___x_4252_, sizeof(void*)*3 + 3, v_checkDeprecated_4246_);
lean_ctor_set_uint8(v___x_4252_, sizeof(void*)*3 + 4, v_isRecordingDeps_4247_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_withPushMacroExpansionStack___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go_spec__0___redArg(v_stx_4238_, v_stx_x27_4239_, v___f_4250_, v_a_4041_, v_a_4042_, v_a_4043_, v_a_4044_, v___x_4252_, v_a_4046_);
v___y_4253_ = _res.v0;
v___y_4254_ = _res.v1;
}
lean_dec_ref_known(v___x_4252_, 3);
struct lean_results_1 _res = {v___y_4253_, v___y_4254_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe(lean_object* v_t_4255_, lean_object* v_maxType_4256_, uint8_t v_isPred_4257_, lean_object* v_a_4258_, lean_object* v_a_4259_, lean_object* v_a_4260_, lean_object* v_a_4261_, lean_object* v_a_4262_, lean_object* v_a_4263_){
_start:
{
lean_object* v___x_4265_; uint8_t v___x_4266_; 
v___x_4265_ = lean_box(0);
v___x_4266_ = 0;
return l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go(v_maxType_4256_, v_t_4255_, v___x_4265_, v___x_4266_, v_isPred_4257_, v_a_4258_, v_a_4259_, v_a_4260_, v_a_4261_, v_a_4262_, v_a_4263_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe___boxed(lean_object* v_t_4269_, lean_object* v_maxType_4270_, lean_object* v_isPred_4271_, lean_object* v_a_4272_, lean_object* v_a_4273_, lean_object* v_a_4274_, lean_object* v_a_4275_, lean_object* v_a_4276_, lean_object* v_a_4277_, lean_object* v_a_4278_){
_start:
{
uint8_t v_isPred_boxed_4279_; lean_object* v_res_4280_; 
v_isPred_boxed_4279_ = lean_unbox(v_isPred_4271_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe(v_t_4269_, v_maxType_4270_, v_isPred_boxed_4279_, v_a_4272_, v_a_4273_, v_a_4274_, v_a_4275_, v_a_4276_, v_a_4277_);
v_res_4280_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4280_, 0, _res.v0);
}
lean_dec(v_a_4277_);
lean_dec_ref(v_a_4276_);
lean_dec(v_a_4275_);
lean_dec_ref(v_a_4274_);
lean_dec(v_a_4273_);
lean_dec_ref(v_a_4272_);
return v_res_4280_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___boxed(lean_object* v_tree_4281_, lean_object* v_expectedType_x3f_4282_, lean_object* v_a_4283_, lean_object* v_a_4284_, lean_object* v_a_4285_, lean_object* v_a_4286_, lean_object* v_a_4287_, lean_object* v_a_4288_, lean_object* v_a_4289_){
_start:
{
lean_object* v_res_4290_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr(v_tree_4281_, v_expectedType_x3f_4282_, v_a_4283_, v_a_4284_, v_a_4285_, v_a_4286_, v_a_4287_, v_a_4288_);
v_res_4290_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4290_, 0, _res.v0);
}
lean_dec(v_a_4288_);
lean_dec_ref(v_a_4287_);
lean_dec(v_a_4286_);
lean_dec_ref(v_a_4285_);
lean_dec(v_a_4284_);
lean_dec_ref(v_a_4283_);
return v_res_4290_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go___boxed(lean_object* v_maxType_4291_, lean_object* v_t_4292_, lean_object* v_f_x3f_4293_, lean_object* v_lhs_4294_, lean_object* v_isPred_4295_, lean_object* v_a_4296_, lean_object* v_a_4297_, lean_object* v_a_4298_, lean_object* v_a_4299_, lean_object* v_a_4300_, lean_object* v_a_4301_, lean_object* v_a_4302_){
_start:
{
uint8_t v_lhs_boxed_4303_; uint8_t v_isPred_boxed_4304_; lean_object* v_res_4305_; 
v_lhs_boxed_4303_ = lean_unbox(v_lhs_4294_);
v_isPred_boxed_4304_ = lean_unbox(v_isPred_4295_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go(v_maxType_4291_, v_t_4292_, v_f_x3f_4293_, v_lhs_boxed_4303_, v_isPred_boxed_4304_, v_a_4296_, v_a_4297_, v_a_4298_, v_a_4299_, v_a_4300_, v_a_4301_);
v_res_4305_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4305_, 0, _res.v0);
}
lean_dec(v_a_4301_);
lean_dec_ref(v_a_4300_);
lean_dec(v_a_4299_);
lean_dec_ref(v_a_4298_);
lean_dec(v_a_4297_);
lean_dec_ref(v_a_4296_);
return v_res_4305_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr_spec__2(lean_object* v_msg_4306_){
_start:
{
lean_object* v___x_4307_; lean_object* v___x_4308_; 
v___x_4307_ = l_Lean_instInhabitedExpr;
v___x_4308_ = lean_panic_fn_borrowed(v___x_4307_, v_msg_4306_);
return v___x_4308_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go_spec__0(lean_object* v_cls_4309_, lean_object* v_msg_4310_, lean_object* v___y_4311_, lean_object* v___y_4312_, lean_object* v___y_4313_, lean_object* v___y_4314_, lean_object* v___y_4315_, lean_object* v___y_4316_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go_spec__0___redArg(v_cls_4309_, v_msg_4310_, v___y_4313_, v___y_4314_, v___y_4315_, v___y_4316_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go_spec__0___boxed(lean_object* v_cls_4320_, lean_object* v_msg_4321_, lean_object* v___y_4322_, lean_object* v___y_4323_, lean_object* v___y_4324_, lean_object* v___y_4325_, lean_object* v___y_4326_, lean_object* v___y_4327_, lean_object* v___y_4328_){
_start:
{
lean_object* v_res_4329_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go_spec__0(v_cls_4320_, v_msg_4321_, v___y_4322_, v___y_4323_, v___y_4324_, v___y_4325_, v___y_4326_, v___y_4327_);
v_res_4329_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4329_, 0, _res.v0);
}
lean_dec(v___y_4327_);
lean_dec_ref(v___y_4326_);
lean_dec(v___y_4325_);
lean_dec_ref(v___y_4324_);
lean_dec(v___y_4323_);
lean_dec_ref(v___y_4322_);
return v_res_4329_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_Op_elabOp(lean_object* v_stx_4330_, lean_object* v_expectedType_x3f_4331_, lean_object* v_a_4332_, lean_object* v_a_4333_, lean_object* v_a_4334_, lean_object* v_a_4335_, lean_object* v_a_4336_, lean_object* v_a_4337_){
_start:
{
lean_object* v___y_4339_; uint8_t v___y_4340_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree(v_stx_4330_, v_a_4332_, v_a_4333_, v_a_4334_, v_a_4335_, v_a_4336_, v_a_4337_);
v___y_4339_ = _res.v0;
v___y_4340_ = _res.v1;
}
if (v___y_4340_ == 0)
{
return l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr(v___y_4339_, v_expectedType_x3f_4331_, v_a_4332_, v_a_4333_, v_a_4334_, v_a_4335_, v_a_4336_, v_a_4337_);
}
else
{
uint8_t v_tag_4343_; 
lean_dec(v_expectedType_x3f_4331_);
v_tag_4343_ = 1;
struct lean_results_1 _res = {v___y_4339_, v_tag_4343_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_Op_elabOp___boxed(lean_object* v_stx_4344_, lean_object* v_expectedType_x3f_4345_, lean_object* v_a_4346_, lean_object* v_a_4347_, lean_object* v_a_4348_, lean_object* v_a_4349_, lean_object* v_a_4350_, lean_object* v_a_4351_, lean_object* v_a_4352_){
_start:
{
lean_object* v_res_4353_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_Op_elabOp(v_stx_4344_, v_expectedType_x3f_4345_, v_a_4346_, v_a_4347_, v_a_4348_, v_a_4349_, v_a_4350_, v_a_4351_);
v_res_4353_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4353_, 0, _res.v0);
}
lean_dec(v_a_4351_);
lean_dec_ref(v_a_4350_);
lean_dec(v_a_4349_);
lean_dec_ref(v_a_4348_);
lean_dec(v_a_4347_);
lean_dec_ref(v_a_4346_);
return v_res_4353_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_Op_elabBinOp(lean_object* v_a_4354_, lean_object* v_a_4355_, lean_object* v_a_4356_, lean_object* v_a_4357_, lean_object* v_a_4358_, lean_object* v_a_4359_, lean_object* v_a_4360_, lean_object* v_a_4361_){
_start:
{
return l_Lean_Elab_Term_Op_elabOp(v_a_4354_, v_a_4355_, v_a_4356_, v_a_4357_, v_a_4358_, v_a_4359_, v_a_4360_, v_a_4361_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_Op_elabBinOp___boxed(lean_object* v_a_4365_, lean_object* v_a_4366_, lean_object* v_a_4367_, lean_object* v_a_4368_, lean_object* v_a_4369_, lean_object* v_a_4370_, lean_object* v_a_4371_, lean_object* v_a_4372_, lean_object* v_a_4373_){
_start:
{
lean_object* v_res_4374_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_Op_elabBinOp(v_a_4365_, v_a_4366_, v_a_4367_, v_a_4368_, v_a_4369_, v_a_4370_, v_a_4371_, v_a_4372_);
v_res_4374_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4374_, 0, _res.v0);
}
lean_dec(v_a_4372_);
lean_dec_ref(v_a_4371_);
lean_dec(v_a_4370_);
lean_dec_ref(v_a_4369_);
lean_dec(v_a_4368_);
lean_dec_ref(v_a_4367_);
return v_res_4374_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1(){
_start:
{
lean_object* v___f_4384_; lean_object* v___x_4385_; lean_object* v___x_4386_; lean_object* v___x_4387_; 
v___f_4384_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_Op_elabOp___boxed), 9, 0);
v___x_4385_ = l_Lean_Elab_Term_termElabAttribute;
v___x_4386_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__1));
v___x_4387_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___closed__2));
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4385_, v___x_4386_, v___x_4387_, v___f_4384_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___boxed(lean_object* v_a_4390_){
_start:
{
lean_object* v_res_4391_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1();
v_res_4391_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4391_, 0, _res.v0);
}
return v_res_4391_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3(){
_start:
{
lean_object* v___x_4418_; lean_object* v___x_4419_; 
v___x_4418_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___closed__2));
v___x_4419_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_4418_, v___x_4419_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___boxed(lean_object* v_a_4422_){
_start:
{
lean_object* v_res_4423_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3();
v_res_4423_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4423_, 0, _res.v0);
}
return v_res_4423_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_Op_elabBinOpLazy(lean_object* v_a_4424_, lean_object* v_a_4425_, lean_object* v_a_4426_, lean_object* v_a_4427_, lean_object* v_a_4428_, lean_object* v_a_4429_, lean_object* v_a_4430_, lean_object* v_a_4431_){
_start:
{
return l_Lean_Elab_Term_Op_elabOp(v_a_4424_, v_a_4425_, v_a_4426_, v_a_4427_, v_a_4428_, v_a_4429_, v_a_4430_, v_a_4431_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_Op_elabBinOpLazy___boxed(lean_object* v_a_4435_, lean_object* v_a_4436_, lean_object* v_a_4437_, lean_object* v_a_4438_, lean_object* v_a_4439_, lean_object* v_a_4440_, lean_object* v_a_4441_, lean_object* v_a_4442_, lean_object* v_a_4443_){
_start:
{
lean_object* v_res_4444_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_Op_elabBinOpLazy(v_a_4435_, v_a_4436_, v_a_4437_, v_a_4438_, v_a_4439_, v_a_4440_, v_a_4441_, v_a_4442_);
v_res_4444_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4444_, 0, _res.v0);
}
lean_dec(v_a_4442_);
lean_dec_ref(v_a_4441_);
lean_dec(v_a_4440_);
lean_dec_ref(v_a_4439_);
lean_dec(v_a_4438_);
lean_dec_ref(v_a_4437_);
return v_res_4444_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy__1(){
_start:
{
lean_object* v___f_4453_; lean_object* v___x_4454_; lean_object* v___x_4455_; lean_object* v___x_4456_; 
v___f_4453_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_Op_elabOp___boxed), 9, 0);
v___x_4454_ = l_Lean_Elab_Term_termElabAttribute;
v___x_4455_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__3));
v___x_4456_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy__1___closed__1));
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4454_, v___x_4455_, v___x_4456_, v___f_4453_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy__1___boxed(lean_object* v_a_4459_){
_start:
{
lean_object* v_res_4460_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy__1();
v_res_4460_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4460_, 0, _res.v0);
}
return v_res_4460_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3(){
_start:
{
lean_object* v___x_4487_; lean_object* v___x_4488_; 
v___x_4487_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy__1___closed__1));
v___x_4488_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_4487_, v___x_4488_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___boxed(lean_object* v_a_4491_){
_start:
{
lean_object* v_res_4492_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3();
v_res_4492_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4492_, 0, _res.v0);
}
return v_res_4492_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_Op_elabLeftact(lean_object* v_a_4493_, lean_object* v_a_4494_, lean_object* v_a_4495_, lean_object* v_a_4496_, lean_object* v_a_4497_, lean_object* v_a_4498_, lean_object* v_a_4499_, lean_object* v_a_4500_){
_start:
{
return l_Lean_Elab_Term_Op_elabOp(v_a_4493_, v_a_4494_, v_a_4495_, v_a_4496_, v_a_4497_, v_a_4498_, v_a_4499_, v_a_4500_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_Op_elabLeftact___boxed(lean_object* v_a_4504_, lean_object* v_a_4505_, lean_object* v_a_4506_, lean_object* v_a_4507_, lean_object* v_a_4508_, lean_object* v_a_4509_, lean_object* v_a_4510_, lean_object* v_a_4511_, lean_object* v_a_4512_){
_start:
{
lean_object* v_res_4513_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_Op_elabLeftact(v_a_4504_, v_a_4505_, v_a_4506_, v_a_4507_, v_a_4508_, v_a_4509_, v_a_4510_, v_a_4511_);
v_res_4513_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4513_, 0, _res.v0);
}
lean_dec(v_a_4511_);
lean_dec_ref(v_a_4510_);
lean_dec(v_a_4509_);
lean_dec_ref(v_a_4508_);
lean_dec(v_a_4507_);
lean_dec_ref(v_a_4506_);
return v_res_4513_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact__1(){
_start:
{
lean_object* v___f_4522_; lean_object* v___x_4523_; lean_object* v___x_4524_; lean_object* v___x_4525_; 
v___f_4522_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_Op_elabOp___boxed), 9, 0);
v___x_4523_ = l_Lean_Elab_Term_termElabAttribute;
v___x_4524_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__7));
v___x_4525_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact__1___closed__1));
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4523_, v___x_4524_, v___x_4525_, v___f_4522_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact__1___boxed(lean_object* v_a_4528_){
_start:
{
lean_object* v_res_4529_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact__1();
v_res_4529_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4529_, 0, _res.v0);
}
return v_res_4529_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3(){
_start:
{
lean_object* v___x_4556_; lean_object* v___x_4557_; 
v___x_4556_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact__1___closed__1));
v___x_4557_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_4556_, v___x_4557_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___boxed(lean_object* v_a_4560_){
_start:
{
lean_object* v_res_4561_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3();
v_res_4561_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4561_, 0, _res.v0);
}
return v_res_4561_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_Op_elabRightact(lean_object* v_a_4562_, lean_object* v_a_4563_, lean_object* v_a_4564_, lean_object* v_a_4565_, lean_object* v_a_4566_, lean_object* v_a_4567_, lean_object* v_a_4568_, lean_object* v_a_4569_){
_start:
{
return l_Lean_Elab_Term_Op_elabOp(v_a_4562_, v_a_4563_, v_a_4564_, v_a_4565_, v_a_4566_, v_a_4567_, v_a_4568_, v_a_4569_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_Op_elabRightact___boxed(lean_object* v_a_4573_, lean_object* v_a_4574_, lean_object* v_a_4575_, lean_object* v_a_4576_, lean_object* v_a_4577_, lean_object* v_a_4578_, lean_object* v_a_4579_, lean_object* v_a_4580_, lean_object* v_a_4581_){
_start:
{
lean_object* v_res_4582_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_Op_elabRightact(v_a_4573_, v_a_4574_, v_a_4575_, v_a_4576_, v_a_4577_, v_a_4578_, v_a_4579_, v_a_4580_);
v_res_4582_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4582_, 0, _res.v0);
}
lean_dec(v_a_4580_);
lean_dec_ref(v_a_4579_);
lean_dec(v_a_4578_);
lean_dec_ref(v_a_4577_);
lean_dec(v_a_4576_);
lean_dec_ref(v_a_4575_);
return v_res_4582_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact__1(){
_start:
{
lean_object* v___f_4591_; lean_object* v___x_4592_; lean_object* v___x_4593_; lean_object* v___x_4594_; 
v___f_4591_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_Op_elabOp___boxed), 9, 0);
v___x_4592_ = l_Lean_Elab_Term_termElabAttribute;
v___x_4593_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__9));
v___x_4594_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact__1___closed__1));
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4592_, v___x_4593_, v___x_4594_, v___f_4591_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact__1___boxed(lean_object* v_a_4597_){
_start:
{
lean_object* v_res_4598_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact__1();
v_res_4598_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4598_, 0, _res.v0);
}
return v_res_4598_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3(){
_start:
{
lean_object* v___x_4625_; lean_object* v___x_4626_; 
v___x_4625_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact__1___closed__1));
v___x_4626_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_4625_, v___x_4626_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___boxed(lean_object* v_a_4629_){
_start:
{
lean_object* v_res_4630_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3();
v_res_4630_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4630_, 0, _res.v0);
}
return v_res_4630_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_Op_elabUnOp(lean_object* v_a_4631_, lean_object* v_a_4632_, lean_object* v_a_4633_, lean_object* v_a_4634_, lean_object* v_a_4635_, lean_object* v_a_4636_, lean_object* v_a_4637_, lean_object* v_a_4638_){
_start:
{
return l_Lean_Elab_Term_Op_elabOp(v_a_4631_, v_a_4632_, v_a_4633_, v_a_4634_, v_a_4635_, v_a_4636_, v_a_4637_, v_a_4638_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_Op_elabUnOp___boxed(lean_object* v_a_4642_, lean_object* v_a_4643_, lean_object* v_a_4644_, lean_object* v_a_4645_, lean_object* v_a_4646_, lean_object* v_a_4647_, lean_object* v_a_4648_, lean_object* v_a_4649_, lean_object* v_a_4650_){
_start:
{
lean_object* v_res_4651_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_Op_elabUnOp(v_a_4642_, v_a_4643_, v_a_4644_, v_a_4645_, v_a_4646_, v_a_4647_, v_a_4648_, v_a_4649_);
v_res_4651_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4651_, 0, _res.v0);
}
lean_dec(v_a_4649_);
lean_dec_ref(v_a_4648_);
lean_dec(v_a_4647_);
lean_dec_ref(v_a_4646_);
lean_dec(v_a_4645_);
lean_dec_ref(v_a_4644_);
return v_res_4651_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp__1(){
_start:
{
lean_object* v___f_4660_; lean_object* v___x_4661_; lean_object* v___x_4662_; lean_object* v___x_4663_; 
v___f_4660_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_Op_elabOp___boxed), 9, 0);
v___x_4661_ = l_Lean_Elab_Term_termElabAttribute;
v___x_4662_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_go___closed__5));
v___x_4663_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp__1___closed__1));
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4661_, v___x_4662_, v___x_4663_, v___f_4660_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp__1___boxed(lean_object* v_a_4666_){
_start:
{
lean_object* v_res_4667_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp__1();
v_res_4667_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4667_, 0, _res.v0);
}
return v_res_4667_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3(){
_start:
{
lean_object* v___x_4694_; lean_object* v___x_4695_; 
v___x_4694_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp__1___closed__1));
v___x_4695_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_4694_, v___x_4695_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___boxed(lean_object* v_a_4698_){
_start:
{
lean_object* v_res_4699_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3();
v_res_4699_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4699_, 0, _res.v0);
}
return v_res_4699_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary_spec__0___redArg___lam__0(lean_object* v_k_4700_, lean_object* v___y_4701_, lean_object* v___y_4702_, lean_object* v___y_4703_, lean_object* v___y_4704_, lean_object* v___y_4705_, lean_object* v___y_4706_){
_start:
{
lean_object* v___x_4708_; 
lean_inc(v___y_4702_);
lean_inc_ref(v___y_4701_);
v___x_4708_ = lean_apply_7(v_k_4700_, v___y_4701_, v___y_4702_, v___y_4703_, v___y_4704_, v___y_4705_, v___y_4706_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4708_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4708_);
lean_dec_ref(v___x_4708_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary_spec__0___redArg___lam__0___boxed(lean_object* v_k_4709_, lean_object* v___y_4710_, lean_object* v___y_4711_, lean_object* v___y_4712_, lean_object* v___y_4713_, lean_object* v___y_4714_, lean_object* v___y_4715_, lean_object* v___y_4716_){
_start:
{
lean_object* v_res_4717_; 
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary_spec__0___redArg___lam__0(v_k_4709_, v___y_4710_, v___y_4711_, v___y_4712_, v___y_4713_, v___y_4714_, v___y_4715_);
v_res_4717_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4717_, 0, _res.v0);
}
lean_dec(v___y_4711_);
lean_dec_ref(v___y_4710_);
return v_res_4717_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary_spec__0___redArg(lean_object* v_k_4718_, uint8_t v_allowLevelAssignments_4719_, lean_object* v___y_4720_, lean_object* v___y_4721_, lean_object* v___y_4722_, lean_object* v___y_4723_, lean_object* v___y_4724_, lean_object* v___y_4725_){
_start:
{
lean_object* v___f_4727_; lean_object* v___y_4728_; uint8_t v___y_4729_; 
lean_inc(v___y_4721_);
lean_inc_ref(v___y_4720_);
v___f_4727_ = lean_alloc_closure((void*)(l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary_spec__0___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_4727_, 0, v_k_4718_);
lean_closure_set(v___f_4727_, 1, v___y_4720_);
lean_closure_set(v___f_4727_, 2, v___y_4721_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_box(0), v_allowLevelAssignments_4719_, v___f_4727_, v___y_4722_, v___y_4723_, v___y_4724_, v___y_4725_);
v___y_4728_ = _res.v0;
v___y_4729_ = _res.v1;
}
if (v___y_4729_ == 0)
{
struct lean_results_1 _res = {v___y_4728_, v___y_4729_};
return _res;
}
else
{
uint8_t v_tag_4730_; 
v_tag_4730_ = 1;
struct lean_results_1 _res = {v___y_4728_, v_tag_4730_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary_spec__0___redArg___boxed(lean_object* v_k_4731_, lean_object* v_allowLevelAssignments_4732_, lean_object* v___y_4733_, lean_object* v___y_4734_, lean_object* v___y_4735_, lean_object* v___y_4736_, lean_object* v___y_4737_, lean_object* v___y_4738_, lean_object* v___y_4739_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_4740_; lean_object* v_res_4741_; 
v_allowLevelAssignments_boxed_4740_ = lean_unbox(v_allowLevelAssignments_4732_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary_spec__0___redArg(v_k_4731_, v_allowLevelAssignments_boxed_4740_, v___y_4733_, v___y_4734_, v___y_4735_, v___y_4736_, v___y_4737_, v___y_4738_);
v_res_4741_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4741_, 0, _res.v0);
}
lean_dec(v___y_4738_);
lean_dec_ref(v___y_4737_);
lean_dec(v___y_4736_);
lean_dec_ref(v___y_4735_);
lean_dec(v___y_4734_);
lean_dec_ref(v___y_4733_);
return v_res_4741_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary_spec__0(lean_object* v_00_u03b1_4742_, lean_object* v_k_4743_, uint8_t v_allowLevelAssignments_4744_, lean_object* v___y_4745_, lean_object* v___y_4746_, lean_object* v___y_4747_, lean_object* v___y_4748_, lean_object* v___y_4749_, lean_object* v___y_4750_){
_start:
{
return l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary_spec__0___redArg(v_k_4743_, v_allowLevelAssignments_4744_, v___y_4745_, v___y_4746_, v___y_4747_, v___y_4748_, v___y_4749_, v___y_4750_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary_spec__0___boxed(lean_object* v_00_u03b1_4754_, lean_object* v_k_4755_, lean_object* v_allowLevelAssignments_4756_, lean_object* v___y_4757_, lean_object* v___y_4758_, lean_object* v___y_4759_, lean_object* v___y_4760_, lean_object* v___y_4761_, lean_object* v___y_4762_, lean_object* v___y_4763_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_4764_; lean_object* v_res_4765_; 
v_allowLevelAssignments_boxed_4764_ = lean_unbox(v_allowLevelAssignments_4756_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary_spec__0(v_00_u03b1_4754_, v_k_4755_, v_allowLevelAssignments_boxed_4764_, v___y_4757_, v___y_4758_, v___y_4759_, v___y_4760_, v___y_4761_, v___y_4762_);
v_res_4765_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4765_, 0, _res.v0);
}
lean_dec(v___y_4762_);
lean_dec_ref(v___y_4761_);
lean_dec(v___y_4760_);
lean_dec_ref(v___y_4759_);
lean_dec(v___y_4758_);
lean_dec_ref(v___y_4757_);
return v_res_4765_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___lam__0(lean_object* v_a_4766_, lean_object* v___x_4767_, lean_object* v___y_4768_, lean_object* v___y_4769_, lean_object* v___y_4770_, lean_object* v___y_4771_, lean_object* v___y_4772_, lean_object* v___y_4773_){
_start:
{
return l_Lean_Meta_isExprDefEq(v_a_4766_, v___x_4767_, v___y_4770_, v___y_4771_, v___y_4772_, v___y_4773_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___lam__0___boxed(lean_object* v_a_4777_, lean_object* v___x_4778_, lean_object* v___y_4779_, lean_object* v___y_4780_, lean_object* v___y_4781_, lean_object* v___y_4782_, lean_object* v___y_4783_, lean_object* v___y_4784_, lean_object* v___y_4785_){
_start:
{
lean_object* v_res_4786_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___lam__0(v_a_4777_, v___x_4778_, v___y_4779_, v___y_4780_, v___y_4781_, v___y_4782_, v___y_4783_, v___y_4784_);
v_res_4786_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4786_, 0, _res.v0);
}
lean_dec(v___y_4784_);
lean_dec_ref(v___y_4783_);
lean_dec(v___y_4782_);
lean_dec_ref(v___y_4781_);
lean_dec(v___y_4780_);
lean_dec_ref(v___y_4779_);
return v_res_4786_;
}
}
static lean_object* _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__0(void){
_start:
{
lean_object* v___x_4787_; lean_object* v___x_4788_; 
v___x_4787_ = lean_box(0);
v___x_4788_ = l_Lean_mkSort(v___x_4787_);
return v___x_4788_;
}
}
static lean_object* _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__3(void){
_start:
{
lean_object* v___x_4792_; lean_object* v___x_4793_; lean_object* v___x_4794_; 
v___x_4792_ = lean_box(0);
v___x_4793_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__2));
v___x_4794_ = l_Lean_mkConst(v___x_4793_, v___x_4792_);
return v___x_4794_;
}
}
static lean_object* _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__4(void){
_start:
{
lean_object* v___x_4795_; lean_object* v___x_4796_; 
v___x_4795_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__3, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__3_once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__3);
v___x_4796_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4796_, 0, v___x_4795_);
return v___x_4796_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary(uint8_t v_noProp_4797_, lean_object* v_e_4798_, lean_object* v_a_4799_, lean_object* v_a_4800_, lean_object* v_a_4801_, lean_object* v_a_4802_, lean_object* v_a_4803_, lean_object* v_a_4804_){
_start:
{
if (v_noProp_4797_ == 0)
{
uint8_t v_tag_4806_; 
v_tag_4806_ = 0;
struct lean_results_1 _res = {v_e_4798_, v_tag_4806_};
return _res;
}
else
{
lean_object* v___x_4807_; 
lean_inc_ref(v_e_4798_);
v___x_4807_ = lean_infer_type(v_e_4798_, v_a_4801_, v_a_4802_, v_a_4803_, v_a_4804_);
if (lean_ptr_tag(v___x_4807_) == 0)
{
lean_object* v_a_4808_; lean_object* v___x_4809_; lean_object* v___f_4810_; uint8_t v___x_4811_; lean_object* v___y_4812_; uint8_t v___y_4813_; 
v_a_4808_ = lean_ctor_get(v___x_4807_, 0);
lean_inc(v_a_4808_);
lean_dec_ref_known(v___x_4807_, 1);
v___x_4809_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__0, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__0_once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__0);
v___f_4810_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___lam__0___boxed), 9, 2);
lean_closure_set(v___f_4810_, 0, v_a_4808_);
lean_closure_set(v___f_4810_, 1, v___x_4809_);
v___x_4811_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary_spec__0___redArg(v___f_4810_, v___x_4811_, v_a_4799_, v_a_4800_, v_a_4801_, v_a_4802_, v_a_4803_, v_a_4804_);
v___y_4812_ = _res.v0;
v___y_4813_ = _res.v1;
}
if (v___y_4813_ == 0)
{
uint8_t v___x_4814_; 
v___x_4814_ = lean_unbox(v___y_4812_);
lean_dec(v___y_4812_);
if (v___x_4814_ == 0)
{
uint8_t v_tag_4815_; 
v_tag_4815_ = 0;
struct lean_results_1 _res = {v_e_4798_, v_tag_4815_};
return _res;
}
else
{
lean_object* v___x_4816_; lean_object* v___x_4817_; 
v___x_4816_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__4, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__4_once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__4);
v___x_4817_ = lean_box(0);
return l_Lean_Elab_Term_ensureHasType(v___x_4816_, v_e_4798_, v___x_4817_, v___x_4817_, v_a_4799_, v_a_4800_, v_a_4801_, v_a_4802_, v_a_4803_, v_a_4804_);
}
}
else
{
uint8_t v_tag_4820_; 
lean_dec_ref(v_e_4798_);
v_tag_4820_ = 1;
struct lean_results_1 _res = {v___y_4812_, v_tag_4820_};
return _res;
}
}
else
{
lean_dec_ref(v_e_4798_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4807_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4807_);
lean_dec_ref(v___x_4807_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___boxed(lean_object* v_noProp_4821_, lean_object* v_e_4822_, lean_object* v_a_4823_, lean_object* v_a_4824_, lean_object* v_a_4825_, lean_object* v_a_4826_, lean_object* v_a_4827_, lean_object* v_a_4828_, lean_object* v_a_4829_){
_start:
{
uint8_t v_noProp_boxed_4830_; lean_object* v_res_4831_; 
v_noProp_boxed_4830_ = lean_unbox(v_noProp_4821_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary(v_noProp_boxed_4830_, v_e_4822_, v_a_4823_, v_a_4824_, v_a_4825_, v_a_4826_, v_a_4827_, v_a_4828_);
v_res_4831_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4831_, 0, _res.v0);
}
lean_dec(v_a_4828_);
lean_dec_ref(v_a_4827_);
lean_dec(v_a_4826_);
lean_dec_ref(v_a_4825_);
lean_dec(v_a_4824_);
lean_dec_ref(v_a_4823_);
return v_res_4831_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_Op_elabBinRelCore___lam__0(lean_object* v_val_4832_, lean_object* v___x_4833_, lean_object* v___y_4834_, lean_object* v___y_4835_, lean_object* v___y_4836_, lean_object* v___y_4837_, lean_object* v___y_4838_, lean_object* v___y_4839_){
_start:
{
return l_Lean_Meta_isExprDefEq(v_val_4832_, v___x_4833_, v___y_4836_, v___y_4837_, v___y_4838_, v___y_4839_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_Op_elabBinRelCore___lam__0___boxed(lean_object* v_val_4843_, lean_object* v___x_4844_, lean_object* v___y_4845_, lean_object* v___y_4846_, lean_object* v___y_4847_, lean_object* v___y_4848_, lean_object* v___y_4849_, lean_object* v___y_4850_, lean_object* v___y_4851_){
_start:
{
lean_object* v_res_4852_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_Op_elabBinRelCore___lam__0(v_val_4843_, v___x_4844_, v___y_4845_, v___y_4846_, v___y_4847_, v___y_4848_, v___y_4849_, v___y_4850_);
v_res_4852_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4852_, 0, _res.v0);
}
lean_dec(v___y_4850_);
lean_dec_ref(v___y_4849_);
lean_dec(v___y_4848_);
lean_dec_ref(v___y_4847_);
lean_dec(v___y_4846_);
lean_dec_ref(v___y_4845_);
return v_res_4852_;
}
}
static lean_object* _init_l_Lean_Elab_Term_Op_elabBinRelCore___lam__1___closed__2(void){
_start:
{
lean_object* v___x_4857_; lean_object* v___x_4858_; lean_object* v___x_4859_; 
v___x_4857_ = ((lean_object*)(l_Lean_Elab_Term_Op_elabBinRelCore___lam__1___closed__1));
v___x_4858_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__2));
v___x_4859_ = l_Lean_Name_append(v___x_4858_, v___x_4857_);
return v___x_4859_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_Op_elabBinRelCore___lam__1(lean_object* v___x_4860_, lean_object* v___x_4861_, lean_object* v_stx_4862_, lean_object* v_val_4863_, uint8_t v_noProp_4864_, lean_object* v___x_4865_, lean_object* v_expectedType_x3f_4866_, uint8_t v___x_4867_, lean_object* v___y_4868_, lean_object* v___y_4869_, lean_object* v___y_4870_, lean_object* v___y_4871_, lean_object* v___y_4872_, lean_object* v___y_4873_){
_start:
{
lean_object* v_toCold_4875_; lean_object* v_currRecDepth_4876_; lean_object* v_ref_4877_; uint16_t v_optionFlags_4878_; uint8_t v_suppressElabErrors_4879_; uint8_t v_checkDeprecated_4880_; uint8_t v_isRecordingDeps_4881_; lean_object* v_ref_4882_; lean_object* v___x_4883_; lean_object* v___y_4884_; uint8_t v___y_4885_; 
v_toCold_4875_ = lean_ctor_get(v___y_4872_, 0);
v_currRecDepth_4876_ = lean_ctor_get(v___y_4872_, 1);
v_ref_4877_ = lean_ctor_get(v___y_4872_, 2);
v_optionFlags_4878_ = lean_ctor_get_uint16(v___y_4872_, sizeof(void*)*3);
v_suppressElabErrors_4879_ = lean_ctor_get_uint8(v___y_4872_, sizeof(void*)*3 + 2);
v_checkDeprecated_4880_ = lean_ctor_get_uint8(v___y_4872_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4881_ = lean_ctor_get_uint8(v___y_4872_, sizeof(void*)*3 + 4);
v_ref_4882_ = l_Lean_replaceRef(v___x_4860_, v_ref_4877_);
lean_inc(v_currRecDepth_4876_);
lean_inc_ref(v_toCold_4875_);
v___x_4883_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4883_, 0, v_toCold_4875_);
lean_ctor_set(v___x_4883_, 1, v_currRecDepth_4876_);
lean_ctor_set(v___x_4883_, 2, v_ref_4882_);
lean_ctor_set_uint16(v___x_4883_, sizeof(void*)*3, v_optionFlags_4878_);
lean_ctor_set_uint8(v___x_4883_, sizeof(void*)*3 + 2, v_suppressElabErrors_4879_);
lean_ctor_set_uint8(v___x_4883_, sizeof(void*)*3 + 3, v_checkDeprecated_4880_);
lean_ctor_set_uint8(v___x_4883_, sizeof(void*)*3 + 4, v_isRecordingDeps_4881_);
lean_inc(v___x_4860_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree(v___x_4860_, v___y_4868_, v___y_4869_, v___y_4870_, v___y_4871_, v___x_4883_, v___y_4873_);
v___y_4884_ = _res.v0;
v___y_4885_ = _res.v1;
}
lean_dec_ref_known(v___x_4883_, 3);
if (v___y_4885_ == 0)
{
lean_object* v_ref_4886_; lean_object* v___x_4887_; lean_object* v___y_4888_; uint8_t v___y_4889_; 
v_ref_4886_ = l_Lean_replaceRef(v___x_4861_, v_ref_4877_);
lean_inc(v_currRecDepth_4876_);
lean_inc_ref(v_toCold_4875_);
v___x_4887_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4887_, 0, v_toCold_4875_);
lean_ctor_set(v___x_4887_, 1, v_currRecDepth_4876_);
lean_ctor_set(v___x_4887_, 2, v_ref_4886_);
lean_ctor_set_uint16(v___x_4887_, sizeof(void*)*3, v_optionFlags_4878_);
lean_ctor_set_uint8(v___x_4887_, sizeof(void*)*3 + 2, v_suppressElabErrors_4879_);
lean_ctor_set_uint8(v___x_4887_, sizeof(void*)*3 + 3, v_checkDeprecated_4880_);
lean_ctor_set_uint8(v___x_4887_, sizeof(void*)*3 + 4, v_isRecordingDeps_4881_);
lean_inc(v___x_4861_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree(v___x_4861_, v___y_4868_, v___y_4869_, v___y_4870_, v___y_4871_, v___x_4887_, v___y_4873_);
v___y_4888_ = _res.v0;
v___y_4889_ = _res.v1;
}
lean_dec_ref_known(v___x_4887_, 3);
if (v___y_4889_ == 0)
{
uint8_t v___x_4890_; lean_object* v___x_4891_; lean_object* v___x_4892_; lean_object* v___y_4894_; lean_object* v___y_4895_; lean_object* v___y_4896_; lean_object* v___y_4897_; lean_object* v___y_4898_; lean_object* v___y_4899_; lean_object* v___y_4938_; uint8_t v___y_4939_; 
v___x_4890_ = 0;
lean_inc(v___y_4888_);
lean_inc(v___y_4884_);
lean_inc_ref(v_val_4863_);
v___x_4891_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_4891_, 0, v_stx_4862_);
lean_ctor_set(v___x_4891_, 1, v_val_4863_);
lean_ctor_set(v___x_4891_, 2, v___y_4884_);
lean_ctor_set(v___x_4891_, 3, v___y_4888_);
lean_ctor_set_uint8(v___x_4891_, sizeof(void*)*4, v___x_4890_);
v___x_4892_ = lean_box(0);
lean_inc_ref(v___x_4891_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze(v___x_4891_, v___x_4892_, v___y_4868_, v___y_4869_, v___y_4870_, v___y_4871_, v___y_4872_, v___y_4873_);
v___y_4938_ = _res.v0;
v___y_4939_ = _res.v1;
}
if (v___y_4939_ == 0)
{
lean_object* v_options_4940_; lean_object* v_inheritedTraceOptions_4941_; uint8_t v_hasTrace_4942_; lean_object* v___x_4943_; uint8_t v___y_4945_; lean_object* v_maxType_4946_; lean_object* v___y_4947_; lean_object* v___y_4948_; lean_object* v___y_4949_; lean_object* v___y_4950_; lean_object* v___y_4951_; lean_object* v___y_4952_; lean_object* v___y_4972_; lean_object* v___y_4973_; lean_object* v___y_4974_; lean_object* v___y_4975_; lean_object* v___y_4976_; lean_object* v___y_4977_; lean_object* v___y_4990_; lean_object* v___y_4991_; 
v_options_4940_ = lean_ctor_get(v_toCold_4875_, 2);
v_inheritedTraceOptions_4941_ = lean_ctor_get(v_toCold_4875_, 11);
v_hasTrace_4942_ = lean_ctor_get_uint8(v_options_4940_, sizeof(void*)*1);
v___x_4943_ = ((lean_object*)(l_Lean_Elab_Term_Op_elabBinRelCore___lam__1___closed__1));
if (v_hasTrace_4942_ == 0)
{
v___y_4972_ = v___y_4868_;
v___y_4973_ = v___y_4869_;
v___y_4974_ = v___y_4870_;
v___y_4975_ = v___y_4871_;
v___y_4976_ = v___y_4872_;
v___y_4977_ = v___y_4873_;
goto v___jp_4971_;
}
else
{
lean_object* v___x_4996_; uint8_t v___x_4997_; 
v___x_4996_ = lean_obj_once(&l_Lean_Elab_Term_Op_elabBinRelCore___lam__1___closed__2, &l_Lean_Elab_Term_Op_elabBinRelCore___lam__1___closed__2_once, _init_l_Lean_Elab_Term_Op_elabBinRelCore___lam__1___closed__2);
v___x_4997_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4941_, v_options_4940_, v___x_4996_);
if (v___x_4997_ == 0)
{
v___y_4972_ = v___y_4868_;
v___y_4973_ = v___y_4869_;
v___y_4974_ = v___y_4870_;
v___y_4975_ = v___y_4871_;
v___y_4976_ = v___y_4872_;
v___y_4977_ = v___y_4873_;
goto v___jp_4971_;
}
else
{
lean_object* v_max_x3f_4998_; uint8_t v_hasUncomparable_4999_; uint8_t v_hasUnknown_5000_; lean_object* v___y_5002_; lean_object* v___y_5003_; lean_object* v___x_5012_; lean_object* v___y_5014_; 
v_max_x3f_4998_ = lean_ctor_get(v___y_4938_, 0);
v_hasUncomparable_4999_ = lean_ctor_get_uint8(v___y_4938_, sizeof(void*)*1);
v_hasUnknown_5000_ = lean_ctor_get_uint8(v___y_4938_, sizeof(void*)*1 + 1);
v___x_5012_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__8, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__8_once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__8);
if (v_hasUncomparable_4999_ == 0)
{
lean_object* v___x_5022_; 
v___x_5022_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__11));
v___y_5014_ = v___x_5022_;
goto v___jp_5013_;
}
else
{
lean_object* v___x_5023_; 
v___x_5023_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__12));
v___y_5014_ = v___x_5023_;
goto v___jp_5013_;
}
v___jp_5001_:
{
lean_object* v___x_5004_; lean_object* v___x_5005_; lean_object* v___x_5006_; lean_object* v___x_5007_; lean_object* v___x_5008_; 
lean_inc_ref(v___y_5003_);
v___x_5004_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5004_, 0, v___y_5003_);
v___x_5005_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5005_, 0, v___x_5004_);
v___x_5006_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5006_, 0, v___y_5002_);
lean_ctor_set(v___x_5006_, 1, v___x_5005_);
v___x_5007_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__3, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__3_once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__3);
v___x_5008_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5008_, 0, v___x_5006_);
lean_ctor_set(v___x_5008_, 1, v___x_5007_);
if (!lean_is_scalar(v_max_x3f_4998_))
{
lean_object* v_val_5010_; lean_object* v___x_5011_; 
v_val_5010_ = lean_ctor_get(v_max_x3f_4998_, 0);
lean_inc(v_val_5010_);
v___x_5011_ = l_Lean_MessageData_ofExpr(v_val_5010_);
v___y_4990_ = v___x_5008_;
v___y_4991_ = v___x_5011_;
goto v___jp_4989_;
}
else
{
lean_object* v___x_5009_; 
v___x_5009_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__6));
v___y_4990_ = v___x_5008_;
v___y_4991_ = v___x_5009_;
goto v___jp_4989_;
}
}
v___jp_5013_:
{
lean_object* v___x_5015_; lean_object* v___x_5016_; lean_object* v___x_5017_; lean_object* v___x_5018_; lean_object* v___x_5019_; 
lean_inc_ref(v___y_5014_);
v___x_5015_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5015_, 0, v___y_5014_);
v___x_5016_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5016_, 0, v___x_5015_);
v___x_5017_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5017_, 0, v___x_5012_);
lean_ctor_set(v___x_5017_, 1, v___x_5016_);
v___x_5018_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__10, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__10_once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__10);
v___x_5019_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5019_, 0, v___x_5017_);
lean_ctor_set(v___x_5019_, 1, v___x_5018_);
if (v_hasUnknown_5000_ == 0)
{
lean_object* v___x_5020_; 
v___x_5020_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__11));
v___y_5002_ = v___x_5019_;
v___y_5003_ = v___x_5020_;
goto v___jp_5001_;
}
else
{
lean_object* v___x_5021_; 
v___x_5021_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__12));
v___y_5002_ = v___x_5019_;
v___y_5003_ = v___x_5021_;
goto v___jp_5001_;
}
}
}
}
v___jp_4944_:
{
lean_object* v___y_4953_; uint8_t v___y_4954_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe(v___x_4891_, v_maxType_4946_, v___y_4945_, v___y_4947_, v___y_4948_, v___y_4949_, v___y_4950_, v___y_4951_, v___y_4952_);
v___y_4953_ = _res.v0;
v___y_4954_ = _res.v1;
}
if (v___y_4954_ == 0)
{
lean_object* v___y_4955_; uint8_t v___y_4956_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore(v___y_4953_, v___y_4947_, v___y_4948_, v___y_4949_, v___y_4950_, v___y_4951_, v___y_4952_);
v___y_4955_ = _res.v0;
v___y_4956_ = _res.v1;
}
if (v___y_4956_ == 0)
{
lean_object* v_toCold_4957_; lean_object* v_options_4958_; uint8_t v_hasTrace_4959_; 
v_toCold_4957_ = lean_ctor_get(v___y_4951_, 0);
v_options_4958_ = lean_ctor_get(v_toCold_4957_, 2);
v_hasTrace_4959_ = lean_ctor_get_uint8(v_options_4958_, sizeof(void*)*1);
if (v_hasTrace_4959_ == 0)
{
struct lean_results_1 _res = {v___y_4955_, v___y_4956_};
return _res;
}
else
{
lean_object* v_inheritedTraceOptions_4960_; lean_object* v___x_4961_; uint8_t v___x_4962_; 
v_inheritedTraceOptions_4960_ = lean_ctor_get(v_toCold_4957_, 11);
v___x_4961_ = lean_obj_once(&l_Lean_Elab_Term_Op_elabBinRelCore___lam__1___closed__2, &l_Lean_Elab_Term_Op_elabBinRelCore___lam__1___closed__2_once, _init_l_Lean_Elab_Term_Op_elabBinRelCore___lam__1___closed__2);
v___x_4962_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4960_, v_options_4958_, v___x_4961_);
if (v___x_4962_ == 0)
{
struct lean_results_1 _res = {v___y_4955_, v___y_4956_};
return _res;
}
else
{
lean_object* v___x_4963_; lean_object* v___x_4964_; lean_object* v___x_4965_; lean_object* v___y_4966_; uint8_t v___y_4967_; 
v___x_4963_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__1, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__1_once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExpr___closed__1);
lean_inc(v___y_4955_);
v___x_4964_ = l_Lean_MessageData_ofExpr(v___y_4955_);
v___x_4965_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4965_, 0, v___x_4963_);
lean_ctor_set(v___x_4965_, 1, v___x_4964_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go_spec__0___redArg(v___x_4943_, v___x_4965_, v___y_4949_, v___y_4950_, v___y_4951_, v___y_4952_);
v___y_4966_ = _res.v0;
v___y_4967_ = _res.v1;
}
if (v___y_4967_ == 0)
{
uint8_t v_tag_4968_; 
lean_dec(v___y_4966_);
v_tag_4968_ = 0;
struct lean_results_1 _res = {v___y_4955_, v_tag_4968_};
return _res;
}
else
{
uint8_t v_tag_4969_; 
lean_dec(v___y_4955_);
v_tag_4969_ = 1;
struct lean_results_1 _res = {v___y_4966_, v_tag_4969_};
return _res;
}
}
}
}
else
{
struct lean_results_1 _res = {v___y_4955_, v___y_4956_};
return _res;
}
}
else
{
uint8_t v_tag_4970_; 
v_tag_4970_ = 1;
struct lean_results_1 _res = {v___y_4953_, v_tag_4970_};
return _res;
}
}
v___jp_4971_:
{
uint8_t v_hasUncomparable_4978_; 
v_hasUncomparable_4978_ = lean_ctor_get_uint8(v___y_4938_, sizeof(void*)*1);
if (v_hasUncomparable_4978_ == 0)
{
lean_object* v_max_x3f_4979_; 
v_max_x3f_4979_ = lean_ctor_get(v___y_4938_, 0);
lean_inc(v_max_x3f_4979_);
lean_dec(v___y_4938_);
if (!lean_is_scalar(v_max_x3f_4979_))
{
lean_object* v_val_4980_; uint8_t v___x_4981_; 
lean_dec(v___y_4888_);
lean_dec(v___y_4884_);
lean_dec(v_expectedType_x3f_4866_);
lean_dec_ref(v_val_4863_);
lean_dec(v___x_4861_);
lean_dec(v___x_4860_);
v_val_4980_ = lean_ctor_get(v_max_x3f_4979_, 0);
lean_inc(v_val_4980_);
lean_dec_ref_known(v_max_x3f_4979_, 1);
v___x_4981_ = 1;
if (v_noProp_4864_ == 0)
{
v___y_4945_ = v___x_4981_;
v_maxType_4946_ = v_val_4980_;
v___y_4947_ = v___y_4972_;
v___y_4948_ = v___y_4973_;
v___y_4949_ = v___y_4974_;
v___y_4950_ = v___y_4975_;
v___y_4951_ = v___y_4976_;
v___y_4952_ = v___y_4977_;
goto v___jp_4944_;
}
else
{
lean_object* v___x_4982_; lean_object* v___f_4983_; lean_object* v___y_4984_; uint8_t v___y_4985_; 
v___x_4982_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__0, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__0_once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__0);
lean_inc(v_val_4980_);
v___f_4983_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_Op_elabBinRelCore___lam__0___boxed), 9, 2);
lean_closure_set(v___f_4983_, 0, v_val_4980_);
lean_closure_set(v___f_4983_, 1, v___x_4982_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary_spec__0___redArg(v___f_4983_, v___x_4867_, v___y_4972_, v___y_4973_, v___y_4974_, v___y_4975_, v___y_4976_, v___y_4977_);
v___y_4984_ = _res.v0;
v___y_4985_ = _res.v1;
}
if (v___y_4985_ == 0)
{
uint8_t v___x_4986_; 
v___x_4986_ = lean_unbox(v___y_4984_);
lean_dec(v___y_4984_);
if (v___x_4986_ == 0)
{
v___y_4945_ = v___x_4981_;
v_maxType_4946_ = v_val_4980_;
v___y_4947_ = v___y_4972_;
v___y_4948_ = v___y_4973_;
v___y_4949_ = v___y_4974_;
v___y_4950_ = v___y_4975_;
v___y_4951_ = v___y_4976_;
v___y_4952_ = v___y_4977_;
goto v___jp_4944_;
}
else
{
lean_object* v___x_4987_; 
lean_dec(v_val_4980_);
v___x_4987_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__3, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__3_once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary___closed__3);
v___y_4945_ = v___x_4981_;
v_maxType_4946_ = v___x_4987_;
v___y_4947_ = v___y_4972_;
v___y_4948_ = v___y_4973_;
v___y_4949_ = v___y_4974_;
v___y_4950_ = v___y_4975_;
v___y_4951_ = v___y_4976_;
v___y_4952_ = v___y_4977_;
goto v___jp_4944_;
}
}
else
{
uint8_t v_tag_4988_; 
lean_dec(v_val_4980_);
lean_dec_ref_known(v___x_4891_, 4);
v_tag_4988_ = 1;
struct lean_results_1 _res = {v___y_4984_, v_tag_4988_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v___x_4891_, 4);
v___y_4894_ = v___y_4977_;
v___y_4895_ = v___y_4973_;
v___y_4896_ = v___y_4972_;
v___y_4897_ = v___y_4975_;
v___y_4898_ = v___y_4974_;
v___y_4899_ = v___y_4976_;
goto v___jp_4893_;
}
}
else
{
lean_dec(v___y_4938_);
lean_dec_ref_known(v___x_4891_, 4);
v___y_4894_ = v___y_4977_;
v___y_4895_ = v___y_4973_;
v___y_4896_ = v___y_4972_;
v___y_4897_ = v___y_4975_;
v___y_4898_ = v___y_4974_;
v___y_4899_ = v___y_4976_;
goto v___jp_4893_;
}
}
v___jp_4989_:
{
lean_object* v___x_4992_; lean_object* v___y_4993_; uint8_t v___y_4994_; 
v___x_4992_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4992_, 0, v___y_4990_);
lean_ctor_set(v___x_4992_, 1, v___y_4991_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_applyCoe_go_spec__0___redArg(v___x_4943_, v___x_4992_, v___y_4870_, v___y_4871_, v___y_4872_, v___y_4873_);
v___y_4993_ = _res.v0;
v___y_4994_ = _res.v1;
}
if (v___y_4994_ == 0)
{
lean_dec(v___y_4993_);
v___y_4972_ = v___y_4868_;
v___y_4973_ = v___y_4869_;
v___y_4974_ = v___y_4870_;
v___y_4975_ = v___y_4871_;
v___y_4976_ = v___y_4872_;
v___y_4977_ = v___y_4873_;
goto v___jp_4971_;
}
else
{
uint8_t v_tag_4995_; 
lean_dec(v___y_4938_);
lean_dec_ref_known(v___x_4891_, 4);
lean_dec(v___y_4888_);
lean_dec(v___y_4884_);
lean_dec(v_expectedType_x3f_4866_);
lean_dec_ref(v_val_4863_);
lean_dec(v___x_4861_);
lean_dec(v___x_4860_);
v_tag_4995_ = 1;
struct lean_results_1 _res = {v___y_4993_, v_tag_4995_};
return _res;
}
}
}
else
{
uint8_t v_tag_5024_; 
lean_dec_ref_known(v___x_4891_, 4);
lean_dec(v___y_4888_);
lean_dec(v___y_4884_);
lean_dec(v_expectedType_x3f_4866_);
lean_dec_ref(v_val_4863_);
lean_dec(v___x_4861_);
lean_dec(v___x_4860_);
v_tag_5024_ = 1;
struct lean_results_1 _res = {v___y_4938_, v_tag_5024_};
return _res;
}
v___jp_4893_:
{
lean_object* v___y_4900_; uint8_t v___y_4901_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore(v___y_4884_, v___y_4896_, v___y_4895_, v___y_4898_, v___y_4897_, v___y_4899_, v___y_4894_);
v___y_4900_ = _res.v0;
v___y_4901_ = _res.v1;
}
if (v___y_4901_ == 0)
{
lean_object* v___y_4902_; uint8_t v___y_4903_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toExprCore(v___y_4888_, v___y_4896_, v___y_4895_, v___y_4898_, v___y_4897_, v___y_4899_, v___y_4894_);
v___y_4902_ = _res.v0;
v___y_4903_ = _res.v1;
}
if (v___y_4903_ == 0)
{
lean_object* v_toCold_4904_; lean_object* v_currRecDepth_4905_; lean_object* v_ref_4906_; uint16_t v_optionFlags_4907_; uint8_t v_suppressElabErrors_4908_; uint8_t v_checkDeprecated_4909_; uint8_t v_isRecordingDeps_4910_; lean_object* v_ref_4911_; lean_object* v___x_4912_; lean_object* v___y_4913_; uint8_t v___y_4914_; 
v_toCold_4904_ = lean_ctor_get(v___y_4899_, 0);
v_currRecDepth_4905_ = lean_ctor_get(v___y_4899_, 1);
v_ref_4906_ = lean_ctor_get(v___y_4899_, 2);
v_optionFlags_4907_ = lean_ctor_get_uint16(v___y_4899_, sizeof(void*)*3);
v_suppressElabErrors_4908_ = lean_ctor_get_uint8(v___y_4899_, sizeof(void*)*3 + 2);
v_checkDeprecated_4909_ = lean_ctor_get_uint8(v___y_4899_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4910_ = lean_ctor_get_uint8(v___y_4899_, sizeof(void*)*3 + 4);
v_ref_4911_ = l_Lean_replaceRef(v___x_4860_, v_ref_4906_);
lean_dec(v___x_4860_);
lean_inc(v_currRecDepth_4905_);
lean_inc_ref(v_toCold_4904_);
v___x_4912_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4912_, 0, v_toCold_4904_);
lean_ctor_set(v___x_4912_, 1, v_currRecDepth_4905_);
lean_ctor_set(v___x_4912_, 2, v_ref_4911_);
lean_ctor_set_uint16(v___x_4912_, sizeof(void*)*3, v_optionFlags_4907_);
lean_ctor_set_uint8(v___x_4912_, sizeof(void*)*3 + 2, v_suppressElabErrors_4908_);
lean_ctor_set_uint8(v___x_4912_, sizeof(void*)*3 + 3, v_checkDeprecated_4909_);
lean_ctor_set_uint8(v___x_4912_, sizeof(void*)*3 + 4, v_isRecordingDeps_4910_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary(v_noProp_4864_, v___y_4900_, v___y_4896_, v___y_4895_, v___y_4898_, v___y_4897_, v___x_4912_, v___y_4894_);
v___y_4913_ = _res.v0;
v___y_4914_ = _res.v1;
}
lean_dec_ref_known(v___x_4912_, 3);
if (v___y_4914_ == 0)
{
lean_object* v_ref_4915_; lean_object* v___x_4916_; lean_object* v___y_4917_; uint8_t v___y_4918_; 
v_ref_4915_ = l_Lean_replaceRef(v___x_4861_, v_ref_4906_);
lean_dec(v___x_4861_);
lean_inc(v_currRecDepth_4905_);
lean_inc_ref(v_toCold_4904_);
v___x_4916_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4916_, 0, v_toCold_4904_);
lean_ctor_set(v___x_4916_, 1, v_currRecDepth_4905_);
lean_ctor_set(v___x_4916_, 2, v_ref_4915_);
lean_ctor_set_uint16(v___x_4916_, sizeof(void*)*3, v_optionFlags_4907_);
lean_ctor_set_uint8(v___x_4916_, sizeof(void*)*3 + 2, v_suppressElabErrors_4908_);
lean_ctor_set_uint8(v___x_4916_, sizeof(void*)*3 + 3, v_checkDeprecated_4909_);
lean_ctor_set_uint8(v___x_4916_, sizeof(void*)*3 + 4, v_isRecordingDeps_4910_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelCore_toBoolIfNecessary(v_noProp_4864_, v___y_4902_, v___y_4896_, v___y_4895_, v___y_4898_, v___y_4897_, v___x_4916_, v___y_4894_);
v___y_4917_ = _res.v0;
v___y_4918_ = _res.v1;
}
if (v___y_4918_ == 0)
{
lean_object* v___x_4919_; 
lean_inc(v___y_4913_);
v___x_4919_ = lean_infer_type(v___y_4913_, v___y_4898_, v___y_4897_, v___y_4899_, v___y_4894_);
if (lean_ptr_tag(v___x_4919_) == 0)
{
lean_object* v_a_4920_; lean_object* v___x_4922_; uint8_t v_isShared_4923_; uint8_t v_isSharedCheck_4937_; 
v_a_4920_ = lean_ctor_get(v___x_4919_, 0);
v_isSharedCheck_4937_ = !lean_is_exclusive(v___x_4919_);
if (v_isSharedCheck_4937_ == 0)
{
v___x_4922_ = v___x_4919_;
v_isShared_4923_ = v_isSharedCheck_4937_;
goto v_resetjp_4921_;
}
else
{
lean_inc(v_a_4920_);
lean_dec(v___x_4919_);
v___x_4922_ = lean_box(0);
v_isShared_4923_ = v_isSharedCheck_4937_;
goto v_resetjp_4921_;
}
v_resetjp_4921_:
{
lean_object* v___x_4925_; 
if (v_isShared_4923_ == 0)
{
lean_ctor_set_tag(v___x_4922_, 1);
v___x_4925_ = v___x_4922_;
goto v_reusejp_4924_;
}
else
{
lean_object* v_reuseFailAlloc_4936_; 
v_reuseFailAlloc_4936_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4936_, 0, v_a_4920_);
v___x_4925_ = v_reuseFailAlloc_4936_;
goto v_reusejp_4924_;
}
v_reusejp_4924_:
{
lean_object* v___y_4926_; uint8_t v___y_4927_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_ensureHasType(v___x_4925_, v___y_4917_, v___x_4892_, v___x_4892_, v___y_4896_, v___y_4895_, v___y_4898_, v___y_4897_, v___x_4916_, v___y_4894_);
v___y_4926_ = _res.v0;
v___y_4927_ = _res.v1;
}
lean_dec_ref_known(v___x_4916_, 3);
if (v___y_4927_ == 0)
{
lean_object* v___x_4928_; lean_object* v___x_4929_; lean_object* v___x_4930_; lean_object* v___x_4931_; lean_object* v___x_4932_; lean_object* v___x_4933_; 
v___x_4928_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_mkBinOp___closed__0));
v___x_4929_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4929_, 0, v___y_4913_);
v___x_4930_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4930_, 0, v___y_4926_);
v___x_4931_ = lean_mk_empty_array_with_capacity(v___x_4865_);
v___x_4932_ = lean_array_push(v___x_4931_, v___x_4929_);
v___x_4933_ = lean_array_push(v___x_4932_, v___x_4930_);
return l_Lean_Elab_Term_elabAppArgs(v_val_4863_, v___x_4928_, v___x_4933_, v_expectedType_x3f_4866_, v___x_4867_, v___x_4867_, v___x_4867_, v___y_4896_, v___y_4895_, v___y_4898_, v___y_4897_, v___y_4899_, v___y_4894_);
}
else
{
lean_dec(v___y_4913_);
lean_dec(v_expectedType_x3f_4866_);
lean_dec_ref(v_val_4863_);
struct lean_results_1 _res = {v___y_4926_, v___y_4927_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_4917_);
lean_dec_ref_known(v___x_4916_, 3);
lean_dec(v___y_4913_);
lean_dec(v_expectedType_x3f_4866_);
lean_dec_ref(v_val_4863_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4919_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4919_);
lean_dec_ref(v___x_4919_);
return _res;
}
}
else
{
lean_dec_ref_known(v___x_4916_, 3);
lean_dec(v___y_4913_);
lean_dec(v_expectedType_x3f_4866_);
lean_dec_ref(v_val_4863_);
struct lean_results_1 _res = {v___y_4917_, v___y_4918_};
return _res;
}
}
else
{
lean_dec(v___y_4902_);
lean_dec(v_expectedType_x3f_4866_);
lean_dec_ref(v_val_4863_);
lean_dec(v___x_4861_);
struct lean_results_1 _res = {v___y_4913_, v___y_4914_};
return _res;
}
}
else
{
lean_dec(v___y_4900_);
lean_dec(v_expectedType_x3f_4866_);
lean_dec_ref(v_val_4863_);
lean_dec(v___x_4861_);
lean_dec(v___x_4860_);
struct lean_results_1 _res = {v___y_4902_, v___y_4903_};
return _res;
}
}
else
{
lean_dec(v___y_4888_);
lean_dec(v_expectedType_x3f_4866_);
lean_dec_ref(v_val_4863_);
lean_dec(v___x_4861_);
lean_dec(v___x_4860_);
struct lean_results_1 _res = {v___y_4900_, v___y_4901_};
return _res;
}
}
}
else
{
uint8_t v_tag_5025_; 
lean_dec(v___y_4884_);
lean_dec(v_expectedType_x3f_4866_);
lean_dec_ref(v_val_4863_);
lean_dec(v_stx_4862_);
lean_dec(v___x_4861_);
lean_dec(v___x_4860_);
v_tag_5025_ = 1;
struct lean_results_1 _res = {v___y_4888_, v_tag_5025_};
return _res;
}
}
else
{
uint8_t v_tag_5026_; 
lean_dec(v_expectedType_x3f_4866_);
lean_dec_ref(v_val_4863_);
lean_dec(v_stx_4862_);
lean_dec(v___x_4861_);
lean_dec(v___x_4860_);
v_tag_5026_ = 1;
struct lean_results_1 _res = {v___y_4884_, v_tag_5026_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_Op_elabBinRelCore___lam__1___boxed(lean_object* v___x_5027_, lean_object* v___x_5028_, lean_object* v_stx_5029_, lean_object* v_val_5030_, lean_object* v_noProp_5031_, lean_object* v___x_5032_, lean_object* v_expectedType_x3f_5033_, lean_object* v___x_5034_, lean_object* v___y_5035_, lean_object* v___y_5036_, lean_object* v___y_5037_, lean_object* v___y_5038_, lean_object* v___y_5039_, lean_object* v___y_5040_, lean_object* v___y_5041_){
_start:
{
uint8_t v_noProp_boxed_5042_; uint8_t v___x_10024__boxed_5043_; lean_object* v_res_5044_; 
v_noProp_boxed_5042_ = lean_unbox(v_noProp_5031_);
v___x_10024__boxed_5043_ = lean_unbox(v___x_5034_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_Op_elabBinRelCore___lam__1(v___x_5027_, v___x_5028_, v_stx_5029_, v_val_5030_, v_noProp_boxed_5042_, v___x_5032_, v_expectedType_x3f_5033_, v___x_10024__boxed_5043_, v___y_5035_, v___y_5036_, v___y_5037_, v___y_5038_, v___y_5039_, v___y_5040_);
v_res_5044_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5044_, 0, _res.v0);
}
lean_dec(v___y_5040_);
lean_dec_ref(v___y_5039_);
lean_dec(v___y_5038_);
lean_dec_ref(v___y_5037_);
lean_dec(v___y_5036_);
lean_dec_ref(v___y_5035_);
lean_dec(v___x_5032_);
return v_res_5044_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_Op_elabBinRelCore(uint8_t v_noProp_5045_, lean_object* v_stx_5046_, lean_object* v_expectedType_x3f_5047_, lean_object* v_a_5048_, lean_object* v_a_5049_, lean_object* v_a_5050_, lean_object* v_a_5051_, lean_object* v_a_5052_, lean_object* v_a_5053_){
_start:
{
lean_object* v___x_5055_; lean_object* v___x_5056_; lean_object* v___x_5057_; uint8_t v___x_5058_; lean_object* v___y_5059_; uint8_t v___y_5060_; 
v___x_5055_ = lean_unsigned_to_nat(1u);
v___x_5056_ = l_Lean_Syntax_getArg(v_stx_5046_, v___x_5055_);
v___x_5057_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp___closed__0));
v___x_5058_ = 0;
lean_inc(v___x_5056_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_resolveId_x3f(v___x_5056_, v___x_5057_, v___x_5058_, v_a_5048_, v_a_5049_, v_a_5050_, v_a_5051_, v_a_5052_, v_a_5053_);
v___y_5059_ = _res.v0;
v___y_5060_ = _res.v1;
}
if (v___y_5060_ == 0)
{
if (!lean_is_scalar(v___y_5059_))
{
lean_object* v_val_5064_; lean_object* v___x_5065_; lean_object* v___x_5066_; lean_object* v___x_5067_; lean_object* v___x_5068_; lean_object* v___x_5069_; lean_object* v___x_5070_; lean_object* v___f_5071_; 
lean_dec(v___x_5056_);
v_val_5064_ = lean_ctor_get(v___y_5059_, 0);
lean_inc(v_val_5064_);
lean_dec_ref_known(v___y_5059_, 1);
v___x_5065_ = lean_unsigned_to_nat(2u);
v___x_5066_ = l_Lean_Syntax_getArg(v_stx_5046_, v___x_5065_);
v___x_5067_ = lean_unsigned_to_nat(3u);
v___x_5068_ = l_Lean_Syntax_getArg(v_stx_5046_, v___x_5067_);
v___x_5069_ = lean_box(v_noProp_5045_);
v___x_5070_ = lean_box(v___x_5058_);
v___f_5071_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_Op_elabBinRelCore___lam__1___boxed), 15, 8);
lean_closure_set(v___f_5071_, 0, v___x_5066_);
lean_closure_set(v___f_5071_, 1, v___x_5068_);
lean_closure_set(v___f_5071_, 2, v_stx_5046_);
lean_closure_set(v___f_5071_, 3, v_val_5064_);
lean_closure_set(v___f_5071_, 4, v___x_5069_);
lean_closure_set(v___f_5071_, 5, v___x_5065_);
lean_closure_set(v___f_5071_, 6, v_expectedType_x3f_5047_);
lean_closure_set(v___f_5071_, 7, v___x_5070_);
return l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeLightImp(lean_box(0), v___f_5071_, v_a_5048_, v_a_5049_, v_a_5050_, v_a_5051_, v_a_5052_, v_a_5053_);
}
else
{
lean_object* v___x_5061_; lean_object* v___y_5062_; uint8_t v___y_5063_; 
lean_dec(v_expectedType_x3f_5047_);
lean_dec(v_stx_5046_);
v___x_5061_ = l_Lean_Syntax_getId(v___x_5056_);
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_toTree_processUnOp_spec__2___redArg(v___x_5056_, v___x_5061_, v_a_5048_, v_a_5049_, v_a_5050_, v_a_5051_, v_a_5052_, v_a_5053_);
v___y_5062_ = _res.v0;
v___y_5063_ = _res.v1;
}
lean_dec(v___x_5056_);
struct lean_results_1 _res = {v___y_5062_, v___y_5063_};
return _res;
}
}
else
{
uint8_t v_tag_5074_; 
lean_dec(v___x_5056_);
lean_dec(v_expectedType_x3f_5047_);
lean_dec(v_stx_5046_);
v_tag_5074_ = 1;
struct lean_results_1 _res = {v___y_5059_, v_tag_5074_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_Op_elabBinRelCore___boxed(lean_object* v_noProp_5075_, lean_object* v_stx_5076_, lean_object* v_expectedType_x3f_5077_, lean_object* v_a_5078_, lean_object* v_a_5079_, lean_object* v_a_5080_, lean_object* v_a_5081_, lean_object* v_a_5082_, lean_object* v_a_5083_, lean_object* v_a_5084_){
_start:
{
uint8_t v_noProp_boxed_5085_; lean_object* v_res_5086_; 
v_noProp_boxed_5085_ = lean_unbox(v_noProp_5075_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_Op_elabBinRelCore(v_noProp_boxed_5085_, v_stx_5076_, v_expectedType_x3f_5077_, v_a_5078_, v_a_5079_, v_a_5080_, v_a_5081_, v_a_5082_, v_a_5083_);
v_res_5086_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5086_, 0, _res.v0);
}
lean_dec(v_a_5083_);
lean_dec_ref(v_a_5082_);
lean_dec(v_a_5081_);
lean_dec_ref(v_a_5080_);
lean_dec(v_a_5079_);
lean_dec_ref(v_a_5078_);
return v_res_5086_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_Op_elabBinRel(lean_object* v_stx_5087_, lean_object* v_expectedType_x3f_5088_, lean_object* v_a_5089_, lean_object* v_a_5090_, lean_object* v_a_5091_, lean_object* v_a_5092_, lean_object* v_a_5093_, lean_object* v_a_5094_){
_start:
{
uint8_t v___x_5096_; 
v___x_5096_ = 0;
return l_Lean_Elab_Term_Op_elabBinRelCore(v___x_5096_, v_stx_5087_, v_expectedType_x3f_5088_, v_a_5089_, v_a_5090_, v_a_5091_, v_a_5092_, v_a_5093_, v_a_5094_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_Op_elabBinRel___boxed(lean_object* v_stx_5099_, lean_object* v_expectedType_x3f_5100_, lean_object* v_a_5101_, lean_object* v_a_5102_, lean_object* v_a_5103_, lean_object* v_a_5104_, lean_object* v_a_5105_, lean_object* v_a_5106_, lean_object* v_a_5107_){
_start:
{
lean_object* v_res_5108_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_Op_elabBinRel(v_stx_5099_, v_expectedType_x3f_5100_, v_a_5101_, v_a_5102_, v_a_5103_, v_a_5104_, v_a_5105_, v_a_5106_);
v_res_5108_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5108_, 0, _res.v0);
}
lean_dec(v_a_5106_);
lean_dec_ref(v_a_5105_);
lean_dec(v_a_5104_);
lean_dec_ref(v_a_5103_);
lean_dec(v_a_5102_);
lean_dec_ref(v_a_5101_);
return v_res_5108_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1(){
_start:
{
lean_object* v___x_5122_; lean_object* v___x_5123_; lean_object* v___x_5124_; lean_object* v___x_5125_; 
v___x_5122_ = l_Lean_Elab_Term_termElabAttribute;
v___x_5123_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1___closed__0));
v___x_5124_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1___closed__2));
v___x_5125_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_Op_elabBinRel___boxed), 9, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_5122_, v___x_5123_, v___x_5124_, v___x_5125_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1___boxed(lean_object* v_a_5128_){
_start:
{
lean_object* v_res_5129_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1();
v_res_5129_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5129_, 0, _res.v0);
}
return v_res_5129_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3(){
_start:
{
lean_object* v___x_5156_; lean_object* v___x_5157_; 
v___x_5156_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1___closed__2));
v___x_5157_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_5156_, v___x_5157_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___boxed(lean_object* v_a_5160_){
_start:
{
lean_object* v_res_5161_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3();
v_res_5161_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5161_, 0, _res.v0);
}
return v_res_5161_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_Op_elabBinRelNoProp(lean_object* v_stx_5162_, lean_object* v_expectedType_x3f_5163_, lean_object* v_a_5164_, lean_object* v_a_5165_, lean_object* v_a_5166_, lean_object* v_a_5167_, lean_object* v_a_5168_, lean_object* v_a_5169_){
_start:
{
uint8_t v___x_5171_; 
v___x_5171_ = 1;
return l_Lean_Elab_Term_Op_elabBinRelCore(v___x_5171_, v_stx_5162_, v_expectedType_x3f_5163_, v_a_5164_, v_a_5165_, v_a_5166_, v_a_5167_, v_a_5168_, v_a_5169_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_Op_elabBinRelNoProp___boxed(lean_object* v_stx_5174_, lean_object* v_expectedType_x3f_5175_, lean_object* v_a_5176_, lean_object* v_a_5177_, lean_object* v_a_5178_, lean_object* v_a_5179_, lean_object* v_a_5180_, lean_object* v_a_5181_, lean_object* v_a_5182_){
_start:
{
lean_object* v_res_5183_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_Op_elabBinRelNoProp(v_stx_5174_, v_expectedType_x3f_5175_, v_a_5176_, v_a_5177_, v_a_5178_, v_a_5179_, v_a_5180_, v_a_5181_);
v_res_5183_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5183_, 0, _res.v0);
}
lean_dec(v_a_5181_);
lean_dec_ref(v_a_5180_);
lean_dec(v_a_5179_);
lean_dec_ref(v_a_5178_);
lean_dec(v_a_5177_);
lean_dec_ref(v_a_5176_);
return v_res_5183_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1(){
_start:
{
lean_object* v___x_5198_; lean_object* v___x_5199_; lean_object* v___x_5200_; lean_object* v___x_5201_; 
v___x_5198_ = l_Lean_Elab_Term_termElabAttribute;
v___x_5199_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__1));
v___x_5200_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__3));
v___x_5201_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_Op_elabBinRelNoProp___boxed), 9, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_5198_, v___x_5199_, v___x_5200_, v___x_5201_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___boxed(lean_object* v_a_5204_){
_start:
{
lean_object* v_res_5205_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1();
v_res_5205_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5205_, 0, _res.v0);
}
return v_res_5205_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3(){
_start:
{
lean_object* v___x_5232_; lean_object* v___x_5233_; 
v___x_5232_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___closed__3));
v___x_5233_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_5232_, v___x_5233_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___boxed(lean_object* v_a_5236_){
_start:
{
lean_object* v_res_5237_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3();
v_res_5237_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5237_, 0, _res.v0);
}
return v_res_5237_;
}
}
static lean_object* _init_l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__1(void){
_start:
{
lean_object* v___x_5239_; lean_object* v___x_5240_; 
v___x_5239_ = ((lean_object*)(l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__0));
v___x_5240_ = l_Lean_stringToMessageData(v___x_5239_);
return v___x_5240_;
}
}
static lean_object* _init_l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__3(void){
_start:
{
lean_object* v___x_5242_; lean_object* v___x_5243_; 
v___x_5242_ = ((lean_object*)(l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__2));
v___x_5243_ = l_Lean_stringToMessageData(v___x_5242_);
return v___x_5243_;
}
}
static lean_object* _init_l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__7(void){
_start:
{
lean_object* v___x_5248_; lean_object* v___x_5249_; 
v___x_5248_ = ((lean_object*)(l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__6));
v___x_5249_ = l_Lean_stringToMessageData(v___x_5248_);
return v___x_5249_;
}
}
static lean_object* _init_l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__11(void){
_start:
{
lean_object* v___x_5254_; lean_object* v___x_5255_; 
v___x_5254_ = ((lean_object*)(l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__10));
v___x_5255_ = l_Lean_stringToMessageData(v___x_5254_);
return v___x_5255_;
}
}
static lean_object* _init_l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__13(void){
_start:
{
lean_object* v___x_5257_; lean_object* v___x_5258_; 
v___x_5257_ = ((lean_object*)(l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__12));
v___x_5258_ = l_Lean_stringToMessageData(v___x_5257_);
return v___x_5258_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_Op_elabDefaultOrNonempty(lean_object* v_stx_5259_, lean_object* v_expectedType_x3f_5260_, lean_object* v_a_5261_, lean_object* v_a_5262_, lean_object* v_a_5263_, lean_object* v_a_5264_, lean_object* v_a_5265_, lean_object* v_a_5266_){
_start:
{
lean_object* v___y_5268_; uint8_t v___y_5269_; 
lean_inc(v_expectedType_x3f_5260_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_tryPostponeIfNoneOrMVar(v_expectedType_x3f_5260_, v_a_5261_, v_a_5262_, v_a_5263_, v_a_5264_, v_a_5265_, v_a_5266_);
v___y_5268_ = _res.v0;
v___y_5269_ = _res.v1;
}
if (v___y_5269_ == 0)
{
lean_dec(v___y_5268_);
if (!lean_is_scalar(v_expectedType_x3f_5260_))
{
lean_object* v_val_5273_; lean_object* v___y_5274_; uint8_t v___y_5275_; 
v_val_5273_ = lean_ctor_get(v_expectedType_x3f_5260_, 0);
lean_inc_n(v_val_5273_, 2);
lean_dec_ref_known(v_expectedType_x3f_5260_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_mkDefault(v_val_5273_, v_a_5263_, v_a_5264_, v_a_5265_, v_a_5266_);
v___y_5274_ = _res.v0;
v___y_5275_ = _res.v1;
}
if (v___y_5275_ == 0)
{
lean_dec(v_val_5273_);
struct lean_results_1 _res = {v___y_5274_, v___y_5275_};
return _res;
}
else
{
uint8_t v___x_5276_; 
v___x_5276_ = l_Lean_Exception_isInterrupt(v___y_5274_);
if (v___x_5276_ == 0)
{
uint8_t v___x_5277_; 
lean_inc(v___y_5274_);
v___x_5277_ = l_Lean_Exception_isRuntime(v___y_5274_);
if (v___x_5277_ == 0)
{
lean_object* v___y_5278_; uint8_t v___y_5279_; 
lean_dec(v___y_5274_);
lean_inc(v_val_5273_);
{
struct lean_results_1 _res = l_Lean_Meta_mkOfNonempty(v_val_5273_, v_a_5263_, v_a_5264_, v_a_5265_, v_a_5266_);
v___y_5278_ = _res.v0;
v___y_5279_ = _res.v1;
}
if (v___y_5279_ == 0)
{
lean_dec(v_val_5273_);
struct lean_results_1 _res = {v___y_5278_, v___y_5279_};
return _res;
}
else
{
uint8_t v___x_5280_; 
v___x_5280_ = l_Lean_Exception_isInterrupt(v___y_5278_);
if (v___x_5280_ == 0)
{
uint8_t v___x_5281_; 
lean_inc(v___y_5278_);
v___x_5281_ = l_Lean_Exception_isRuntime(v___y_5278_);
if (v___x_5281_ == 0)
{
lean_object* v___x_5282_; lean_object* v___x_5283_; uint8_t v___x_5284_; 
lean_dec(v___y_5278_);
v___x_5282_ = lean_unsigned_to_nat(1u);
v___x_5283_ = l_Lean_Syntax_getArg(v_stx_5259_, v___x_5282_);
v___x_5284_ = l_Lean_Syntax_isNone(v___x_5283_);
lean_dec(v___x_5283_);
if (v___x_5284_ == 0)
{
uint8_t v___x_5285_; 
v___x_5285_ = 1;
return l_Lean_Meta_mkLabeledSorry(v_val_5273_, v___x_5284_, v___x_5285_, v_a_5263_, v_a_5264_, v_a_5265_, v_a_5266_);
}
else
{
lean_object* v___x_5288_; lean_object* v___x_5289_; lean_object* v___x_5290_; lean_object* v___x_5291_; lean_object* v___x_5292_; lean_object* v___x_5293_; lean_object* v___x_5294_; lean_object* v___x_5295_; lean_object* v___x_5296_; lean_object* v___x_5297_; lean_object* v___x_5298_; lean_object* v___x_5299_; lean_object* v___x_5300_; lean_object* v___x_5301_; lean_object* v___x_5302_; 
v___x_5288_ = lean_obj_once(&l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__3, &l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__3_once, _init_l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__3);
v___x_5289_ = ((lean_object*)(l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__5));
v___x_5290_ = l_Lean_MessageData_ofConstName(v___x_5289_, v___x_5281_);
v___x_5291_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5291_, 0, v___x_5288_);
lean_ctor_set(v___x_5291_, 1, v___x_5290_);
v___x_5292_ = lean_obj_once(&l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__7, &l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__7_once, _init_l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__7);
v___x_5293_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5293_, 0, v___x_5291_);
lean_ctor_set(v___x_5293_, 1, v___x_5292_);
v___x_5294_ = ((lean_object*)(l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__9));
v___x_5295_ = l_Lean_MessageData_ofConstName(v___x_5294_, v___x_5281_);
v___x_5296_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5296_, 0, v___x_5293_);
lean_ctor_set(v___x_5296_, 1, v___x_5295_);
v___x_5297_ = lean_obj_once(&l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__11, &l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__11_once, _init_l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__11);
v___x_5298_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5298_, 0, v___x_5296_);
lean_ctor_set(v___x_5298_, 1, v___x_5297_);
v___x_5299_ = l_Lean_indentExpr(v_val_5273_);
v___x_5300_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5300_, 0, v___x_5298_);
lean_ctor_set(v___x_5300_, 1, v___x_5299_);
v___x_5301_ = lean_obj_once(&l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__13, &l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__13_once, _init_l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__13);
v___x_5302_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5302_, 0, v___x_5300_);
lean_ctor_set(v___x_5302_, 1, v___x_5301_);
return l_Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0___redArg(v___x_5302_, v_a_5261_, v_a_5262_, v_a_5263_, v_a_5264_, v_a_5265_, v_a_5266_);
}
}
else
{
lean_dec(v_val_5273_);
struct lean_results_1 _res = {v___y_5278_, v___y_5279_};
return _res;
}
}
else
{
lean_dec(v_val_5273_);
struct lean_results_1 _res = {v___y_5278_, v___y_5279_};
return _res;
}
}
}
else
{
lean_dec(v_val_5273_);
struct lean_results_1 _res = {v___y_5274_, v___y_5275_};
return _res;
}
}
else
{
lean_dec(v_val_5273_);
struct lean_results_1 _res = {v___y_5274_, v___y_5275_};
return _res;
}
}
}
else
{
lean_object* v___x_5270_; 
v___x_5270_ = lean_obj_once(&l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__1, &l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__1_once, _init_l_Lean_Elab_Term_Op_elabDefaultOrNonempty___closed__1);
return l_Lean_throwError___at___00__private_Lean_Elab_Extra_0__Lean_Elab_Term_getMonadForIn_spec__0___redArg(v___x_5270_, v_a_5261_, v_a_5262_, v_a_5263_, v_a_5264_, v_a_5265_, v_a_5266_);
}
}
else
{
uint8_t v_tag_5305_; 
lean_dec(v_expectedType_x3f_5260_);
v_tag_5305_ = 1;
struct lean_results_1 _res = {v___y_5268_, v_tag_5305_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_Op_elabDefaultOrNonempty___boxed(lean_object* v_stx_5306_, lean_object* v_expectedType_x3f_5307_, lean_object* v_a_5308_, lean_object* v_a_5309_, lean_object* v_a_5310_, lean_object* v_a_5311_, lean_object* v_a_5312_, lean_object* v_a_5313_, lean_object* v_a_5314_){
_start:
{
lean_object* v_res_5315_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_Op_elabDefaultOrNonempty(v_stx_5306_, v_expectedType_x3f_5307_, v_a_5308_, v_a_5309_, v_a_5310_, v_a_5311_, v_a_5312_, v_a_5313_);
v_res_5315_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5315_, 0, _res.v0);
}
lean_dec(v_a_5313_);
lean_dec_ref(v_a_5312_);
lean_dec(v_a_5311_);
lean_dec_ref(v_a_5310_);
lean_dec(v_a_5309_);
lean_dec_ref(v_a_5308_);
lean_dec(v_stx_5306_);
return v_res_5315_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1(){
_start:
{
lean_object* v___x_5330_; lean_object* v___x_5331_; lean_object* v___x_5332_; lean_object* v___x_5333_; 
v___x_5330_ = l_Lean_Elab_Term_termElabAttribute;
v___x_5331_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__1));
v___x_5332_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__3));
v___x_5333_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_Op_elabDefaultOrNonempty___boxed), 9, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_5330_, v___x_5331_, v___x_5332_, v___x_5333_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___boxed(lean_object* v_a_5336_){
_start:
{
lean_object* v_res_5337_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1();
v_res_5337_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5337_, 0, _res.v0);
}
return v_res_5337_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3(){
_start:
{
lean_object* v___x_5364_; lean_object* v___x_5365_; 
v___x_5364_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___closed__3));
v___x_5365_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_5364_, v___x_5365_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___boxed(lean_object* v_a_5368_){
_start:
{
lean_object* v_res_5369_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3();
v_res_5369_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5369_, 0, _res.v0);
}
return v_res_5369_;
}
}
static lean_object* _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__18_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5416_; lean_object* v___x_5417_; lean_object* v___x_5418_; 
v___x_5416_ = lean_unsigned_to_nat(2859506122u);
v___x_5417_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__17_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_));
v___x_5418_ = l_Lean_Name_num___override(v___x_5417_, v___x_5416_);
return v___x_5418_;
}
}
static lean_object* _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__20_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5420_; lean_object* v___x_5421_; lean_object* v___x_5422_; 
v___x_5420_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__19_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_));
v___x_5421_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__18_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__18_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__18_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_);
v___x_5422_ = l_Lean_Name_str___override(v___x_5421_, v___x_5420_);
return v___x_5422_;
}
}
static lean_object* _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__22_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5424_; lean_object* v___x_5425_; lean_object* v___x_5426_; 
v___x_5424_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__21_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_));
v___x_5425_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__20_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__20_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__20_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_);
v___x_5426_ = l_Lean_Name_str___override(v___x_5425_, v___x_5424_);
return v___x_5426_;
}
}
static lean_object* _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__23_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5427_; lean_object* v___x_5428_; lean_object* v___x_5429_; 
v___x_5427_ = lean_unsigned_to_nat(2u);
v___x_5428_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__22_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__22_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__22_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_);
v___x_5429_ = l_Lean_Name_num___override(v___x_5428_, v___x_5427_);
return v___x_5429_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_5431_; uint8_t v___x_5432_; lean_object* v___x_5433_; lean_object* v___y_5434_; uint8_t v___y_5435_; 
v___x_5431_ = ((lean_object*)(l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_analyze_go___closed__0));
v___x_5432_ = 0;
v___x_5433_ = lean_obj_once(&l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__23_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_, &l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__23_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2__once, _init_l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn___closed__23_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_);
{
struct lean_results_1 _res = l_Lean_registerTraceClass(v___x_5431_, v___x_5432_, v___x_5433_);
v___y_5434_ = _res.v0;
v___y_5435_ = _res.v1;
}
if (v___y_5435_ == 0)
{
lean_object* v___x_5436_; 
lean_dec(v___y_5434_);
v___x_5436_ = ((lean_object*)(l_Lean_Elab_Term_Op_elabBinRelCore___lam__1___closed__1));
return l_Lean_registerTraceClass(v___x_5436_, v___x_5432_, v___x_5433_);
}
else
{
struct lean_results_1 _res = {v___y_5434_, v___y_5435_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2____boxed(lean_object* v_a_5439_){
_start:
{
lean_object* v_res_5440_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2_();
v_res_5440_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5440_, 0, _res.v0);
}
return v_res_5440_;
}
}
lean_object* runtime_initialize_Lean_Elab_App(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_BuiltinNotation(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Extra(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_App(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_BuiltinNotation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn___regBuiltin_Lean_Elab_Term_elabForIn_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabForIn_x27___regBuiltin_Lean_Elab_Term_elabForIn_x27_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_elabListLitAux___regBuiltin_Lean_Elab_Term_elabListLitAux__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOp___regBuiltin_Lean_Elab_Term_Op_elabBinOp_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinOpLazy___regBuiltin_Lean_Elab_Term_Op_elabBinOpLazy_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabLeftact___regBuiltin_Lean_Elab_Term_Op_elabLeftact_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabRightact___regBuiltin_Lean_Elab_Term_Op_elabRightact_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabUnOp___regBuiltin_Lean_Elab_Term_Op_elabUnOp_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRel___regBuiltin_Lean_Elab_Term_Op_elabBinRel_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabBinRelNoProp___regBuiltin_Lean_Elab_Term_Op_elabBinRelNoProp_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_elabDefaultOrNonempty___regBuiltin_Lean_Elab_Term_Op_elabDefaultOrNonempty_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Extra_0__Lean_Elab_Term_Op_initFn_00___x40_Lean_Elab_Extra_2859506122____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Extra(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_App(uint8_t builtin);
lean_object* initialize_Lean_Elab_BuiltinNotation(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Extra(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_App(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_BuiltinNotation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Extra(builtin);
}
#ifdef __cplusplus
}
#endif
