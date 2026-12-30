// Lean compiler output
// Module: Lean.Meta.Tactic.TryThis
// Imports: import Lean.Server.CodeActions import Lean.Meta.Tactic.ExposeNames public import Lean.Widget.UserWidget meta import Lean.Widget.UserWidget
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
extern lean_object* l_Lean_maxRecDepth;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_PrettyPrinter_delab(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
extern lean_object* l_Lean_pp_mvars_anonymous;
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_withExposedNames___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_pp_mvars;
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Tactic_TryThis_instImpl_00___x40_Lean_Meta_TryThis_3141183573____hygCtx___hyg_10_;
lean_object* l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getRange_x3f(lean_object*, uint8_t);
lean_object* l_Lean_FileMap_utf8RangeToLspRange(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Server_FileWorker_EditableDocument_versionedIdentifier(lean_object*);
lean_object* l_Lean_Lsp_WorkspaceEdit_ofTextEdit(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Server_Snapshots_Snapshot_infoTree(lean_object*);
lean_object* l_Lean_Elab_InfoTree_foldInfo___redArg(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_indentD(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_saveState___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_SavedState_restore___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_evalTactic___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_withoutRecover___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_withoutErrToSorryImp___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_getMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_PrettyPrinter_ppExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
struct lean_results_1 l_Lean_Meta_getMVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_MessageData_nil;
struct lean_results_1 l_Lean_Meta_Hint_mkSuggestionsMessage(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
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
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
extern lean_object* l_Lean_Meta_Hint_textInsertionWidget;
struct lean_results_1 l_Lean_Widget_addBuiltinModule(lean_object*, lean_object*);
lean_object* l_Array_mkArray0___redArg();
lean_object* l_Lean_mkIdent(lean_object*);
lean_object* l_Lean_Syntax_node5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Hint_tryThisDiffWidget;
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
uint8_t l_Lean_Expr_isConst(lean_object*);
lean_object* l_Lean_MessageData_ofConst(lean_object*);
lean_object* l_Lean_MessageData_joinSep(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_sbracket(lean_object*);
lean_object* l_Lean_Syntax_SepArray_ofElems(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Server_addBuiltinCodeActionProvider(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Hint"};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "tryThisDiffWidget"};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(141, 179, 88, 64, 208, 112, 210, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__4_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(174, 189, 209, 40, 106, 230, 251, 8)}};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___boxed(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_textInsertionWidget___regBuiltin_Lean_Meta_Hint_textInsertionWidget__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "textInsertionWidget"};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_textInsertionWidget___regBuiltin_Lean_Meta_Hint_textInsertionWidget__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_textInsertionWidget___regBuiltin_Lean_Meta_Hint_textInsertionWidget__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_textInsertionWidget___regBuiltin_Lean_Meta_Hint_textInsertionWidget__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_textInsertionWidget___regBuiltin_Lean_Meta_Hint_textInsertionWidget__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_textInsertionWidget___regBuiltin_Lean_Meta_Hint_textInsertionWidget__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_textInsertionWidget___regBuiltin_Lean_Meta_Hint_textInsertionWidget__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_textInsertionWidget___regBuiltin_Lean_Meta_Hint_textInsertionWidget__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(141, 179, 88, 64, 208, 112, 210, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_textInsertionWidget___regBuiltin_Lean_Meta_Hint_textInsertionWidget__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_textInsertionWidget___regBuiltin_Lean_Meta_Hint_textInsertionWidget__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_textInsertionWidget___regBuiltin_Lean_Meta_Hint_textInsertionWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(137, 84, 167, 88, 42, 220, 7, 88)}};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_textInsertionWidget___regBuiltin_Lean_Meta_Hint_textInsertionWidget__1___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_textInsertionWidget___regBuiltin_Lean_Meta_Hint_textInsertionWidget__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_textInsertionWidget___regBuiltin_Lean_Meta_Hint_textInsertionWidget__1();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_textInsertionWidget___regBuiltin_Lean_Meta_Hint_textInsertionWidget__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_readDoc___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_readDoc___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "quickfix"};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___lam__0___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__1_value),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__2_value),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__3_value),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(195, 68, 87, 56, 63, 220, 109, 253)}};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "TryThis"};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__5_value),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(99, 126, 27, 202, 77, 92, 28, 164)}};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__7_value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(46, 88, 15, 193, 232, 241, 126, 15)}};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__8_value),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(87, 141, 110, 144, 48, 21, 53, 247)}};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__9_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__9_value),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(7, 239, 242, 38, 18, 148, 146, 217)}};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__10_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__10_value),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(134, 113, 30, 192, 80, 214, 160, 233)}};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__11_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__11_value),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(186, 76, 189, 244, 199, 127, 157, 237)}};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__12_value;
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "tryThisProvider"};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__13_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__12_value),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__13_value),LEAN_SCALAR_PTR_LITERAL(81, 41, 66, 117, 61, 224, 165, 238)}};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__14_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__1_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__1_spec__1___closed__0 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__1_spec__1___closed__0_value;
static const lean_ctor_object l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__1_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__1_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__1_spec__1___closed__1 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__1_spec__1___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__1_spec__1(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__1(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax___closed__0;
static lean_once_cell_t l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax___closed__1;
static lean_once_cell_t l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSuggestion_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSuggestion_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_TryThis_delabToRefinableSuggestion___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_delabToRefinableSuggestion___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_delabToRefinableSuggestion___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_delabToRefinableSuggestion___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_TryThis_delabToRefinableSuggestion___closed__0_value),LEAN_SCALAR_PTR_LITERAL(187, 230, 181, 162, 253, 146, 122, 119)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_delabToRefinableSuggestion___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_delabToRefinableSuggestion___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_TryThis_delabToRefinableSuggestion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_TryThis_delabToRefinableSuggestion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0___closed__5_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addSuggestion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_TryThis_addSuggestion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Meta_Tactic_TryThis_addSuggestions_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Meta_Tactic_TryThis_addSuggestions_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Meta_Tactic_TryThis_addSuggestions_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Meta_Tactic_TryThis_addSuggestions_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addSuggestions_spec__0(lean_object*, uint8_t, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addSuggestions_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addSuggestions___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "No suggestions available"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addSuggestions___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addSuggestions___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Tactic_TryThis_addSuggestions___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_TryThis_addSuggestions___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addSuggestions___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_TryThis_addSuggestions___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addSuggestions(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_TryThis_addSuggestions___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Meta_Tactic_TryThis_addSuggestions_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Meta_Tactic_TryThis_addSuggestions_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Meta_Tactic_TryThis_addSuggestions_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Meta_Tactic_TryThis_addSuggestions_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Tactic did not produce expected goal"};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_TryThis_isValidTactic(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_TryThis_isValidTactic___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "paren"};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__1_value),LEAN_SCALAR_PTR_LITERAL(117, 253, 122, 28, 77, 248, 149, 120)}};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__5_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__4_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__7_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__7_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__6_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__7_value;
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__8_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__9_value;
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "exposeNames"};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__10_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__11_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__11_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__11_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__10_value),LEAN_SCALAR_PTR_LITERAL(5, 159, 188, 156, 89, 121, 163, 161)}};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__11_value;
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "expose_names"};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__12_value;
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ";"};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__13_value;
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__14_value;
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "(expose_names; "};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__15 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__15_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__16;
static lean_once_cell_t l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__17;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "found "};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg___closed__1;
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = ", but the corresponding tactic failed:"};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg___closed__3;
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 163, .m_capacity = 163, .m_length = 162, .m_data = "\n\nIt may be possible to correct this proof by adding type annotations, explicitly specifying implicit arguments, or eliminating unnecessary function abstractions."};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg___closed__5;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "exact "};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__1;
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "refine "};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__3;
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "exact"};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__5_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(108, 106, 111, 83, 219, 207, 32, 208)}};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "refine"};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__7_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__7_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__6_value),LEAN_SCALAR_PTR_LITERAL(49, 130, 130, 160, 131, 48, 178, 245)}};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__7_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 6, .m_data = "\n-- ⊢ "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore_spec__0___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore_spec__0___redArg___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "proof"};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__1;
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "tactic"};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__2_value),LEAN_SCALAR_PTR_LITERAL(99, 76, 33, 121, 85, 143, 17, 224)}};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "\n-- Remaining subgoals:"};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "a "};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__5_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__6;
static const lean_string_object l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "partial "};
static const lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__7_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Tactic_TryThis_addExactSuggestion_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Tactic_TryThis_addExactSuggestion_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Tactic_TryThis_addExactSuggestion_spec__0_spec__0(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Tactic_TryThis_addExactSuggestion_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logInfo___at___00Lean_Meta_Tactic_TryThis_addExactSuggestion_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logInfo___at___00Lean_Meta_Tactic_TryThis_addExactSuggestion_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addExactSuggestion___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Try this:"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addExactSuggestion___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addExactSuggestion___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addExactSuggestion(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_TryThis_addExactSuggestion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Tactic_TryThis_addExactSuggestion_spec__0_spec__0_spec__1(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Tactic_TryThis_addExactSuggestion_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_TryThis_addExactSuggestions_spec__1___redArg(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_TryThis_addExactSuggestions_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addExactSuggestions_spec__0(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addExactSuggestions_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_TryThis_addExactSuggestions_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_TryThis_addExactSuggestions_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_Tactic_TryThis_addExactSuggestions___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addExactSuggestions___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addExactSuggestions___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addExactSuggestions___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addExactSuggestions___closed__0_value),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addExactSuggestions___closed__0_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addExactSuggestions___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addExactSuggestions___closed__1_value;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addExactSuggestions___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "Try these:"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addExactSuggestions___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addExactSuggestions___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addExactSuggestions(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_TryThis_addExactSuggestions___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_TryThis_addExactSuggestions_spec__1(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_TryThis_addExactSuggestions_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addTermSuggestion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_TryThis_addTermSuggestion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addTermSuggestions_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addTermSuggestions_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addTermSuggestions(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_TryThis_addTermSuggestions___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "tacticLet__"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__1_value_aux_2),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(34, 155, 119, 159, 57, 105, 185, 247)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__1_value;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "let"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__2_value;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__3 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__3_value;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "letConfig"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__4 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__5_value_aux_2),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(5, 186, 227, 151, 19, 40, 136, 241)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__5 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__5_value;
static lean_once_cell_t l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__6;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "letDecl"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__7 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__7_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__8_value_aux_1),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__8_value_aux_2),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__7_value),LEAN_SCALAR_PTR_LITERAL(61, 47, 121, 206, 37, 68, 134, 111)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__8 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__8_value;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "letIdDecl"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__9 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__9_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__10_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__10_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__10_value_aux_1),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__10_value_aux_2),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__9_value),LEAN_SCALAR_PTR_LITERAL(82, 96, 243, 36, 251, 209, 136, 237)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__10 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__10_value;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "letId"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__11 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__11_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__12_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__12_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__12_value_aux_1),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__12_value_aux_2),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__11_value),LEAN_SCALAR_PTR_LITERAL(67, 92, 92, 51, 38, 250, 60, 190)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__12 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__12_value;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ":="};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__13 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__13_value;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "let "};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__14 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__14_value;
static lean_once_cell_t l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__15;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__16 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__16_value;
static lean_once_cell_t l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__17;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "typeSpec"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__18 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__18_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__19_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__19_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__19_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__19_value_aux_1),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__19_value_aux_2),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__18_value),LEAN_SCALAR_PTR_LITERAL(77, 126, 241, 117, 174, 189, 108, 62)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__19 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__19_value;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__20 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__20_value;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " : "};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__21 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__21_value;
static lean_once_cell_t l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__22;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__23 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__23_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__23_value),LEAN_SCALAR_PTR_LITERAL(168, 60, 211, 188, 58, 220, 100, 184)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__24 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__24_value;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "tacticHave__"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__25 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__25_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__26_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__26_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__26_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__26_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__26_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__26_value_aux_2),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__25_value),LEAN_SCALAR_PTR_LITERAL(57, 244, 114, 225, 1, 158, 79, 25)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__26 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__26_value;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "have"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__27 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__27_value;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "hygieneInfo"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__28 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__28_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__28_value),LEAN_SCALAR_PTR_LITERAL(27, 64, 36, 144, 170, 151, 255, 136)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__29 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__29_value;
static lean_once_cell_t l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__30;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__31_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__31_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__31_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__31_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__31_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(7, 212, 55, 101, 104, 194, 19, 213)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__31_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(207, 55, 191, 109, 224, 169, 145, 115)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__31 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__31_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__31_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__32 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__32_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__33_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__33_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__33 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__33_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__33_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__34 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__34_value;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "PrettyPrinter"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__35 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__35_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__36_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__36_value_aux_0),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__35_value),LEAN_SCALAR_PTR_LITERAL(120, 167, 117, 148, 131, 202, 42, 4)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__36 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__36_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__36_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__37 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__37_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__38_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__38_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__38_value_aux_0),((lean_object*)&l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__38_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__38 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__38_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__38_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__39 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__39_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__40_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__40_value_aux_0),((lean_object*)&l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__40 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__40_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__40_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__41 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__41_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__42 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__42_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__42_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__43 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__43_value;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Server"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__44 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__44_value;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "RequestM"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__45 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__45_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__46_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__46_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__46_value_aux_0),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__44_value),LEAN_SCALAR_PTR_LITERAL(251, 1, 140, 35, 91, 244, 83, 213)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__46_value_aux_1),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__45_value),LEAN_SCALAR_PTR_LITERAL(184, 87, 7, 59, 37, 78, 138, 49)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__46 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__46_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__46_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__47 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__47_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__48_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__48_value_aux_0),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__44_value),LEAN_SCALAR_PTR_LITERAL(251, 1, 140, 35, 91, 244, 83, 213)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__48 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__48_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__48_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__49 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__49_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__50_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__50_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__50_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__50_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__50_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(7, 212, 55, 101, 104, 194, 19, 213)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__50 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__50_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__51_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__50_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__51 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__51_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__52_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__43_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__52 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__52_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__53_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__41_value),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__52_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__53 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__53_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__41_value),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__53_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__54 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__54_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__55_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__51_value),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__54_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__55 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__55_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__56_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__39_value),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__55_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__56 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__56_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__57_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__39_value),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__56_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__57 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__57_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__58_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__37_value),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__57_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__58 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__58_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__59_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__37_value),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__58_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__59 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__59_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__60_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__34_value),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__59_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__60 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__60_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__61_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__34_value),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__60_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__61 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__61_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__62_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__49_value),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__61_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__62 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__62_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__63_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__49_value),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__62_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__63 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__63_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__64_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__47_value),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__63_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__64 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__64_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__65_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__47_value),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__64_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__65 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__65_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__66_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__43_value),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__65_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__66 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__66_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__67_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__41_value),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__66_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__67 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__67_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__68_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__41_value),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__67_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__68 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__68_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__69_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__41_value),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__68_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__69 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__69_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__70_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__39_value),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__69_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__70 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__70_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__71_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__39_value),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__70_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__71 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__71_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__72_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__39_value),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__71_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__72 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__72_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__73_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__37_value),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__72_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__73 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__73_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__74_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__37_value),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__73_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__74 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__74_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__75_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__37_value),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__74_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__75 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__75_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__76_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__34_value),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__75_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__76 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__76_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__77_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__34_value),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__76_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__77 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__77_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__78_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__34_value),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__77_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__78 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__78_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__79_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__32_value),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__78_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__79 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__79_value;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__80_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "have : "};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__80 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__80_value;
static lean_once_cell_t l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__81_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__81;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__82_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "have "};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__82 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__82_value;
static lean_once_cell_t l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__83_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__83;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__84_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "have := "};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__84 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__84_value;
static lean_once_cell_t l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__85_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__85;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "a proof"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___closed__0_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___closed__1_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addHaveSuggestion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_mapTR_loop___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 2, .m_data = "← "};
static const lean_object* l_List_mapTR_loop___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__1___closed__0 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__1(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "rwRule"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__0___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__0___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__0___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__0___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__0___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__0___closed__1_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(163, 12, 102, 31, 194, 63, 248, 122)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__0___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "←"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "\n-- no goals"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__1;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "\n-- "};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__3;
static lean_once_cell_t l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__4;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__5 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__5_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__6 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__6_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__7 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__7_value;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "rw "};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__8 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__8_value;
static lean_once_cell_t l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__9;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " at "};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__10 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__10_value;
static lean_once_cell_t l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__11;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__12 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__12_value;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "rwSeq"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__13 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__13_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__14_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__14_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__14_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__14_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__14_value_aux_2),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__13_value),LEAN_SCALAR_PTR_LITERAL(50, 16, 185, 246, 153, 187, 181, 153)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__14 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__14_value;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "rw"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__15 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__15_value;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__16 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__16_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__17_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__17_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__17_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__17_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__17_value_aux_2),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__16_value),LEAN_SCALAR_PTR_LITERAL(137, 208, 10, 74, 108, 50, 106, 48)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__17 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__17_value;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "rwRuleSeq"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__18 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__18_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__19_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__19_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__19_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__19_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__19_value_aux_2),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__18_value),LEAN_SCALAR_PTR_LITERAL(170, 212, 96, 120, 212, 17, 101, 100)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__19 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__19_value;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__20 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__20_value;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__21 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__21_value;
static const lean_array_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__22 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__22_value;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "location"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__23 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__23_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__24_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__24_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__24_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__24_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__24_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__24_value_aux_2),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__23_value),LEAN_SCALAR_PTR_LITERAL(124, 82, 43, 228, 241, 102, 135, 24)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__24 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__24_value;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "at"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__25 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__25_value;
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "locationHyp"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__26 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__26_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__27_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__27_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__27_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__27_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__27_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__27_value_aux_2),((lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__26_value),LEAN_SCALAR_PTR_LITERAL(229, 146, 67, 234, 45, 36, 143, 176)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__27 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__27_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "an applicable rewrite lemma"};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___closed__0_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___closed__1_value)}};
static const lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1(){
_start:
{
lean_object* v___x_11_; lean_object* v___x_12_; 
v___x_11_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___closed__4));
v___x_12_ = l_Lean_Meta_Hint_tryThisDiffWidget;
return l_Lean_Widget_addBuiltinModule(v___x_11_, v___x_12_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___boxed(lean_object* v_a_15_){
_start:
{
lean_object* v_res_16_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1();
v_res_16_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_16_, 0, _res.v0);
}
return v_res_16_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_textInsertionWidget___regBuiltin_Lean_Meta_Hint_textInsertionWidget__1(){
_start:
{
lean_object* v___x_24_; lean_object* v___x_25_; 
v___x_24_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_textInsertionWidget___regBuiltin_Lean_Meta_Hint_textInsertionWidget__1___closed__1));
v___x_25_ = l_Lean_Meta_Hint_textInsertionWidget;
return l_Lean_Widget_addBuiltinModule(v___x_24_, v___x_25_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_textInsertionWidget___regBuiltin_Lean_Meta_Hint_textInsertionWidget__1___boxed(lean_object* v_a_28_){
_start:
{
lean_object* v_res_29_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_textInsertionWidget___regBuiltin_Lean_Meta_Hint_textInsertionWidget__1();
v_res_29_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_29_, 0, _res.v0);
}
return v_res_29_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_readDoc___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider_spec__0(lean_object* v___y_30_){
_start:
{
lean_object* v_doc_32_; uint8_t v_tag_33_; 
v_doc_32_ = lean_ctor_get(v___y_30_, 1);
v_tag_33_ = 0;
lean_inc_ref(v_doc_32_);
struct lean_results_1 _res = {v_doc_32_, v_tag_33_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_readDoc___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider_spec__0___boxed(lean_object* v___y_34_, lean_object* v___y_35_){
_start:
{
lean_object* v_res_36_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_readDoc___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider_spec__0(v___y_34_);
v_res_36_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_36_, 0, _res.v0);
}
lean_dec_ref(v___y_34_);
return v_res_36_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___lam__0(lean_object* v___x_40_, lean_object* v_a_41_, lean_object* v_params_42_, lean_object* v___ctx_43_, lean_object* v_info_44_, lean_object* v_result_45_){
_start:
{
if (lean_ptr_tag(v_info_44_) == 10)
{
lean_object* v_i_46_; lean_object* v_stx_47_; lean_object* v_value_48_; lean_object* v___x_49_; 
v_i_46_ = lean_ctor_get(v_info_44_, 0);
v_stx_47_ = lean_ctor_get(v_i_46_, 0);
v_value_48_ = lean_ctor_get(v_i_46_, 1);
v___x_49_ = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(v_value_48_, v___x_40_);
if (lean_obj_tag(v___x_49_) == 1)
{
lean_object* v_val_50_; lean_object* v_edit_51_; lean_object* v_codeActionTitle_52_; uint8_t v___x_53_; lean_object* v___x_54_; 
v_val_50_ = lean_ctor_get(v___x_49_, 0);
lean_inc(v_val_50_);
lean_dec_ref_known(v___x_49_, 1);
v_edit_51_ = lean_ctor_get(v_val_50_, 0);
lean_inc_ref(v_edit_51_);
v_codeActionTitle_52_ = lean_ctor_get(v_val_50_, 1);
lean_inc_ref(v_codeActionTitle_52_);
lean_dec(v_val_50_);
v___x_53_ = 0;
v___x_54_ = l_Lean_Syntax_getRange_x3f(v_stx_47_, v___x_53_);
if (lean_obj_tag(v___x_54_) == 1)
{
lean_object* v_toEditableDocumentCore_55_; lean_object* v_meta_56_; lean_object* v_val_57_; lean_object* v___x_59_; uint8_t v_isShared_60_; uint8_t v_isSharedCheck_91_; 
v_toEditableDocumentCore_55_ = lean_ctor_get(v_a_41_, 0);
v_meta_56_ = lean_ctor_get(v_toEditableDocumentCore_55_, 0);
v_val_57_ = lean_ctor_get(v___x_54_, 0);
v_isSharedCheck_91_ = !lean_is_exclusive(v___x_54_);
if (v_isSharedCheck_91_ == 0)
{
v___x_59_ = v___x_54_;
v_isShared_60_ = v_isSharedCheck_91_;
goto v_resetjp_58_;
}
else
{
lean_inc(v_val_57_);
lean_dec(v___x_54_);
v___x_59_ = lean_box(0);
v_isShared_60_ = v_isSharedCheck_91_;
goto v_resetjp_58_;
}
v_resetjp_58_:
{
lean_object* v_text_61_; lean_object* v___x_62_; lean_object* v_start_63_; lean_object* v_range_64_; lean_object* v_end_65_; lean_object* v_end_66_; lean_object* v_line_67_; lean_object* v_start_68_; lean_object* v_line_69_; uint8_t v___x_70_; 
v_text_61_ = lean_ctor_get(v_meta_56_, 3);
lean_inc_ref(v_text_61_);
v___x_62_ = l_Lean_FileMap_utf8RangeToLspRange(v_text_61_, v_val_57_);
v_start_63_ = lean_ctor_get(v___x_62_, 0);
lean_inc_ref(v_start_63_);
v_range_64_ = lean_ctor_get(v_params_42_, 3);
v_end_65_ = lean_ctor_get(v_range_64_, 1);
v_end_66_ = lean_ctor_get(v___x_62_, 1);
lean_inc_ref(v_end_66_);
lean_dec_ref(v___x_62_);
v_line_67_ = lean_ctor_get(v_start_63_, 0);
lean_inc(v_line_67_);
lean_dec_ref(v_start_63_);
v_start_68_ = lean_ctor_get(v_range_64_, 0);
v_line_69_ = lean_ctor_get(v_end_65_, 0);
v___x_70_ = lean_nat_dec_le(v_line_67_, v_line_69_);
lean_dec(v_line_67_);
if (v___x_70_ == 0)
{
lean_dec_ref(v_end_66_);
lean_del_object(v___x_59_);
lean_dec_ref(v_codeActionTitle_52_);
lean_dec_ref(v_edit_51_);
lean_dec_ref(v_a_41_);
return v_result_45_;
}
else
{
lean_object* v_line_71_; lean_object* v_line_72_; lean_object* v___x_74_; uint8_t v_isShared_75_; uint8_t v_isSharedCheck_89_; 
v_line_71_ = lean_ctor_get(v_start_68_, 0);
v_line_72_ = lean_ctor_get(v_end_66_, 0);
v_isSharedCheck_89_ = !lean_is_exclusive(v_end_66_);
if (v_isSharedCheck_89_ == 0)
{
lean_object* v_unused_90_; 
v_unused_90_ = lean_ctor_get(v_end_66_, 1);
lean_dec(v_unused_90_);
v___x_74_ = v_end_66_;
v_isShared_75_ = v_isSharedCheck_89_;
goto v_resetjp_73_;
}
else
{
lean_inc(v_line_72_);
lean_dec(v_end_66_);
v___x_74_ = lean_box(0);
v_isShared_75_ = v_isSharedCheck_89_;
goto v_resetjp_73_;
}
v_resetjp_73_:
{
uint8_t v___x_76_; 
v___x_76_ = lean_nat_dec_le(v_line_71_, v_line_72_);
lean_dec(v_line_72_);
if (v___x_76_ == 0)
{
lean_del_object(v___x_74_);
lean_del_object(v___x_59_);
lean_dec_ref(v_codeActionTitle_52_);
lean_dec_ref(v_edit_51_);
lean_dec_ref(v_a_41_);
return v_result_45_;
}
else
{
lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_82_; 
v___x_77_ = lean_box(0);
v___x_78_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___lam__0___closed__1));
v___x_79_ = l_Lean_Server_FileWorker_EditableDocument_versionedIdentifier(v_a_41_);
v___x_80_ = l_Lean_Lsp_WorkspaceEdit_ofTextEdit(v___x_79_, v_edit_51_);
if (v_isShared_60_ == 0)
{
lean_ctor_set(v___x_59_, 0, v___x_80_);
v___x_82_ = v___x_59_;
goto v_reusejp_81_;
}
else
{
lean_object* v_reuseFailAlloc_88_; 
v_reuseFailAlloc_88_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_88_, 0, v___x_80_);
v___x_82_ = v_reuseFailAlloc_88_;
goto v_reusejp_81_;
}
v_reusejp_81_:
{
lean_object* v___x_83_; lean_object* v___x_85_; 
v___x_83_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_83_, 0, v___x_77_);
lean_ctor_set(v___x_83_, 1, v___x_77_);
lean_ctor_set(v___x_83_, 2, v_codeActionTitle_52_);
lean_ctor_set(v___x_83_, 3, v___x_78_);
lean_ctor_set(v___x_83_, 4, v___x_77_);
lean_ctor_set(v___x_83_, 5, v___x_77_);
lean_ctor_set(v___x_83_, 6, v___x_77_);
lean_ctor_set(v___x_83_, 7, v___x_82_);
lean_ctor_set(v___x_83_, 8, v___x_77_);
lean_ctor_set(v___x_83_, 9, v___x_77_);
if (v_isShared_75_ == 0)
{
lean_ctor_set(v___x_74_, 1, v___x_77_);
lean_ctor_set(v___x_74_, 0, v___x_83_);
v___x_85_ = v___x_74_;
goto v_reusejp_84_;
}
else
{
lean_object* v_reuseFailAlloc_87_; 
v_reuseFailAlloc_87_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_87_, 0, v___x_83_);
lean_ctor_set(v_reuseFailAlloc_87_, 1, v___x_77_);
v___x_85_ = v_reuseFailAlloc_87_;
goto v_reusejp_84_;
}
v_reusejp_84_:
{
lean_object* v___x_86_; 
v___x_86_ = lean_array_push(v_result_45_, v___x_85_);
return v___x_86_;
}
}
}
}
}
}
}
else
{
lean_dec(v___x_54_);
lean_dec_ref(v_codeActionTitle_52_);
lean_dec_ref(v_edit_51_);
lean_dec_ref(v_a_41_);
return v_result_45_;
}
}
else
{
lean_dec(v___x_49_);
lean_dec_ref(v_a_41_);
return v_result_45_;
}
}
else
{
lean_dec_ref(v_a_41_);
return v_result_45_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___lam__0___boxed(lean_object* v___x_92_, lean_object* v_a_93_, lean_object* v_params_94_, lean_object* v___ctx_95_, lean_object* v_info_96_, lean_object* v_result_97_){
_start:
{
lean_object* v_res_98_; 
v_res_98_ = l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___lam__0(v___x_92_, v_a_93_, v_params_94_, v___ctx_95_, v_info_96_, v_result_97_);
lean_dec_ref(v_info_96_);
lean_dec_ref(v___ctx_95_);
lean_dec_ref(v_params_94_);
lean_dec(v___x_92_);
return v_res_98_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider(lean_object* v_params_101_, lean_object* v_snap_102_, lean_object* v_a_103_){
_start:
{
lean_object* v___x_105_; lean_object* v___y_106_; uint8_t v___y_107_; lean_object* v___f_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; uint8_t v_tag_112_; 
v___x_105_ = l_Lean_Meta_Tactic_TryThis_instImpl_00___x40_Lean_Meta_TryThis_3141183573____hygCtx___hyg_10_;
{
struct lean_results_1 _res = l_Lean_Server_RequestM_readDoc___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider_spec__0(v_a_103_);
v___y_106_ = _res.v0;
v___y_107_ = _res.v1;
}
v___f_108_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___lam__0___boxed), 6, 3);
lean_closure_set(v___f_108_, 0, v___x_105_);
lean_closure_set(v___f_108_, 1, v___y_106_);
lean_closure_set(v___f_108_, 2, v_params_101_);
v___x_109_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___closed__0));
v___x_110_ = l_Lean_Server_Snapshots_Snapshot_infoTree(v_snap_102_);
v___x_111_ = l_Lean_Elab_InfoTree_foldInfo___redArg(v___f_108_, v___x_109_, v___x_110_);
v_tag_112_ = 0;
struct lean_results_1 _res = {v___x_111_, v_tag_112_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___boxed(lean_object* v_params_113_, lean_object* v_snap_114_, lean_object* v_a_115_, lean_object* v_a_116_){
_start:
{
lean_object* v_res_117_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider(v_params_113_, v_snap_114_, v_a_115_);
v_res_117_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_117_, 0, _res.v0);
}
lean_dec_ref(v_a_115_);
return v_res_117_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1(){
_start:
{
lean_object* v___x_156_; lean_object* v___x_157_; 
v___x_156_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__14));
v___x_157_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___boxed), 4, 0);
return l_Lean_Server_addBuiltinCodeActionProvider(v___x_156_, v___x_157_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___boxed(lean_object* v_a_160_){
_start:
{
lean_object* v_res_161_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1();
v_res_161_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_161_, 0, _res.v0);
}
return v_res_161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__0(lean_object* v_opts_162_, lean_object* v_opt_163_){
_start:
{
lean_object* v_name_164_; lean_object* v_defValue_165_; lean_object* v_map_166_; lean_object* v___x_167_; 
v_name_164_ = lean_ctor_get(v_opt_163_, 0);
v_defValue_165_ = lean_ctor_get(v_opt_163_, 1);
v_map_166_ = lean_ctor_get(v_opts_162_, 0);
v___x_167_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_166_, v_name_164_);
if (!lean_is_scalar(v___x_167_))
{
lean_object* v_val_168_; 
v_val_168_ = lean_ctor_get(v___x_167_, 0);
lean_inc(v_val_168_);
lean_dec_ref_known(v___x_167_, 1);
if (lean_obj_tag(v_val_168_) == 3)
{
lean_object* v_v_169_; 
v_v_169_ = lean_ctor_get(v_val_168_, 0);
lean_inc(v_v_169_);
lean_dec_ref_known(v_val_168_, 1);
return v_v_169_;
}
else
{
lean_dec(v_val_168_);
lean_inc(v_defValue_165_);
return v_defValue_165_;
}
}
else
{
lean_inc(v_defValue_165_);
return v_defValue_165_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__0___boxed(lean_object* v_opts_170_, lean_object* v_opt_171_){
_start:
{
lean_object* v_res_172_; 
v_res_172_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__0(v_opts_170_, v_opt_171_);
lean_dec_ref(v_opt_171_);
lean_dec_ref(v_opts_170_);
return v_res_172_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__1_spec__1(lean_object* v_o_176_, lean_object* v_k_177_, uint8_t v_v_178_){
_start:
{
lean_object* v_map_179_; uint8_t v_hasTrace_180_; lean_object* v___x_182_; uint8_t v_isShared_183_; uint8_t v_isSharedCheck_194_; 
v_map_179_ = lean_ctor_get(v_o_176_, 0);
v_hasTrace_180_ = lean_ctor_get_uint8(v_o_176_, sizeof(void*)*1);
v_isSharedCheck_194_ = !lean_is_exclusive(v_o_176_);
if (v_isSharedCheck_194_ == 0)
{
v___x_182_ = v_o_176_;
v_isShared_183_ = v_isSharedCheck_194_;
goto v_resetjp_181_;
}
else
{
lean_inc(v_map_179_);
lean_dec(v_o_176_);
v___x_182_ = lean_box(0);
v_isShared_183_ = v_isSharedCheck_194_;
goto v_resetjp_181_;
}
v_resetjp_181_:
{
lean_object* v___x_184_; lean_object* v___x_185_; 
v___x_184_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_184_, 0, v_v_178_);
lean_inc(v_k_177_);
v___x_185_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_177_, v___x_184_, v_map_179_);
if (v_hasTrace_180_ == 0)
{
lean_object* v___x_186_; uint8_t v___x_187_; lean_object* v___x_189_; 
v___x_186_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__1_spec__1___closed__1));
v___x_187_ = l_Lean_Name_isPrefixOf(v___x_186_, v_k_177_);
lean_dec(v_k_177_);
if (v_isShared_183_ == 0)
{
lean_ctor_set(v___x_182_, 0, v___x_185_);
v___x_189_ = v___x_182_;
goto v_reusejp_188_;
}
else
{
lean_object* v_reuseFailAlloc_190_; 
v_reuseFailAlloc_190_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_190_, 0, v___x_185_);
v___x_189_ = v_reuseFailAlloc_190_;
goto v_reusejp_188_;
}
v_reusejp_188_:
{
lean_ctor_set_uint8(v___x_189_, sizeof(void*)*1, v___x_187_);
return v___x_189_;
}
}
else
{
lean_object* v___x_192_; 
lean_dec(v_k_177_);
if (v_isShared_183_ == 0)
{
lean_ctor_set(v___x_182_, 0, v___x_185_);
v___x_192_ = v___x_182_;
goto v_reusejp_191_;
}
else
{
lean_object* v_reuseFailAlloc_193_; 
v_reuseFailAlloc_193_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_193_, 0, v___x_185_);
lean_ctor_set_uint8(v_reuseFailAlloc_193_, sizeof(void*)*1, v_hasTrace_180_);
v___x_192_ = v_reuseFailAlloc_193_;
goto v_reusejp_191_;
}
v_reusejp_191_:
{
return v___x_192_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__1_spec__1___boxed(lean_object* v_o_195_, lean_object* v_k_196_, lean_object* v_v_197_){
_start:
{
uint8_t v_v_boxed_198_; lean_object* v_res_199_; 
v_v_boxed_198_ = lean_unbox(v_v_197_);
v_res_199_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__1_spec__1(v_o_195_, v_k_196_, v_v_boxed_198_);
return v_res_199_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__1(lean_object* v_opts_200_, lean_object* v_opt_201_, uint8_t v_val_202_){
_start:
{
lean_object* v_name_203_; lean_object* v___x_204_; 
v_name_203_ = lean_ctor_get(v_opt_201_, 0);
lean_inc(v_name_203_);
lean_dec_ref(v_opt_201_);
v___x_204_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__1_spec__1(v_opts_200_, v_name_203_, v_val_202_);
return v___x_204_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__1___boxed(lean_object* v_opts_205_, lean_object* v_opt_206_, lean_object* v_val_207_){
_start:
{
uint8_t v_val_boxed_208_; lean_object* v_res_209_; 
v_val_boxed_208_ = lean_unbox(v_val_207_);
v_res_209_ = l_Lean_Option_set___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__1(v_opts_205_, v_opt_206_, v_val_boxed_208_);
return v_res_209_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax___closed__0(void){
_start:
{
lean_object* v___x_210_; 
v___x_210_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_210_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax___closed__1(void){
_start:
{
lean_object* v___x_211_; lean_object* v___x_212_; 
v___x_211_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax___closed__0, &l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax___closed__0_once, _init_l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax___closed__0);
v___x_212_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_212_, 0, v___x_211_);
return v___x_212_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax___closed__2(void){
_start:
{
lean_object* v___x_213_; lean_object* v___x_214_; 
v___x_213_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax___closed__1, &l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax___closed__1_once, _init_l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax___closed__1);
v___x_214_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_214_, 0, v___x_213_);
lean_ctor_set(v___x_214_, 1, v___x_213_);
return v___x_214_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax(lean_object* v_e_215_, lean_object* v_a_216_, lean_object* v_a_217_, lean_object* v_a_218_, lean_object* v_a_219_){
_start:
{
lean_object* v_toCold_221_; lean_object* v_currRecDepth_222_; lean_object* v_ref_223_; uint8_t v_suppressElabErrors_224_; uint8_t v_checkDeprecated_225_; uint8_t v_isRecordingDeps_226_; lean_object* v_fileName_227_; lean_object* v_fileMap_228_; lean_object* v_options_229_; lean_object* v_currNamespace_230_; lean_object* v_openDecls_231_; lean_object* v_initHeartbeats_232_; lean_object* v_maxHeartbeats_233_; lean_object* v_quotContext_234_; lean_object* v_currMacroScope_235_; lean_object* v_cancelTk_x3f_236_; lean_object* v_inheritedTraceOptions_237_; lean_object* v___x_238_; lean_object* v___y_240_; uint16_t v___y_241_; lean_object* v_fileName_242_; lean_object* v_fileMap_243_; lean_object* v_currNamespace_244_; lean_object* v_openDecls_245_; lean_object* v_initHeartbeats_246_; lean_object* v_maxHeartbeats_247_; lean_object* v_quotContext_248_; lean_object* v_currMacroScope_249_; lean_object* v_cancelTk_x3f_250_; lean_object* v_inheritedTraceOptions_251_; lean_object* v_currRecDepth_252_; lean_object* v_ref_253_; uint8_t v_suppressElabErrors_254_; uint8_t v_checkDeprecated_255_; uint8_t v_isRecordingDeps_256_; lean_object* v___y_257_; lean_object* v___y_265_; uint8_t v___y_266_; uint16_t v___y_267_; lean_object* v___y_290_; 
v_toCold_221_ = lean_ctor_get(v_a_218_, 0);
v_currRecDepth_222_ = lean_ctor_get(v_a_218_, 1);
v_ref_223_ = lean_ctor_get(v_a_218_, 2);
v_suppressElabErrors_224_ = lean_ctor_get_uint8(v_a_218_, sizeof(void*)*3 + 2);
v_checkDeprecated_225_ = lean_ctor_get_uint8(v_a_218_, sizeof(void*)*3 + 3);
v_isRecordingDeps_226_ = lean_ctor_get_uint8(v_a_218_, sizeof(void*)*3 + 4);
v_fileName_227_ = lean_ctor_get(v_toCold_221_, 0);
v_fileMap_228_ = lean_ctor_get(v_toCold_221_, 1);
v_options_229_ = lean_ctor_get(v_toCold_221_, 2);
v_currNamespace_230_ = lean_ctor_get(v_toCold_221_, 4);
v_openDecls_231_ = lean_ctor_get(v_toCold_221_, 5);
v_initHeartbeats_232_ = lean_ctor_get(v_toCold_221_, 6);
v_maxHeartbeats_233_ = lean_ctor_get(v_toCold_221_, 7);
v_quotContext_234_ = lean_ctor_get(v_toCold_221_, 8);
v_currMacroScope_235_ = lean_ctor_get(v_toCold_221_, 9);
v_cancelTk_x3f_236_ = lean_ctor_get(v_toCold_221_, 10);
v_inheritedTraceOptions_237_ = lean_ctor_get(v_toCold_221_, 11);
v___x_238_ = lean_box(1);
if (v_isRecordingDeps_226_ == 0)
{
lean_object* v___x_301_; lean_object* v___x_302_; 
v___x_301_ = l_Lean_pp_mvars_anonymous;
lean_inc_ref(v_options_229_);
v___x_302_ = l_Lean_Option_set___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__1(v_options_229_, v___x_301_, v_isRecordingDeps_226_);
v___y_290_ = v___x_302_;
goto v___jp_289_;
}
else
{
lean_object* v___x_303_; 
lean_inc_ref(v_options_229_);
v___x_303_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_229_);
v___y_290_ = v___x_303_;
goto v___jp_289_;
}
v___jp_239_:
{
lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___y_262_; uint8_t v___y_263_; 
v___x_258_ = l_Lean_maxRecDepth;
v___x_259_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__0(v___y_240_, v___x_258_);
v___x_260_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_260_, 0, v_fileName_242_);
lean_ctor_set(v___x_260_, 1, v_fileMap_243_);
lean_ctor_set(v___x_260_, 2, v___y_240_);
lean_ctor_set(v___x_260_, 3, v___x_259_);
lean_ctor_set(v___x_260_, 4, v_currNamespace_244_);
lean_ctor_set(v___x_260_, 5, v_openDecls_245_);
lean_ctor_set(v___x_260_, 6, v_initHeartbeats_246_);
lean_ctor_set(v___x_260_, 7, v_maxHeartbeats_247_);
lean_ctor_set(v___x_260_, 8, v_quotContext_248_);
lean_ctor_set(v___x_260_, 9, v_currMacroScope_249_);
lean_ctor_set(v___x_260_, 10, v_cancelTk_x3f_250_);
lean_ctor_set(v___x_260_, 11, v_inheritedTraceOptions_251_);
lean_inc(v_ref_253_);
lean_inc(v_currRecDepth_252_);
v___x_261_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_261_, 0, v___x_260_);
lean_ctor_set(v___x_261_, 1, v_currRecDepth_252_);
lean_ctor_set(v___x_261_, 2, v_ref_253_);
lean_ctor_set_uint16(v___x_261_, sizeof(void*)*3, v___y_241_);
lean_ctor_set_uint8(v___x_261_, sizeof(void*)*3 + 2, v_suppressElabErrors_254_);
lean_ctor_set_uint8(v___x_261_, sizeof(void*)*3 + 3, v_checkDeprecated_255_);
lean_ctor_set_uint8(v___x_261_, sizeof(void*)*3 + 4, v_isRecordingDeps_256_);
{
struct lean_results_1 _res = l_Lean_PrettyPrinter_delab(v_e_215_, v___x_238_, v_a_216_, v_a_217_, v___x_261_, v___y_257_);
v___y_262_ = _res.v0;
v___y_263_ = _res.v1;
}
lean_dec_ref_known(v___x_261_, 3);
struct lean_results_1 _res = {v___y_262_, v___y_263_};
return _res;
}
v___jp_264_:
{
lean_object* v___x_268_; lean_object* v_env_269_; lean_object* v_nextMacroScope_270_; lean_object* v_ngen_271_; lean_object* v_auxDeclNGen_272_; lean_object* v_traceState_273_; lean_object* v_recordedDeps_274_; lean_object* v_messages_275_; lean_object* v_infoState_276_; lean_object* v_snapshotTasks_277_; lean_object* v___x_279_; uint8_t v_isShared_280_; uint8_t v_isSharedCheck_287_; 
v___x_268_ = lean_st_ref_take(v_a_219_);
v_env_269_ = lean_ctor_get(v___x_268_, 0);
v_nextMacroScope_270_ = lean_ctor_get(v___x_268_, 1);
v_ngen_271_ = lean_ctor_get(v___x_268_, 2);
v_auxDeclNGen_272_ = lean_ctor_get(v___x_268_, 3);
v_traceState_273_ = lean_ctor_get(v___x_268_, 4);
v_recordedDeps_274_ = lean_ctor_get(v___x_268_, 6);
v_messages_275_ = lean_ctor_get(v___x_268_, 7);
v_infoState_276_ = lean_ctor_get(v___x_268_, 8);
v_snapshotTasks_277_ = lean_ctor_get(v___x_268_, 9);
v_isSharedCheck_287_ = !lean_is_exclusive(v___x_268_);
if (v_isSharedCheck_287_ == 0)
{
lean_object* v_unused_288_; 
v_unused_288_ = lean_ctor_get(v___x_268_, 5);
lean_dec(v_unused_288_);
v___x_279_ = v___x_268_;
v_isShared_280_ = v_isSharedCheck_287_;
goto v_resetjp_278_;
}
else
{
lean_inc(v_snapshotTasks_277_);
lean_inc(v_infoState_276_);
lean_inc(v_messages_275_);
lean_inc(v_recordedDeps_274_);
lean_inc(v_traceState_273_);
lean_inc(v_auxDeclNGen_272_);
lean_inc(v_ngen_271_);
lean_inc(v_nextMacroScope_270_);
lean_inc(v_env_269_);
lean_dec(v___x_268_);
v___x_279_ = lean_box(0);
v_isShared_280_ = v_isSharedCheck_287_;
goto v_resetjp_278_;
}
v_resetjp_278_:
{
lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_284_; 
v___x_281_ = l_Lean_Kernel_enableDiag(v_env_269_, v___y_266_);
v___x_282_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax___closed__2, &l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax___closed__2_once, _init_l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax___closed__2);
if (v_isShared_280_ == 0)
{
lean_ctor_set(v___x_279_, 5, v___x_282_);
lean_ctor_set(v___x_279_, 0, v___x_281_);
v___x_284_ = v___x_279_;
goto v_reusejp_283_;
}
else
{
lean_object* v_reuseFailAlloc_286_; 
v_reuseFailAlloc_286_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_286_, 0, v___x_281_);
lean_ctor_set(v_reuseFailAlloc_286_, 1, v_nextMacroScope_270_);
lean_ctor_set(v_reuseFailAlloc_286_, 2, v_ngen_271_);
lean_ctor_set(v_reuseFailAlloc_286_, 3, v_auxDeclNGen_272_);
lean_ctor_set(v_reuseFailAlloc_286_, 4, v_traceState_273_);
lean_ctor_set(v_reuseFailAlloc_286_, 5, v___x_282_);
lean_ctor_set(v_reuseFailAlloc_286_, 6, v_recordedDeps_274_);
lean_ctor_set(v_reuseFailAlloc_286_, 7, v_messages_275_);
lean_ctor_set(v_reuseFailAlloc_286_, 8, v_infoState_276_);
lean_ctor_set(v_reuseFailAlloc_286_, 9, v_snapshotTasks_277_);
v___x_284_ = v_reuseFailAlloc_286_;
goto v_reusejp_283_;
}
v_reusejp_283_:
{
lean_object* v___x_285_; 
v___x_285_ = lean_st_ref_put(v_a_219_, v___x_284_);
lean_inc_ref(v_inheritedTraceOptions_237_);
lean_inc(v_cancelTk_x3f_236_);
lean_inc(v_currMacroScope_235_);
lean_inc(v_quotContext_234_);
lean_inc(v_maxHeartbeats_233_);
lean_inc(v_initHeartbeats_232_);
lean_inc(v_openDecls_231_);
lean_inc(v_currNamespace_230_);
lean_inc_ref(v_fileMap_228_);
lean_inc_ref(v_fileName_227_);
v___y_240_ = v___y_265_;
v___y_241_ = v___y_267_;
v_fileName_242_ = v_fileName_227_;
v_fileMap_243_ = v_fileMap_228_;
v_currNamespace_244_ = v_currNamespace_230_;
v_openDecls_245_ = v_openDecls_231_;
v_initHeartbeats_246_ = v_initHeartbeats_232_;
v_maxHeartbeats_247_ = v_maxHeartbeats_233_;
v_quotContext_248_ = v_quotContext_234_;
v_currMacroScope_249_ = v_currMacroScope_235_;
v_cancelTk_x3f_250_ = v_cancelTk_x3f_236_;
v_inheritedTraceOptions_251_ = v_inheritedTraceOptions_237_;
v_currRecDepth_252_ = v_currRecDepth_222_;
v_ref_253_ = v_ref_223_;
v_suppressElabErrors_254_ = v_suppressElabErrors_224_;
v_checkDeprecated_255_ = v_checkDeprecated_225_;
v_isRecordingDeps_256_ = v_isRecordingDeps_226_;
v___y_257_ = v_a_219_;
goto v___jp_239_;
}
}
}
v___jp_289_:
{
uint16_t v___x_291_; lean_object* v___x_292_; lean_object* v_env_293_; uint8_t v___x_294_; uint16_t v___x_295_; uint16_t v___x_296_; uint16_t v___x_297_; uint8_t v___x_298_; 
v___x_291_ = l_Lean_OptionFlags_ofOptions(v___y_290_);
v___x_292_ = lean_st_ref_get(v_a_219_);
v_env_293_ = lean_ctor_get(v___x_292_, 0);
lean_inc_ref(v_env_293_);
lean_dec(v___x_292_);
v___x_294_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_293_);
lean_dec_ref(v_env_293_);
v___x_295_ = 512;
v___x_296_ = lean_uint16_land(v___x_291_, v___x_295_);
v___x_297_ = 0;
v___x_298_ = lean_uint16_dec_eq(v___x_296_, v___x_297_);
if (v___x_298_ == 0)
{
if (v___x_294_ == 0)
{
uint8_t v___x_299_; 
v___x_299_ = 1;
v___y_265_ = v___y_290_;
v___y_266_ = v___x_299_;
v___y_267_ = v___x_291_;
goto v___jp_264_;
}
else
{
lean_inc_ref(v_inheritedTraceOptions_237_);
lean_inc(v_cancelTk_x3f_236_);
lean_inc(v_currMacroScope_235_);
lean_inc(v_quotContext_234_);
lean_inc(v_maxHeartbeats_233_);
lean_inc(v_initHeartbeats_232_);
lean_inc(v_openDecls_231_);
lean_inc(v_currNamespace_230_);
lean_inc_ref(v_fileMap_228_);
lean_inc_ref(v_fileName_227_);
v___y_240_ = v___y_290_;
v___y_241_ = v___x_291_;
v_fileName_242_ = v_fileName_227_;
v_fileMap_243_ = v_fileMap_228_;
v_currNamespace_244_ = v_currNamespace_230_;
v_openDecls_245_ = v_openDecls_231_;
v_initHeartbeats_246_ = v_initHeartbeats_232_;
v_maxHeartbeats_247_ = v_maxHeartbeats_233_;
v_quotContext_248_ = v_quotContext_234_;
v_currMacroScope_249_ = v_currMacroScope_235_;
v_cancelTk_x3f_250_ = v_cancelTk_x3f_236_;
v_inheritedTraceOptions_251_ = v_inheritedTraceOptions_237_;
v_currRecDepth_252_ = v_currRecDepth_222_;
v_ref_253_ = v_ref_223_;
v_suppressElabErrors_254_ = v_suppressElabErrors_224_;
v_checkDeprecated_255_ = v_checkDeprecated_225_;
v_isRecordingDeps_256_ = v_isRecordingDeps_226_;
v___y_257_ = v_a_219_;
goto v___jp_239_;
}
}
else
{
if (v___x_294_ == 0)
{
lean_inc_ref(v_inheritedTraceOptions_237_);
lean_inc(v_cancelTk_x3f_236_);
lean_inc(v_currMacroScope_235_);
lean_inc(v_quotContext_234_);
lean_inc(v_maxHeartbeats_233_);
lean_inc(v_initHeartbeats_232_);
lean_inc(v_openDecls_231_);
lean_inc(v_currNamespace_230_);
lean_inc_ref(v_fileMap_228_);
lean_inc_ref(v_fileName_227_);
v___y_240_ = v___y_290_;
v___y_241_ = v___x_291_;
v_fileName_242_ = v_fileName_227_;
v_fileMap_243_ = v_fileMap_228_;
v_currNamespace_244_ = v_currNamespace_230_;
v_openDecls_245_ = v_openDecls_231_;
v_initHeartbeats_246_ = v_initHeartbeats_232_;
v_maxHeartbeats_247_ = v_maxHeartbeats_233_;
v_quotContext_248_ = v_quotContext_234_;
v_currMacroScope_249_ = v_currMacroScope_235_;
v_cancelTk_x3f_250_ = v_cancelTk_x3f_236_;
v_inheritedTraceOptions_251_ = v_inheritedTraceOptions_237_;
v_currRecDepth_252_ = v_currRecDepth_222_;
v_ref_253_ = v_ref_223_;
v_suppressElabErrors_254_ = v_suppressElabErrors_224_;
v_checkDeprecated_255_ = v_checkDeprecated_225_;
v_isRecordingDeps_256_ = v_isRecordingDeps_226_;
v___y_257_ = v_a_219_;
goto v___jp_239_;
}
else
{
uint8_t v___x_300_; 
v___x_300_ = 0;
v___y_265_ = v___y_290_;
v___y_266_ = v___x_300_;
v___y_267_ = v___x_291_;
goto v___jp_264_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax___boxed(lean_object* v_e_304_, lean_object* v_a_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_){
_start:
{
lean_object* v_res_310_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax(v_e_304_, v_a_305_, v_a_306_, v_a_307_, v_a_308_);
v_res_310_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_310_, 0, _res.v0);
}
lean_dec(v_a_308_);
lean_dec_ref(v_a_307_);
lean_dec(v_a_306_);
lean_dec_ref(v_a_305_);
return v_res_310_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSuggestion_spec__0(lean_object* v_msgData_311_, lean_object* v___y_312_, lean_object* v___y_313_, lean_object* v___y_314_, lean_object* v___y_315_){
_start:
{
lean_object* v___x_317_; lean_object* v_env_318_; uint8_t v___x_319_; lean_object* v_env_320_; lean_object* v___x_321_; lean_object* v_toCold_322_; lean_object* v_mctx_323_; lean_object* v_lctx_324_; lean_object* v_options_325_; lean_object* v___x_326_; lean_object* v___x_327_; uint8_t v_tag_328_; 
v___x_317_ = lean_st_ref_get(v___y_315_);
v_env_318_ = lean_ctor_get(v___x_317_, 0);
lean_inc_ref(v_env_318_);
lean_dec(v___x_317_);
v___x_319_ = 0;
v_env_320_ = l_Lean_Environment_setRecordingDeps(v_env_318_, v___x_319_);
v___x_321_ = lean_st_ref_get(v___y_313_);
v_toCold_322_ = lean_ctor_get(v___y_314_, 0);
v_mctx_323_ = lean_ctor_get(v___x_321_, 0);
lean_inc_ref(v_mctx_323_);
lean_dec(v___x_321_);
v_lctx_324_ = lean_ctor_get(v___y_312_, 2);
v_options_325_ = lean_ctor_get(v_toCold_322_, 2);
lean_inc_ref(v_options_325_);
lean_inc_ref(v_lctx_324_);
v___x_326_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_326_, 0, v_env_320_);
lean_ctor_set(v___x_326_, 1, v_mctx_323_);
lean_ctor_set(v___x_326_, 2, v_lctx_324_);
lean_ctor_set(v___x_326_, 3, v_options_325_);
v___x_327_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_327_, 0, v___x_326_);
lean_ctor_set(v___x_327_, 1, v_msgData_311_);
v_tag_328_ = 0;
struct lean_results_1 _res = {v___x_327_, v_tag_328_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSuggestion_spec__0___boxed(lean_object* v_msgData_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_){
_start:
{
lean_object* v_res_335_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSuggestion_spec__0(v_msgData_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_);
v_res_335_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_335_, 0, _res.v0);
}
lean_dec(v___y_333_);
lean_dec_ref(v___y_332_);
lean_dec(v___y_331_);
lean_dec_ref(v___y_330_);
return v_res_335_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_TryThis_delabToRefinableSuggestion(lean_object* v_e_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_){
_start:
{
lean_object* v___y_345_; uint8_t v___y_346_; 
lean_inc_ref(v_e_339_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax(v_e_339_, v_a_340_, v_a_341_, v_a_342_, v_a_343_);
v___y_345_ = _res.v0;
v___y_346_ = _res.v1;
}
if (v___y_346_ == 0)
{
lean_object* v___x_347_; lean_object* v___y_348_; uint8_t v___y_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; uint8_t v_tag_355_; 
v___x_347_ = l_Lean_MessageData_ofExpr(v_e_339_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSuggestion_spec__0(v___x_347_, v_a_340_, v_a_341_, v_a_342_, v_a_343_);
v___y_348_ = _res.v0;
v___y_349_ = _res.v1;
}
v___x_350_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_delabToRefinableSuggestion___closed__1));
v___x_351_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_351_, 0, v___x_350_);
lean_ctor_set(v___x_351_, 1, v___y_345_);
v___x_352_ = lean_box(0);
v___x_353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_353_, 0, v___y_348_);
v___x_354_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_354_, 0, v___x_351_);
lean_ctor_set(v___x_354_, 1, v___x_352_);
lean_ctor_set(v___x_354_, 2, v___x_352_);
lean_ctor_set(v___x_354_, 3, v___x_352_);
lean_ctor_set(v___x_354_, 4, v___x_353_);
lean_ctor_set(v___x_354_, 5, v___x_352_);
v_tag_355_ = 0;
struct lean_results_1 _res = {v___x_354_, v_tag_355_};
return _res;
}
else
{
uint8_t v_tag_356_; 
lean_dec_ref(v_e_339_);
v_tag_356_ = 1;
struct lean_results_1 _res = {v___y_345_, v_tag_356_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_TryThis_delabToRefinableSuggestion___boxed(lean_object* v_e_357_, lean_object* v_a_358_, lean_object* v_a_359_, lean_object* v_a_360_, lean_object* v_a_361_, lean_object* v_a_362_){
_start:
{
lean_object* v_res_363_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_delabToRefinableSuggestion(v_e_357_, v_a_358_, v_a_359_, v_a_360_, v_a_361_);
v_res_363_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_363_, 0, _res.v0);
}
lean_dec(v_a_361_);
lean_dec_ref(v_a_360_);
lean_dec(v_a_359_);
lean_dec_ref(v_a_358_);
return v_res_363_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__0(void){
_start:
{
lean_object* v___x_364_; lean_object* v___x_365_; 
v___x_364_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax___closed__0, &l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax___closed__0_once, _init_l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax___closed__0);
v___x_365_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_365_, 0, v___x_364_);
return v___x_365_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__1(void){
_start:
{
lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; 
v___x_366_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__0);
v___x_367_ = lean_unsigned_to_nat(0u);
v___x_368_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_368_, 0, v___x_367_);
lean_ctor_set(v___x_368_, 1, v___x_367_);
lean_ctor_set(v___x_368_, 2, v___x_367_);
lean_ctor_set(v___x_368_, 3, v___x_367_);
lean_ctor_set(v___x_368_, 4, v___x_366_);
lean_ctor_set(v___x_368_, 5, v___x_366_);
lean_ctor_set(v___x_368_, 6, v___x_366_);
lean_ctor_set(v___x_368_, 7, v___x_366_);
lean_ctor_set(v___x_368_, 8, v___x_366_);
lean_ctor_set(v___x_368_, 9, v___x_366_);
lean_ctor_set(v___x_368_, 10, v___x_366_);
return v___x_368_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__2(void){
_start:
{
lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; 
v___x_369_ = lean_unsigned_to_nat(32u);
v___x_370_ = lean_mk_empty_array_with_capacity(v___x_369_);
v___x_371_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_371_, 0, v___x_370_);
return v___x_371_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__3(void){
_start:
{
size_t v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; 
v___x_372_ = ((size_t)5ULL);
v___x_373_ = lean_unsigned_to_nat(0u);
v___x_374_ = lean_unsigned_to_nat(32u);
v___x_375_ = lean_mk_empty_array_with_capacity(v___x_374_);
v___x_376_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__2);
v___x_377_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_377_, 0, v___x_376_);
lean_ctor_set(v___x_377_, 1, v___x_375_);
lean_ctor_set(v___x_377_, 2, v___x_373_);
lean_ctor_set(v___x_377_, 3, v___x_373_);
lean_ctor_set_usize(v___x_377_, 4, v___x_372_);
return v___x_377_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__4(void){
_start:
{
lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; 
v___x_378_ = lean_box(1);
v___x_379_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__3);
v___x_380_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__0);
v___x_381_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_381_, 0, v___x_380_);
lean_ctor_set(v___x_381_, 1, v___x_379_);
lean_ctor_set(v___x_381_, 2, v___x_378_);
return v___x_381_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1(lean_object* v_msgData_382_, lean_object* v___y_383_, lean_object* v___y_384_){
_start:
{
lean_object* v___x_386_; lean_object* v_toCold_387_; lean_object* v_env_388_; lean_object* v_options_389_; uint8_t v___x_390_; lean_object* v_env_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; uint8_t v_tag_396_; 
v___x_386_ = lean_st_ref_get(v___y_384_);
v_toCold_387_ = lean_ctor_get(v___y_383_, 0);
v_env_388_ = lean_ctor_get(v___x_386_, 0);
lean_inc_ref(v_env_388_);
lean_dec(v___x_386_);
v_options_389_ = lean_ctor_get(v_toCold_387_, 2);
v___x_390_ = 0;
v_env_391_ = l_Lean_Environment_setRecordingDeps(v_env_388_, v___x_390_);
v___x_392_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__1);
v___x_393_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___closed__4);
lean_inc_ref(v_options_389_);
v___x_394_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_394_, 0, v_env_391_);
lean_ctor_set(v___x_394_, 1, v___x_392_);
lean_ctor_set(v___x_394_, 2, v___x_393_);
lean_ctor_set(v___x_394_, 3, v_options_389_);
v___x_395_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_395_, 0, v___x_394_);
lean_ctor_set(v___x_395_, 1, v_msgData_382_);
v_tag_396_ = 0;
struct lean_results_1 _res = {v___x_395_, v_tag_396_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1___boxed(lean_object* v_msgData_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_){
_start:
{
lean_object* v_res_401_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1(v_msgData_397_, v___y_398_, v___y_399_);
v_res_401_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_401_, 0, _res.v0);
}
lean_dec(v___y_399_);
lean_dec_ref(v___y_398_);
return v_res_401_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__2(lean_object* v_opts_402_, lean_object* v_opt_403_){
_start:
{
lean_object* v_name_404_; lean_object* v_defValue_405_; lean_object* v_map_406_; lean_object* v___x_407_; 
v_name_404_ = lean_ctor_get(v_opt_403_, 0);
v_defValue_405_ = lean_ctor_get(v_opt_403_, 1);
v_map_406_ = lean_ctor_get(v_opts_402_, 0);
v___x_407_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_406_, v_name_404_);
if (!lean_is_scalar(v___x_407_))
{
lean_object* v_val_409_; 
v_val_409_ = lean_ctor_get(v___x_407_, 0);
lean_inc(v_val_409_);
lean_dec_ref_known(v___x_407_, 1);
if (lean_obj_tag(v_val_409_) == 1)
{
uint8_t v_v_410_; 
v_v_410_ = lean_ctor_get_uint8(v_val_409_, 0);
lean_dec_ref_known(v_val_409_, 0);
return v_v_410_;
}
else
{
uint8_t v___x_411_; 
lean_dec(v_val_409_);
v___x_411_ = lean_unbox(v_defValue_405_);
return v___x_411_;
}
}
else
{
uint8_t v___x_408_; 
v___x_408_ = lean_unbox(v_defValue_405_);
return v___x_408_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__2___boxed(lean_object* v_opts_412_, lean_object* v_opt_413_){
_start:
{
uint8_t v_res_414_; lean_object* v_r_415_; 
v_res_414_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__2(v_opts_412_, v_opt_413_);
lean_dec_ref(v_opt_413_);
lean_dec_ref(v_opts_412_);
v_r_415_ = lean_box(v_res_414_);
return v_r_415_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0(uint8_t v_suppressElabErrors_422_, lean_object* v_x_423_){
_start:
{
if (lean_obj_tag(v_x_423_) == 1)
{
lean_object* v_pre_424_; 
v_pre_424_ = lean_ctor_get(v_x_423_, 0);
switch(lean_obj_tag(v_pre_424_))
{
case 1:
{
lean_object* v_pre_425_; 
v_pre_425_ = lean_ctor_get(v_pre_424_, 0);
switch(lean_obj_tag(v_pre_425_))
{
case 0:
{
lean_object* v_str_426_; lean_object* v_str_427_; lean_object* v___x_428_; uint8_t v___x_429_; 
v_str_426_ = lean_ctor_get(v_x_423_, 1);
v_str_427_ = lean_ctor_get(v_pre_424_, 1);
v___x_428_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0___closed__0));
v___x_429_ = lean_string_dec_eq(v_str_427_, v___x_428_);
if (v___x_429_ == 0)
{
lean_object* v___x_430_; uint8_t v___x_431_; 
v___x_430_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___closed__4));
v___x_431_ = lean_string_dec_eq(v_str_427_, v___x_430_);
if (v___x_431_ == 0)
{
return v___x_431_;
}
else
{
lean_object* v___x_432_; uint8_t v___x_433_; 
v___x_432_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0___closed__1));
v___x_433_ = lean_string_dec_eq(v_str_426_, v___x_432_);
if (v___x_433_ == 0)
{
return v___x_433_;
}
else
{
return v_suppressElabErrors_422_;
}
}
}
else
{
lean_object* v___x_434_; uint8_t v___x_435_; 
v___x_434_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0___closed__2));
v___x_435_ = lean_string_dec_eq(v_str_426_, v___x_434_);
if (v___x_435_ == 0)
{
return v___x_435_;
}
else
{
return v_suppressElabErrors_422_;
}
}
}
case 1:
{
lean_object* v_pre_436_; 
v_pre_436_ = lean_ctor_get(v_pre_425_, 0);
if (lean_obj_tag(v_pre_436_) == 0)
{
lean_object* v_str_437_; lean_object* v_str_438_; lean_object* v_str_439_; lean_object* v___x_440_; uint8_t v___x_441_; 
v_str_437_ = lean_ctor_get(v_x_423_, 1);
v_str_438_ = lean_ctor_get(v_pre_424_, 1);
v_str_439_ = lean_ctor_get(v_pre_425_, 1);
v___x_440_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0___closed__3));
v___x_441_ = lean_string_dec_eq(v_str_439_, v___x_440_);
if (v___x_441_ == 0)
{
return v___x_441_;
}
else
{
lean_object* v___x_442_; uint8_t v___x_443_; 
v___x_442_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0___closed__4));
v___x_443_ = lean_string_dec_eq(v_str_438_, v___x_442_);
if (v___x_443_ == 0)
{
return v___x_443_;
}
else
{
lean_object* v___x_444_; uint8_t v___x_445_; 
v___x_444_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0___closed__5));
v___x_445_ = lean_string_dec_eq(v_str_437_, v___x_444_);
if (v___x_445_ == 0)
{
return v___x_445_;
}
else
{
return v_suppressElabErrors_422_;
}
}
}
}
else
{
uint8_t v___x_446_; 
v___x_446_ = 0;
return v___x_446_;
}
}
default: 
{
uint8_t v___x_447_; 
v___x_447_ = 0;
return v___x_447_;
}
}
}
case 0:
{
lean_object* v_str_448_; lean_object* v___x_449_; uint8_t v___x_450_; 
v_str_448_ = lean_ctor_get(v_x_423_, 1);
v___x_449_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__1_spec__1___closed__0));
v___x_450_ = lean_string_dec_eq(v_str_448_, v___x_449_);
if (v___x_450_ == 0)
{
return v___x_450_;
}
else
{
return v_suppressElabErrors_422_;
}
}
default: 
{
uint8_t v___x_451_; 
v___x_451_ = 0;
return v___x_451_;
}
}
}
else
{
uint8_t v___x_452_; 
v___x_452_ = 0;
return v___x_452_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0___boxed(lean_object* v_suppressElabErrors_453_, lean_object* v_x_454_){
_start:
{
uint8_t v_suppressElabErrors_boxed_455_; uint8_t v_res_456_; lean_object* v_r_457_; 
v_suppressElabErrors_boxed_455_ = lean_unbox(v_suppressElabErrors_453_);
v_res_456_ = l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0(v_suppressElabErrors_boxed_455_, v_x_454_);
lean_dec(v_x_454_);
v_r_457_ = lean_box(v_res_456_);
return v_r_457_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0(lean_object* v_ref_459_, lean_object* v_msgData_460_, uint8_t v_severity_461_, uint8_t v_isSilent_462_, lean_object* v___y_463_, lean_object* v___y_464_){
_start:
{
uint8_t v___y_467_; lean_object* v___y_468_; lean_object* v___y_469_; uint8_t v___y_470_; lean_object* v___y_471_; lean_object* v___y_472_; lean_object* v___y_473_; lean_object* v_toCold_474_; lean_object* v___y_475_; lean_object* v___y_504_; lean_object* v___y_505_; uint8_t v___y_506_; uint8_t v___y_507_; lean_object* v___y_508_; lean_object* v___y_509_; uint8_t v___y_510_; lean_object* v___y_511_; uint8_t v___y_525_; lean_object* v___y_526_; lean_object* v___y_527_; lean_object* v___y_528_; uint8_t v___y_529_; uint8_t v___y_530_; lean_object* v___y_531_; uint8_t v___y_535_; uint8_t v___y_536_; uint8_t v___x_546_; uint8_t v___y_548_; uint8_t v___x_554_; 
v___x_546_ = 2;
v___x_554_ = l_Lean_instBEqMessageSeverity_beq(v_severity_461_, v___x_546_);
if (v___x_554_ == 0)
{
v___y_548_ = v___x_554_;
goto v___jp_547_;
}
else
{
uint8_t v___x_555_; 
lean_inc_ref(v_msgData_460_);
v___x_555_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_460_);
if (v___x_555_ == 0)
{
v___y_548_ = v___x_555_;
goto v___jp_547_;
}
else
{
lean_object* v___x_556_; uint8_t v_tag_557_; 
lean_dec_ref(v_msgData_460_);
v___x_556_ = lean_box(0);
v_tag_557_ = 0;
struct lean_results_1 _res = {v___x_556_, v_tag_557_};
return _res;
}
}
v___jp_466_:
{
lean_object* v_currNamespace_476_; lean_object* v_openDecls_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v_env_482_; lean_object* v_nextMacroScope_483_; lean_object* v_ngen_484_; lean_object* v_auxDeclNGen_485_; lean_object* v_traceState_486_; lean_object* v_cache_487_; lean_object* v_recordedDeps_488_; lean_object* v_messages_489_; lean_object* v_infoState_490_; lean_object* v_snapshotTasks_491_; lean_object* v___x_493_; uint8_t v_isShared_494_; uint8_t v_isSharedCheck_502_; 
v_currNamespace_476_ = lean_ctor_get(v_toCold_474_, 4);
v_openDecls_477_ = lean_ctor_get(v_toCold_474_, 5);
lean_inc(v_openDecls_477_);
lean_inc(v_currNamespace_476_);
v___x_478_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_478_, 0, v_currNamespace_476_);
lean_ctor_set(v___x_478_, 1, v_openDecls_477_);
v___x_479_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_479_, 0, v___x_478_);
lean_ctor_set(v___x_479_, 1, v___y_471_);
lean_inc_ref(v___y_469_);
lean_inc_ref(v___y_473_);
v___x_480_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_480_, 0, v___y_473_);
lean_ctor_set(v___x_480_, 1, v___y_472_);
lean_ctor_set(v___x_480_, 2, v___y_468_);
lean_ctor_set(v___x_480_, 3, v___y_469_);
lean_ctor_set(v___x_480_, 4, v___x_479_);
lean_ctor_set_uint8(v___x_480_, sizeof(void*)*5, v___y_470_);
lean_ctor_set_uint8(v___x_480_, sizeof(void*)*5 + 1, v___y_467_);
lean_ctor_set_uint8(v___x_480_, sizeof(void*)*5 + 2, v_isSilent_462_);
v___x_481_ = lean_st_ref_take(v___y_475_);
v_env_482_ = lean_ctor_get(v___x_481_, 0);
v_nextMacroScope_483_ = lean_ctor_get(v___x_481_, 1);
v_ngen_484_ = lean_ctor_get(v___x_481_, 2);
v_auxDeclNGen_485_ = lean_ctor_get(v___x_481_, 3);
v_traceState_486_ = lean_ctor_get(v___x_481_, 4);
v_cache_487_ = lean_ctor_get(v___x_481_, 5);
v_recordedDeps_488_ = lean_ctor_get(v___x_481_, 6);
v_messages_489_ = lean_ctor_get(v___x_481_, 7);
v_infoState_490_ = lean_ctor_get(v___x_481_, 8);
v_snapshotTasks_491_ = lean_ctor_get(v___x_481_, 9);
v_isSharedCheck_502_ = !lean_is_exclusive(v___x_481_);
if (v_isSharedCheck_502_ == 0)
{
v___x_493_ = v___x_481_;
v_isShared_494_ = v_isSharedCheck_502_;
goto v_resetjp_492_;
}
else
{
lean_inc(v_snapshotTasks_491_);
lean_inc(v_infoState_490_);
lean_inc(v_messages_489_);
lean_inc(v_recordedDeps_488_);
lean_inc(v_cache_487_);
lean_inc(v_traceState_486_);
lean_inc(v_auxDeclNGen_485_);
lean_inc(v_ngen_484_);
lean_inc(v_nextMacroScope_483_);
lean_inc(v_env_482_);
lean_dec(v___x_481_);
v___x_493_ = lean_box(0);
v_isShared_494_ = v_isSharedCheck_502_;
goto v_resetjp_492_;
}
v_resetjp_492_:
{
lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_498_; 
v___x_495_ = lean_box(0);
v___x_496_ = l_Lean_MessageLog_add(v___x_480_, v_messages_489_);
if (v_isShared_494_ == 0)
{
lean_ctor_set(v___x_493_, 7, v___x_496_);
v___x_498_ = v___x_493_;
goto v_reusejp_497_;
}
else
{
lean_object* v_reuseFailAlloc_501_; 
v_reuseFailAlloc_501_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_501_, 0, v_env_482_);
lean_ctor_set(v_reuseFailAlloc_501_, 1, v_nextMacroScope_483_);
lean_ctor_set(v_reuseFailAlloc_501_, 2, v_ngen_484_);
lean_ctor_set(v_reuseFailAlloc_501_, 3, v_auxDeclNGen_485_);
lean_ctor_set(v_reuseFailAlloc_501_, 4, v_traceState_486_);
lean_ctor_set(v_reuseFailAlloc_501_, 5, v_cache_487_);
lean_ctor_set(v_reuseFailAlloc_501_, 6, v_recordedDeps_488_);
lean_ctor_set(v_reuseFailAlloc_501_, 7, v___x_496_);
lean_ctor_set(v_reuseFailAlloc_501_, 8, v_infoState_490_);
lean_ctor_set(v_reuseFailAlloc_501_, 9, v_snapshotTasks_491_);
v___x_498_ = v_reuseFailAlloc_501_;
goto v_reusejp_497_;
}
v_reusejp_497_:
{
lean_object* v___x_499_; uint8_t v_tag_500_; 
v___x_499_ = lean_st_ref_put(v___y_475_, v___x_498_);
v_tag_500_ = 0;
struct lean_results_1 _res = {v___x_495_, v_tag_500_};
return _res;
}
}
}
v___jp_503_:
{
lean_object* v_fileName_512_; lean_object* v_fileMap_513_; lean_object* v___x_514_; lean_object* v___y_515_; uint8_t v___y_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; 
v_fileName_512_ = lean_ctor_get(v___y_509_, 0);
v_fileMap_513_ = lean_ctor_get(v___y_509_, 1);
v___x_514_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_460_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1(v___x_514_, v___y_463_, v___y_464_);
v___y_515_ = _res.v0;
v___y_516_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_513_, 2);
v___x_517_ = l_Lean_FileMap_toPosition(v_fileMap_513_, v___y_508_);
lean_dec(v___y_508_);
v___x_518_ = l_Lean_FileMap_toPosition(v_fileMap_513_, v___y_511_);
lean_dec(v___y_511_);
v___x_519_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_519_, 0, v___x_518_);
v___x_520_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___closed__0));
if (v___y_506_ == 0)
{
lean_dec_ref(v___y_505_);
v___y_467_ = v___y_507_;
v___y_468_ = v___x_519_;
v___y_469_ = v___x_520_;
v___y_470_ = v___y_510_;
v___y_471_ = v___y_515_;
v___y_472_ = v___x_517_;
v___y_473_ = v_fileName_512_;
v_toCold_474_ = v___y_504_;
v___y_475_ = v___y_464_;
goto v___jp_466_;
}
else
{
uint8_t v___x_521_; 
lean_inc(v___y_515_);
v___x_521_ = l_Lean_MessageData_hasTag(v___y_505_, v___y_515_);
if (v___x_521_ == 0)
{
lean_object* v___x_522_; uint8_t v_tag_523_; 
lean_dec_ref_known(v___x_519_, 1);
lean_dec_ref(v___x_517_);
lean_dec(v___y_515_);
v___x_522_ = lean_box(0);
v_tag_523_ = 0;
struct lean_results_1 _res = {v___x_522_, v_tag_523_};
return _res;
}
else
{
v___y_467_ = v___y_507_;
v___y_468_ = v___x_519_;
v___y_469_ = v___x_520_;
v___y_470_ = v___y_510_;
v___y_471_ = v___y_515_;
v___y_472_ = v___x_517_;
v___y_473_ = v_fileName_512_;
v_toCold_474_ = v___y_504_;
v___y_475_ = v___y_464_;
goto v___jp_466_;
}
}
}
v___jp_524_:
{
lean_object* v___x_532_; 
v___x_532_ = l_Lean_Syntax_getTailPos_x3f(v___y_528_, v___y_530_);
lean_dec(v___y_528_);
if (!lean_is_scalar(v___x_532_))
{
lean_object* v_val_533_; 
v_val_533_ = lean_ctor_get(v___x_532_, 0);
lean_inc(v_val_533_);
lean_dec_ref_known(v___x_532_, 1);
v___y_504_ = v___y_526_;
v___y_505_ = v___y_527_;
v___y_506_ = v___y_525_;
v___y_507_ = v___y_529_;
v___y_508_ = v___y_531_;
v___y_509_ = v___y_526_;
v___y_510_ = v___y_530_;
v___y_511_ = v_val_533_;
goto v___jp_503_;
}
else
{
lean_inc(v___y_531_);
v___y_504_ = v___y_526_;
v___y_505_ = v___y_527_;
v___y_506_ = v___y_525_;
v___y_507_ = v___y_529_;
v___y_508_ = v___y_531_;
v___y_509_ = v___y_526_;
v___y_510_ = v___y_530_;
v___y_511_ = v___y_531_;
goto v___jp_503_;
}
}
v___jp_534_:
{
lean_object* v_toCold_537_; lean_object* v_ref_538_; uint8_t v_suppressElabErrors_539_; lean_object* v___x_540_; lean_object* v___f_541_; lean_object* v_ref_542_; lean_object* v___x_543_; 
v_toCold_537_ = lean_ctor_get(v___y_463_, 0);
v_ref_538_ = lean_ctor_get(v___y_463_, 2);
v_suppressElabErrors_539_ = lean_ctor_get_uint8(v___y_463_, sizeof(void*)*3 + 2);
v___x_540_ = lean_box(v_suppressElabErrors_539_);
v___f_541_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0___boxed), 2, 1);
lean_closure_set(v___f_541_, 0, v___x_540_);
v_ref_542_ = l_Lean_replaceRef(v_ref_459_, v_ref_538_);
v___x_543_ = l_Lean_Syntax_getPos_x3f(v_ref_542_, v___y_535_);
if (!lean_is_scalar(v___x_543_))
{
lean_object* v_val_545_; 
v_val_545_ = lean_ctor_get(v___x_543_, 0);
lean_inc(v_val_545_);
lean_dec_ref_known(v___x_543_, 1);
v___y_525_ = v_suppressElabErrors_539_;
v___y_526_ = v_toCold_537_;
v___y_527_ = v___f_541_;
v___y_528_ = v_ref_542_;
v___y_529_ = v___y_536_;
v___y_530_ = v___y_535_;
v___y_531_ = v_val_545_;
goto v___jp_524_;
}
else
{
lean_object* v___x_544_; 
v___x_544_ = lean_unsigned_to_nat(0u);
v___y_525_ = v_suppressElabErrors_539_;
v___y_526_ = v_toCold_537_;
v___y_527_ = v___f_541_;
v___y_528_ = v_ref_542_;
v___y_529_ = v___y_536_;
v___y_530_ = v___y_535_;
v___y_531_ = v___x_544_;
goto v___jp_524_;
}
}
v___jp_547_:
{
uint8_t v___x_549_; uint8_t v___x_550_; 
v___x_549_ = 1;
v___x_550_ = l_Lean_instBEqMessageSeverity_beq(v_severity_461_, v___x_549_);
if (v___x_550_ == 0)
{
v___y_535_ = v___y_548_;
v___y_536_ = v_severity_461_;
goto v___jp_534_;
}
else
{
lean_object* v___x_551_; lean_object* v___x_552_; uint8_t v___x_553_; 
v___x_551_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_463_);
v___x_552_ = l_Lean_warningAsError;
v___x_553_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__2(v___x_551_, v___x_552_);
lean_dec_ref(v___x_551_);
if (v___x_553_ == 0)
{
v___y_535_ = v___y_548_;
v___y_536_ = v_severity_461_;
goto v___jp_534_;
}
else
{
v___y_535_ = v___y_548_;
v___y_536_ = v___x_546_;
goto v___jp_534_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___boxed(lean_object* v_ref_558_, lean_object* v_msgData_559_, lean_object* v_severity_560_, lean_object* v_isSilent_561_, lean_object* v___y_562_, lean_object* v___y_563_, lean_object* v___y_564_){
_start:
{
uint8_t v_severity_boxed_565_; uint8_t v_isSilent_boxed_566_; lean_object* v_res_567_; 
v_severity_boxed_565_ = lean_unbox(v_severity_560_);
v_isSilent_boxed_566_ = lean_unbox(v_isSilent_561_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0(v_ref_558_, v_msgData_559_, v_severity_boxed_565_, v_isSilent_boxed_566_, v___y_562_, v___y_563_);
v_res_567_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_567_, 0, _res.v0);
}
lean_dec(v___y_563_);
lean_dec_ref(v___y_562_);
lean_dec(v_ref_558_);
return v_res_567_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0(lean_object* v_ref_568_, lean_object* v_msgData_569_, lean_object* v___y_570_, lean_object* v___y_571_){
_start:
{
uint8_t v___x_573_; uint8_t v___x_574_; 
v___x_573_ = 0;
v___x_574_ = 0;
return l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0(v_ref_568_, v_msgData_569_, v___x_573_, v___x_574_, v___y_570_, v___y_571_);
}
}
LEAN_EXPORT lean_object* l_Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0___boxed(lean_object* v_ref_577_, lean_object* v_msgData_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_){
_start:
{
lean_object* v_res_582_; 
{
struct lean_results_1 _res = l_Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0(v_ref_577_, v_msgData_578_, v___y_579_, v___y_580_);
v_res_582_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_582_, 0, _res.v0);
}
lean_dec(v___y_580_);
lean_dec_ref(v___y_579_);
lean_dec(v_ref_577_);
return v_res_582_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addSuggestion(lean_object* v_ref_583_, lean_object* v_s_584_, lean_object* v_origSpan_x3f_585_, lean_object* v_header_586_, lean_object* v_codeActionPrefix_x3f_587_, uint8_t v_diffGranularity_588_, lean_object* v_footer_589_, lean_object* v_a_590_, lean_object* v_a_591_){
_start:
{
lean_object* v___x_593_; lean_object* v_hintSuggestion_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; uint8_t v___x_598_; lean_object* v___y_599_; uint8_t v___y_600_; 
v___x_593_ = lean_box(0);
v_hintSuggestion_594_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_hintSuggestion_594_, 0, v_s_584_);
lean_ctor_set(v_hintSuggestion_594_, 1, v_origSpan_x3f_585_);
lean_ctor_set(v_hintSuggestion_594_, 2, v___x_593_);
lean_ctor_set_uint8(v_hintSuggestion_594_, sizeof(void*)*3, v_diffGranularity_588_);
v___x_595_ = lean_unsigned_to_nat(1u);
v___x_596_ = lean_mk_empty_array_with_capacity(v___x_595_);
v___x_597_ = lean_array_push(v___x_596_, v_hintSuggestion_594_);
v___x_598_ = 0;
lean_inc(v_ref_583_);
{
struct lean_results_1 _res = l_Lean_Meta_Hint_mkSuggestionsMessage(v___x_597_, v_ref_583_, v_codeActionPrefix_x3f_587_, v___x_598_, v_a_590_, v_a_591_);
v___y_599_ = _res.v0;
v___y_600_ = _res.v1;
}
lean_dec_ref(v___x_597_);
if (v___y_600_ == 0)
{
lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___y_604_; uint8_t v___y_605_; 
v___x_601_ = l_Lean_stringToMessageData(v_header_586_);
v___x_602_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_602_, 0, v___x_601_);
lean_ctor_set(v___x_602_, 1, v___y_599_);
v___x_603_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_603_, 0, v___x_602_);
lean_ctor_set(v___x_603_, 1, v_footer_589_);
{
struct lean_results_1 _res = l_Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0(v_ref_583_, v___x_603_, v_a_590_, v_a_591_);
v___y_604_ = _res.v0;
v___y_605_ = _res.v1;
}
lean_dec(v_ref_583_);
struct lean_results_1 _res = {v___y_604_, v___y_605_};
return _res;
}
else
{
uint8_t v_tag_606_; 
lean_dec_ref(v_footer_589_);
lean_dec_ref(v_header_586_);
lean_dec(v_ref_583_);
v_tag_606_ = 1;
struct lean_results_1 _res = {v___y_599_, v_tag_606_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_TryThis_addSuggestion___boxed(lean_object* v_ref_607_, lean_object* v_s_608_, lean_object* v_origSpan_x3f_609_, lean_object* v_header_610_, lean_object* v_codeActionPrefix_x3f_611_, lean_object* v_diffGranularity_612_, lean_object* v_footer_613_, lean_object* v_a_614_, lean_object* v_a_615_, lean_object* v_a_616_){
_start:
{
uint8_t v_diffGranularity_boxed_617_; lean_object* v_res_618_; 
v_diffGranularity_boxed_617_ = lean_unbox(v_diffGranularity_612_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_addSuggestion(v_ref_607_, v_s_608_, v_origSpan_x3f_609_, v_header_610_, v_codeActionPrefix_x3f_611_, v_diffGranularity_boxed_617_, v_footer_613_, v_a_614_, v_a_615_);
v_res_618_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_618_, 0, _res.v0);
}
lean_dec(v_a_615_);
lean_dec_ref(v_a_614_);
return v_res_618_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Meta_Tactic_TryThis_addSuggestions_spec__1_spec__1___redArg(lean_object* v_msg_619_, lean_object* v___y_620_, lean_object* v___y_621_){
_start:
{
lean_object* v_ref_623_; lean_object* v___y_624_; uint8_t v___y_625_; lean_object* v___x_626_; uint8_t v_tag_627_; 
v_ref_623_ = lean_ctor_get(v___y_620_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__1(v_msg_619_, v___y_620_, v___y_621_);
v___y_624_ = _res.v0;
v___y_625_ = _res.v1;
}
lean_inc(v_ref_623_);
v___x_626_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_626_, 0, v_ref_623_);
lean_ctor_set(v___x_626_, 1, v___y_624_);
v_tag_627_ = 1;
struct lean_results_1 _res = {v___x_626_, v_tag_627_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Meta_Tactic_TryThis_addSuggestions_spec__1_spec__1___redArg___boxed(lean_object* v_msg_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_){
_start:
{
lean_object* v_res_632_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Meta_Tactic_TryThis_addSuggestions_spec__1_spec__1___redArg(v_msg_628_, v___y_629_, v___y_630_);
v_res_632_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_632_, 0, _res.v0);
}
lean_dec(v___y_630_);
lean_dec_ref(v___y_629_);
return v_res_632_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Meta_Tactic_TryThis_addSuggestions_spec__1___redArg(lean_object* v_ref_633_, lean_object* v_msg_634_, lean_object* v___y_635_, lean_object* v___y_636_){
_start:
{
lean_object* v_toCold_638_; lean_object* v_currRecDepth_639_; lean_object* v_ref_640_; uint16_t v_optionFlags_641_; uint8_t v_suppressElabErrors_642_; uint8_t v_checkDeprecated_643_; uint8_t v_isRecordingDeps_644_; lean_object* v_ref_645_; lean_object* v___x_646_; lean_object* v___y_647_; uint8_t v___y_648_; 
v_toCold_638_ = lean_ctor_get(v___y_635_, 0);
v_currRecDepth_639_ = lean_ctor_get(v___y_635_, 1);
v_ref_640_ = lean_ctor_get(v___y_635_, 2);
v_optionFlags_641_ = lean_ctor_get_uint16(v___y_635_, sizeof(void*)*3);
v_suppressElabErrors_642_ = lean_ctor_get_uint8(v___y_635_, sizeof(void*)*3 + 2);
v_checkDeprecated_643_ = lean_ctor_get_uint8(v___y_635_, sizeof(void*)*3 + 3);
v_isRecordingDeps_644_ = lean_ctor_get_uint8(v___y_635_, sizeof(void*)*3 + 4);
v_ref_645_ = l_Lean_replaceRef(v_ref_633_, v_ref_640_);
lean_inc(v_currRecDepth_639_);
lean_inc_ref(v_toCold_638_);
v___x_646_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_646_, 0, v_toCold_638_);
lean_ctor_set(v___x_646_, 1, v_currRecDepth_639_);
lean_ctor_set(v___x_646_, 2, v_ref_645_);
lean_ctor_set_uint16(v___x_646_, sizeof(void*)*3, v_optionFlags_641_);
lean_ctor_set_uint8(v___x_646_, sizeof(void*)*3 + 2, v_suppressElabErrors_642_);
lean_ctor_set_uint8(v___x_646_, sizeof(void*)*3 + 3, v_checkDeprecated_643_);
lean_ctor_set_uint8(v___x_646_, sizeof(void*)*3 + 4, v_isRecordingDeps_644_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Meta_Tactic_TryThis_addSuggestions_spec__1_spec__1___redArg(v_msg_634_, v___x_646_, v___y_636_);
v___y_647_ = _res.v0;
v___y_648_ = _res.v1;
}
lean_dec_ref_known(v___x_646_, 3);
struct lean_results_1 _res = {v___y_647_, v___y_648_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Meta_Tactic_TryThis_addSuggestions_spec__1___redArg___boxed(lean_object* v_ref_649_, lean_object* v_msg_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_){
_start:
{
lean_object* v_res_654_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Meta_Tactic_TryThis_addSuggestions_spec__1___redArg(v_ref_649_, v_msg_650_, v___y_651_, v___y_652_);
v_res_654_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_654_, 0, _res.v0);
}
lean_dec(v___y_652_);
lean_dec_ref(v___y_651_);
lean_dec(v_ref_649_);
return v_res_654_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addSuggestions_spec__0(lean_object* v_origSpan_x3f_655_, uint8_t v_diffGranularity_656_, size_t v_sz_657_, size_t v_i_658_, lean_object* v_bs_659_){
_start:
{
uint8_t v___x_660_; 
v___x_660_ = lean_usize_dec_lt(v_i_658_, v_sz_657_);
if (v___x_660_ == 0)
{
lean_dec(v_origSpan_x3f_655_);
return v_bs_659_;
}
else
{
lean_object* v_v_661_; lean_object* v___x_662_; lean_object* v_bs_x27_663_; lean_object* v___x_664_; lean_object* v___x_665_; size_t v___x_666_; size_t v___x_667_; lean_object* v___x_668_; 
v_v_661_ = lean_array_uget(v_bs_659_, v_i_658_);
v___x_662_ = lean_unsigned_to_nat(0u);
v_bs_x27_663_ = lean_array_uset(v_bs_659_, v_i_658_, v___x_662_);
v___x_664_ = lean_box(0);
lean_inc(v_origSpan_x3f_655_);
v___x_665_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_665_, 0, v_v_661_);
lean_ctor_set(v___x_665_, 1, v_origSpan_x3f_655_);
lean_ctor_set(v___x_665_, 2, v___x_664_);
lean_ctor_set_uint8(v___x_665_, sizeof(void*)*3, v_diffGranularity_656_);
v___x_666_ = ((size_t)1ULL);
v___x_667_ = lean_usize_add(v_i_658_, v___x_666_);
v___x_668_ = lean_array_uset(v_bs_x27_663_, v_i_658_, v___x_665_);
v_i_658_ = v___x_667_;
v_bs_659_ = v___x_668_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addSuggestions_spec__0___boxed(lean_object* v_origSpan_x3f_670_, lean_object* v_diffGranularity_671_, lean_object* v_sz_672_, lean_object* v_i_673_, lean_object* v_bs_674_){
_start:
{
uint8_t v_diffGranularity_boxed_675_; size_t v_sz_boxed_676_; size_t v_i_boxed_677_; lean_object* v_res_678_; 
v_diffGranularity_boxed_675_ = lean_unbox(v_diffGranularity_671_);
v_sz_boxed_676_ = lean_unbox_usize(v_sz_672_);
lean_dec(v_sz_672_);
v_i_boxed_677_ = lean_unbox_usize(v_i_673_);
lean_dec(v_i_673_);
v_res_678_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addSuggestions_spec__0(v_origSpan_x3f_670_, v_diffGranularity_boxed_675_, v_sz_boxed_676_, v_i_boxed_677_, v_bs_674_);
return v_res_678_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_TryThis_addSuggestions___redArg___closed__1(void){
_start:
{
lean_object* v___x_680_; lean_object* v___x_681_; 
v___x_680_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addSuggestions___redArg___closed__0));
v___x_681_ = l_Lean_stringToMessageData(v___x_680_);
return v___x_681_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addSuggestions___redArg(lean_object* v_ref_682_, lean_object* v_suggestions_683_, lean_object* v_origSpan_x3f_684_, lean_object* v_header_685_, lean_object* v_codeActionPrefix_x3f_686_, uint8_t v_diffGranularity_687_, lean_object* v_footer_688_, lean_object* v_a_689_, lean_object* v_a_690_){
_start:
{
lean_object* v___y_693_; lean_object* v___y_694_; lean_object* v___x_707_; lean_object* v___x_708_; uint8_t v___x_709_; 
v___x_707_ = lean_array_get_size(v_suggestions_683_);
v___x_708_ = lean_unsigned_to_nat(0u);
v___x_709_ = lean_nat_dec_eq(v___x_707_, v___x_708_);
if (v___x_709_ == 0)
{
v___y_693_ = v_a_689_;
v___y_694_ = v_a_690_;
goto v___jp_692_;
}
else
{
lean_object* v___x_710_; lean_object* v___y_711_; uint8_t v___y_712_; 
lean_dec_ref(v_footer_688_);
lean_dec(v_codeActionPrefix_x3f_686_);
lean_dec_ref(v_header_685_);
lean_dec(v_origSpan_x3f_684_);
lean_dec_ref(v_suggestions_683_);
v___x_710_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_addSuggestions___redArg___closed__1, &l_Lean_Meta_Tactic_TryThis_addSuggestions___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_TryThis_addSuggestions___redArg___closed__1);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Meta_Tactic_TryThis_addSuggestions_spec__1___redArg(v_ref_682_, v___x_710_, v_a_689_, v_a_690_);
v___y_711_ = _res.v0;
v___y_712_ = _res.v1;
}
lean_dec(v_ref_682_);
struct lean_results_1 _res = {v___y_711_, v___y_712_};
return _res;
}
v___jp_692_:
{
size_t v_sz_695_; size_t v___x_696_; lean_object* v_hintSuggestions_697_; uint8_t v___x_698_; lean_object* v___y_699_; uint8_t v___y_700_; 
v_sz_695_ = lean_array_size(v_suggestions_683_);
v___x_696_ = ((size_t)0ULL);
v_hintSuggestions_697_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addSuggestions_spec__0(v_origSpan_x3f_684_, v_diffGranularity_687_, v_sz_695_, v___x_696_, v_suggestions_683_);
v___x_698_ = 1;
lean_inc(v_ref_682_);
{
struct lean_results_1 _res = l_Lean_Meta_Hint_mkSuggestionsMessage(v_hintSuggestions_697_, v_ref_682_, v_codeActionPrefix_x3f_686_, v___x_698_, v___y_693_, v___y_694_);
v___y_699_ = _res.v0;
v___y_700_ = _res.v1;
}
lean_dec_ref(v_hintSuggestions_697_);
if (v___y_700_ == 0)
{
lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___y_704_; uint8_t v___y_705_; 
v___x_701_ = l_Lean_stringToMessageData(v_header_685_);
v___x_702_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_702_, 0, v___x_701_);
lean_ctor_set(v___x_702_, 1, v___y_699_);
v___x_703_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_703_, 0, v___x_702_);
lean_ctor_set(v___x_703_, 1, v_footer_688_);
{
struct lean_results_1 _res = l_Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0(v_ref_682_, v___x_703_, v___y_693_, v___y_694_);
v___y_704_ = _res.v0;
v___y_705_ = _res.v1;
}
lean_dec(v_ref_682_);
struct lean_results_1 _res = {v___y_704_, v___y_705_};
return _res;
}
else
{
uint8_t v_tag_706_; 
lean_dec_ref(v_footer_688_);
lean_dec_ref(v_header_685_);
lean_dec(v_ref_682_);
v_tag_706_ = 1;
struct lean_results_1 _res = {v___y_699_, v_tag_706_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_TryThis_addSuggestions___redArg___boxed(lean_object* v_ref_713_, lean_object* v_suggestions_714_, lean_object* v_origSpan_x3f_715_, lean_object* v_header_716_, lean_object* v_codeActionPrefix_x3f_717_, lean_object* v_diffGranularity_718_, lean_object* v_footer_719_, lean_object* v_a_720_, lean_object* v_a_721_, lean_object* v_a_722_){
_start:
{
uint8_t v_diffGranularity_boxed_723_; lean_object* v_res_724_; 
v_diffGranularity_boxed_723_ = lean_unbox(v_diffGranularity_718_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_addSuggestions___redArg(v_ref_713_, v_suggestions_714_, v_origSpan_x3f_715_, v_header_716_, v_codeActionPrefix_x3f_717_, v_diffGranularity_boxed_723_, v_footer_719_, v_a_720_, v_a_721_);
v_res_724_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_724_, 0, _res.v0);
}
lean_dec(v_a_721_);
lean_dec_ref(v_a_720_);
return v_res_724_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addSuggestions(lean_object* v_ref_725_, lean_object* v_suggestions_726_, lean_object* v_origSpan_x3f_727_, lean_object* v_header_728_, lean_object* v_style_x3f_729_, lean_object* v_codeActionPrefix_x3f_730_, uint8_t v_diffGranularity_731_, lean_object* v_footer_732_, lean_object* v_a_733_, lean_object* v_a_734_){
_start:
{
return l_Lean_Meta_Tactic_TryThis_addSuggestions___redArg(v_ref_725_, v_suggestions_726_, v_origSpan_x3f_727_, v_header_728_, v_codeActionPrefix_x3f_730_, v_diffGranularity_731_, v_footer_732_, v_a_733_, v_a_734_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_TryThis_addSuggestions___boxed(lean_object* v_ref_738_, lean_object* v_suggestions_739_, lean_object* v_origSpan_x3f_740_, lean_object* v_header_741_, lean_object* v_style_x3f_742_, lean_object* v_codeActionPrefix_x3f_743_, lean_object* v_diffGranularity_744_, lean_object* v_footer_745_, lean_object* v_a_746_, lean_object* v_a_747_, lean_object* v_a_748_){
_start:
{
uint8_t v_diffGranularity_boxed_749_; lean_object* v_res_750_; 
v_diffGranularity_boxed_749_ = lean_unbox(v_diffGranularity_744_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_addSuggestions(v_ref_738_, v_suggestions_739_, v_origSpan_x3f_740_, v_header_741_, v_style_x3f_742_, v_codeActionPrefix_x3f_743_, v_diffGranularity_boxed_749_, v_footer_745_, v_a_746_, v_a_747_);
v_res_750_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_750_, 0, _res.v0);
}
lean_dec(v_a_747_);
lean_dec_ref(v_a_746_);
lean_dec(v_style_x3f_742_);
return v_res_750_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Meta_Tactic_TryThis_addSuggestions_spec__1(lean_object* v_00_u03b1_751_, lean_object* v_ref_752_, lean_object* v_msg_753_, lean_object* v___y_754_, lean_object* v___y_755_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_Meta_Tactic_TryThis_addSuggestions_spec__1___redArg(v_ref_752_, v_msg_753_, v___y_754_, v___y_755_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Meta_Tactic_TryThis_addSuggestions_spec__1___boxed(lean_object* v_00_u03b1_759_, lean_object* v_ref_760_, lean_object* v_msg_761_, lean_object* v___y_762_, lean_object* v___y_763_, lean_object* v___y_764_){
_start:
{
lean_object* v_res_765_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Meta_Tactic_TryThis_addSuggestions_spec__1(v_00_u03b1_759_, v_ref_760_, v_msg_761_, v___y_762_, v___y_763_);
v_res_765_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_765_, 0, _res.v0);
}
lean_dec(v___y_763_);
lean_dec_ref(v___y_762_);
lean_dec(v_ref_760_);
return v_res_765_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Meta_Tactic_TryThis_addSuggestions_spec__1_spec__1(lean_object* v_00_u03b1_766_, lean_object* v_msg_767_, lean_object* v___y_768_, lean_object* v___y_769_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Meta_Tactic_TryThis_addSuggestions_spec__1_spec__1___redArg(v_msg_767_, v___y_768_, v___y_769_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Meta_Tactic_TryThis_addSuggestions_spec__1_spec__1___boxed(lean_object* v_00_u03b1_773_, lean_object* v_msg_774_, lean_object* v___y_775_, lean_object* v___y_776_, lean_object* v___y_777_){
_start:
{
lean_object* v_res_778_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Meta_Tactic_TryThis_addSuggestions_spec__1_spec__1(v_00_u03b1_773_, v_msg_774_, v___y_775_, v___y_776_);
v_res_778_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_778_, 0, _res.v0);
}
lean_dec(v___y_776_);
lean_dec_ref(v___y_775_);
return v_res_778_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__0___redArg(lean_object* v_a_779_, lean_object* v___y_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_, lean_object* v___y_787_){
_start:
{
lean_object* v___x_789_; 
lean_inc(v___y_781_);
lean_inc_ref(v___y_780_);
v___x_789_ = lean_apply_2(v_a_779_, v___y_780_, v___y_781_);
return l_Lean_Elab_Term_withoutErrToSorryImp___redArg(v___x_789_, v___y_782_, v___y_783_, v___y_784_, v___y_785_, v___y_786_, v___y_787_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__0___redArg___boxed(lean_object* v_a_792_, lean_object* v___y_793_, lean_object* v___y_794_, lean_object* v___y_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_, lean_object* v___y_801_){
_start:
{
lean_object* v_res_802_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__0___redArg(v_a_792_, v___y_793_, v___y_794_, v___y_795_, v___y_796_, v___y_797_, v___y_798_, v___y_799_, v___y_800_);
v_res_802_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_802_, 0, _res.v0);
}
lean_dec(v___y_800_);
lean_dec_ref(v___y_799_);
lean_dec(v___y_798_);
lean_dec_ref(v___y_797_);
lean_dec(v___y_796_);
lean_dec_ref(v___y_795_);
lean_dec(v___y_794_);
lean_dec_ref(v___y_793_);
return v_res_802_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__0(lean_object* v_00_u03b1_803_, lean_object* v_a_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_, lean_object* v___y_809_, lean_object* v___y_810_, lean_object* v___y_811_, lean_object* v___y_812_){
_start:
{
return l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__0___redArg(v_a_804_, v___y_805_, v___y_806_, v___y_807_, v___y_808_, v___y_809_, v___y_810_, v___y_811_, v___y_812_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__0___boxed(lean_object* v_00_u03b1_816_, lean_object* v_a_817_, lean_object* v___y_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_){
_start:
{
lean_object* v_res_827_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__0(v_00_u03b1_816_, v_a_817_, v___y_818_, v___y_819_, v___y_820_, v___y_821_, v___y_822_, v___y_823_, v___y_824_, v___y_825_);
v_res_827_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_827_, 0, _res.v0);
}
lean_dec(v___y_825_);
lean_dec_ref(v___y_824_);
lean_dec(v___y_823_);
lean_dec_ref(v___y_822_);
lean_dec(v___y_821_);
lean_dec_ref(v___y_820_);
lean_dec(v___y_819_);
lean_dec_ref(v___y_818_);
return v_res_827_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__1___redArg(lean_object* v_e_828_, lean_object* v___y_829_){
_start:
{
uint8_t v___x_831_; 
v___x_831_ = l_Lean_Expr_hasMVar(v_e_828_);
if (v___x_831_ == 0)
{
uint8_t v_tag_832_; 
v_tag_832_ = 0;
struct lean_results_1 _res = {v_e_828_, v_tag_832_};
return _res;
}
else
{
lean_object* v___x_833_; lean_object* v_mctx_834_; lean_object* v___x_835_; lean_object* v_fst_836_; lean_object* v_snd_837_; lean_object* v___x_838_; lean_object* v_cache_839_; lean_object* v_zetaDeltaFVarIds_840_; lean_object* v_postponed_841_; lean_object* v_diag_842_; lean_object* v___x_844_; uint8_t v_isShared_845_; uint8_t v_isSharedCheck_851_; 
v___x_833_ = lean_st_ref_get(v___y_829_);
v_mctx_834_ = lean_ctor_get(v___x_833_, 0);
lean_inc_ref(v_mctx_834_);
lean_dec(v___x_833_);
v___x_835_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_828_, v_mctx_834_);
v_fst_836_ = lean_ctor_get(v___x_835_, 0);
lean_inc(v_fst_836_);
v_snd_837_ = lean_ctor_get(v___x_835_, 1);
lean_inc(v_snd_837_);
lean_dec_ref(v___x_835_);
v___x_838_ = lean_st_ref_take(v___y_829_);
v_cache_839_ = lean_ctor_get(v___x_838_, 1);
v_zetaDeltaFVarIds_840_ = lean_ctor_get(v___x_838_, 2);
v_postponed_841_ = lean_ctor_get(v___x_838_, 3);
v_diag_842_ = lean_ctor_get(v___x_838_, 4);
v_isSharedCheck_851_ = !lean_is_exclusive(v___x_838_);
if (v_isSharedCheck_851_ == 0)
{
lean_object* v_unused_852_; 
v_unused_852_ = lean_ctor_get(v___x_838_, 0);
lean_dec(v_unused_852_);
v___x_844_ = v___x_838_;
v_isShared_845_ = v_isSharedCheck_851_;
goto v_resetjp_843_;
}
else
{
lean_inc(v_diag_842_);
lean_inc(v_postponed_841_);
lean_inc(v_zetaDeltaFVarIds_840_);
lean_inc(v_cache_839_);
lean_dec(v___x_838_);
v___x_844_ = lean_box(0);
v_isShared_845_ = v_isSharedCheck_851_;
goto v_resetjp_843_;
}
v_resetjp_843_:
{
lean_object* v___x_847_; 
if (v_isShared_845_ == 0)
{
lean_ctor_set(v___x_844_, 0, v_snd_837_);
v___x_847_ = v___x_844_;
goto v_reusejp_846_;
}
else
{
lean_object* v_reuseFailAlloc_850_; 
v_reuseFailAlloc_850_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_850_, 0, v_snd_837_);
lean_ctor_set(v_reuseFailAlloc_850_, 1, v_cache_839_);
lean_ctor_set(v_reuseFailAlloc_850_, 2, v_zetaDeltaFVarIds_840_);
lean_ctor_set(v_reuseFailAlloc_850_, 3, v_postponed_841_);
lean_ctor_set(v_reuseFailAlloc_850_, 4, v_diag_842_);
v___x_847_ = v_reuseFailAlloc_850_;
goto v_reusejp_846_;
}
v_reusejp_846_:
{
lean_object* v___x_848_; uint8_t v_tag_849_; 
v___x_848_ = lean_st_ref_put(v___y_829_, v___x_847_);
v_tag_849_ = 0;
struct lean_results_1 _res = {v_fst_836_, v_tag_849_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__1___redArg___boxed(lean_object* v_e_853_, lean_object* v___y_854_, lean_object* v___y_855_){
_start:
{
lean_object* v_res_856_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__1___redArg(v_e_853_, v___y_854_);
v_res_856_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_856_, 0, _res.v0);
}
lean_dec(v___y_854_);
return v_res_856_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__1(lean_object* v_e_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__1___redArg(v_e_857_, v___y_863_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__1___boxed(lean_object* v_e_869_, lean_object* v___y_870_, lean_object* v___y_871_, lean_object* v___y_872_, lean_object* v___y_873_, lean_object* v___y_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_, lean_object* v___y_878_){
_start:
{
lean_object* v_res_879_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__1(v_e_869_, v___y_870_, v___y_871_, v___y_872_, v___y_873_, v___y_874_, v___y_875_, v___y_876_, v___y_877_);
v_res_879_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_879_, 0, _res.v0);
}
lean_dec(v___y_877_);
lean_dec_ref(v___y_876_);
lean_dec(v___y_875_);
lean_dec_ref(v___y_874_);
lean_dec(v___y_873_);
lean_dec_ref(v___y_872_);
lean_dec(v___y_871_);
lean_dec_ref(v___y_870_);
return v_res_879_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__2___redArg(lean_object* v_msg_880_, lean_object* v___y_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_){
_start:
{
lean_object* v_ref_886_; lean_object* v___y_887_; uint8_t v___y_888_; lean_object* v___x_889_; uint8_t v_tag_890_; 
v_ref_886_ = lean_ctor_get(v___y_883_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSuggestion_spec__0(v_msg_880_, v___y_881_, v___y_882_, v___y_883_, v___y_884_);
v___y_887_ = _res.v0;
v___y_888_ = _res.v1;
}
lean_inc(v_ref_886_);
v___x_889_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_889_, 0, v_ref_886_);
lean_ctor_set(v___x_889_, 1, v___y_887_);
v_tag_890_ = 1;
struct lean_results_1 _res = {v___x_889_, v_tag_890_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__2___redArg___boxed(lean_object* v_msg_891_, lean_object* v___y_892_, lean_object* v___y_893_, lean_object* v___y_894_, lean_object* v___y_895_, lean_object* v___y_896_){
_start:
{
lean_object* v_res_897_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__2___redArg(v_msg_891_, v___y_892_, v___y_893_, v___y_894_, v___y_895_);
v_res_897_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_897_, 0, _res.v0);
}
lean_dec(v___y_895_);
lean_dec_ref(v___y_894_);
lean_dec(v___y_893_);
lean_dec_ref(v___y_892_);
return v_res_897_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState___closed__1(void){
_start:
{
lean_object* v___x_899_; lean_object* v___x_900_; 
v___x_899_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState___closed__0));
v___x_900_ = l_Lean_stringToMessageData(v___x_899_);
return v___x_900_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState(lean_object* v_initialState_901_, lean_object* v_tac_902_, lean_object* v_expectedType_x3f_903_, lean_object* v_a_904_, lean_object* v_a_905_, lean_object* v_a_906_, lean_object* v_a_907_, lean_object* v_a_908_, lean_object* v_a_909_, lean_object* v_a_910_, lean_object* v_a_911_){
_start:
{
lean_object* v___y_913_; uint8_t v___y_914_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_saveState___redArg(v_a_905_, v_a_907_, v_a_909_, v_a_911_);
v___y_913_ = _res.v0;
v___y_914_ = _res.v1;
}
if (v___y_914_ == 0)
{
uint8_t v___x_915_; lean_object* v_a_917_; lean_object* v_a_922_; lean_object* v___y_926_; uint8_t v___y_927_; 
v___x_915_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_SavedState_restore___redArg(v_initialState_901_, v___x_915_, v_a_905_, v_a_906_, v_a_907_, v_a_908_, v_a_909_, v_a_910_, v_a_911_);
v___y_926_ = _res.v0;
v___y_927_ = _res.v1;
}
if (v___y_927_ == 0)
{
lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___y_930_; uint8_t v___y_931_; 
lean_dec(v___y_926_);
v___x_928_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalTactic___boxed), 10, 1);
lean_closure_set(v___x_928_, 0, v_tac_902_);
v___x_929_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_withoutRecover___boxed), 11, 2);
lean_closure_set(v___x_929_, 0, lean_box(0));
lean_closure_set(v___x_929_, 1, v___x_928_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__0___redArg(v___x_929_, v_a_904_, v_a_905_, v_a_906_, v_a_907_, v_a_908_, v_a_909_, v_a_910_, v_a_911_);
v___y_930_ = _res.v0;
v___y_931_ = _res.v1;
}
if (v___y_931_ == 0)
{
lean_dec(v___y_930_);
if (lean_obj_tag(v_expectedType_x3f_903_) == 1)
{
lean_object* v_val_932_; lean_object* v___y_933_; uint8_t v___y_934_; 
v_val_932_ = lean_ctor_get(v_expectedType_x3f_903_, 0);
lean_inc(v_val_932_);
lean_dec_ref_known(v_expectedType_x3f_903_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v_a_905_, v_a_908_, v_a_909_, v_a_910_, v_a_911_);
v___y_933_ = _res.v0;
v___y_934_ = _res.v1;
}
if (v___y_934_ == 0)
{
lean_object* v___y_935_; uint8_t v___y_936_; 
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v___y_933_, v_a_908_, v_a_909_, v_a_910_, v_a_911_);
v___y_935_ = _res.v0;
v___y_936_ = _res.v1;
}
if (v___y_936_ == 0)
{
lean_object* v___y_937_; uint8_t v___y_938_; lean_object* v___y_939_; uint8_t v___y_940_; uint8_t v___x_941_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__1___redArg(v___y_935_, v_a_909_);
v___y_937_ = _res.v0;
v___y_938_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__1___redArg(v_val_932_, v_a_909_);
v___y_939_ = _res.v0;
v___y_940_ = _res.v1;
}
v___x_941_ = lean_expr_eqv(v___y_937_, v___y_939_);
lean_dec(v___y_939_);
lean_dec(v___y_937_);
if (v___x_941_ == 0)
{
lean_object* v___x_942_; lean_object* v___y_943_; uint8_t v___y_944_; 
v___x_942_ = lean_obj_once(&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState___closed__1, &l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState___closed__1_once, _init_l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__2___redArg(v___x_942_, v_a_908_, v_a_909_, v_a_910_, v_a_911_);
v___y_943_ = _res.v0;
v___y_944_ = _res.v1;
}
v_a_917_ = v___y_943_;
goto v___jp_916_;
}
else
{
lean_object* v___x_945_; 
v___x_945_ = lean_box(0);
v_a_922_ = v___x_945_;
goto v___jp_921_;
}
}
else
{
lean_dec(v_val_932_);
v_a_917_ = v___y_935_;
goto v___jp_916_;
}
}
else
{
lean_dec(v_val_932_);
v_a_917_ = v___y_933_;
goto v___jp_916_;
}
}
else
{
lean_object* v___x_946_; 
lean_dec(v_expectedType_x3f_903_);
v___x_946_ = lean_box(0);
v_a_922_ = v___x_946_;
goto v___jp_921_;
}
}
else
{
lean_dec(v_expectedType_x3f_903_);
v_a_917_ = v___y_930_;
goto v___jp_916_;
}
}
else
{
lean_dec(v___y_913_);
lean_dec(v_expectedType_x3f_903_);
lean_dec(v_tac_902_);
struct lean_results_1 _res = {v___y_926_, v___y_927_};
return _res;
}
v___jp_916_:
{
lean_object* v___y_918_; uint8_t v___y_919_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_SavedState_restore___redArg(v___y_913_, v___x_915_, v_a_905_, v_a_906_, v_a_907_, v_a_908_, v_a_909_, v_a_910_, v_a_911_);
v___y_918_ = _res.v0;
v___y_919_ = _res.v1;
}
if (v___y_919_ == 0)
{
uint8_t v_tag_920_; 
lean_dec(v___y_918_);
v_tag_920_ = 1;
struct lean_results_1 _res = {v_a_917_, v_tag_920_};
return _res;
}
else
{
lean_dec_ref(v_a_917_);
struct lean_results_1 _res = {v___y_918_, v___y_919_};
return _res;
}
}
v___jp_921_:
{
lean_object* v___y_923_; uint8_t v___y_924_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_SavedState_restore___redArg(v___y_913_, v___x_915_, v_a_905_, v_a_906_, v_a_907_, v_a_908_, v_a_909_, v_a_910_, v_a_911_);
v___y_923_ = _res.v0;
v___y_924_ = _res.v1;
}
if (v___y_924_ == 0)
{
uint8_t v_tag_925_; 
lean_dec(v___y_923_);
v_tag_925_ = 0;
struct lean_results_1 _res = {v_a_922_, v_tag_925_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_923_, v___y_924_};
return _res;
}
}
}
else
{
uint8_t v_tag_947_; 
lean_dec(v_expectedType_x3f_903_);
lean_dec(v_tac_902_);
lean_dec_ref(v_initialState_901_);
v_tag_947_ = 1;
struct lean_results_1 _res = {v___y_913_, v_tag_947_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState___boxed(lean_object* v_initialState_948_, lean_object* v_tac_949_, lean_object* v_expectedType_x3f_950_, lean_object* v_a_951_, lean_object* v_a_952_, lean_object* v_a_953_, lean_object* v_a_954_, lean_object* v_a_955_, lean_object* v_a_956_, lean_object* v_a_957_, lean_object* v_a_958_, lean_object* v_a_959_){
_start:
{
lean_object* v_res_960_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState(v_initialState_948_, v_tac_949_, v_expectedType_x3f_950_, v_a_951_, v_a_952_, v_a_953_, v_a_954_, v_a_955_, v_a_956_, v_a_957_, v_a_958_);
v_res_960_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_960_, 0, _res.v0);
}
lean_dec(v_a_958_);
lean_dec_ref(v_a_957_);
lean_dec(v_a_956_);
lean_dec_ref(v_a_955_);
lean_dec(v_a_954_);
lean_dec_ref(v_a_953_);
lean_dec(v_a_952_);
lean_dec_ref(v_a_951_);
return v_res_960_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__2(lean_object* v_00_u03b1_961_, lean_object* v_msg_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__2___redArg(v_msg_962_, v___y_967_, v___y_968_, v___y_969_, v___y_970_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__2___boxed(lean_object* v_00_u03b1_974_, lean_object* v_msg_975_, lean_object* v___y_976_, lean_object* v___y_977_, lean_object* v___y_978_, lean_object* v___y_979_, lean_object* v___y_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_){
_start:
{
lean_object* v_res_985_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__2(v_00_u03b1_974_, v_msg_975_, v___y_976_, v___y_977_, v___y_978_, v___y_979_, v___y_980_, v___y_981_, v___y_982_, v___y_983_);
v_res_985_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_985_, 0, _res.v0);
}
lean_dec(v___y_983_);
lean_dec_ref(v___y_982_);
lean_dec(v___y_981_);
lean_dec_ref(v___y_980_);
lean_dec(v___y_979_);
lean_dec_ref(v___y_978_);
lean_dec(v___y_977_);
lean_dec_ref(v___y_976_);
return v_res_985_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_TryThis_isValidTactic(lean_object* v_initialState_986_, lean_object* v_tac_987_, lean_object* v_expectedType_x3f_988_, lean_object* v_a_989_, lean_object* v_a_990_, lean_object* v_a_991_, lean_object* v_a_992_, lean_object* v_a_993_, lean_object* v_a_994_, lean_object* v_a_995_, lean_object* v_a_996_){
_start:
{
lean_object* v___y_998_; uint8_t v___y_999_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_saveState___redArg(v_a_990_, v_a_992_, v_a_994_, v_a_996_);
v___y_998_ = _res.v0;
v___y_999_ = _res.v1;
}
if (v___y_999_ == 0)
{
lean_object* v___y_1000_; uint8_t v___y_1001_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState(v_initialState_986_, v_tac_987_, v_expectedType_x3f_988_, v_a_989_, v_a_990_, v_a_991_, v_a_992_, v_a_993_, v_a_994_, v_a_995_, v_a_996_);
v___y_1000_ = _res.v0;
v___y_1001_ = _res.v1;
}
if (v___y_1001_ == 0)
{
uint8_t v___x_1002_; uint8_t v_tag_1003_; lean_object* v___x_1004_; 
lean_dec(v___y_1000_);
lean_dec(v___y_998_);
v___x_1002_ = 1;
v_tag_1003_ = 0;
v___x_1004_ = lean_box(v___x_1002_);
struct lean_results_1 _res = {v___x_1004_, v_tag_1003_};
return _res;
}
else
{
uint8_t v___x_1005_; 
v___x_1005_ = l_Lean_Exception_isInterrupt(v___y_1000_);
if (v___x_1005_ == 0)
{
uint8_t v___x_1006_; 
lean_inc(v___y_1000_);
v___x_1006_ = l_Lean_Exception_isRuntime(v___y_1000_);
if (v___x_1006_ == 0)
{
lean_object* v___y_1007_; uint8_t v___y_1008_; 
lean_dec(v___y_1000_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_SavedState_restore___redArg(v___y_998_, v___x_1006_, v_a_990_, v_a_991_, v_a_992_, v_a_993_, v_a_994_, v_a_995_, v_a_996_);
v___y_1007_ = _res.v0;
v___y_1008_ = _res.v1;
}
if (v___y_1008_ == 0)
{
uint8_t v_tag_1009_; lean_object* v___x_1010_; 
lean_dec(v___y_1007_);
v_tag_1009_ = 0;
v___x_1010_ = lean_box(v___x_1006_);
struct lean_results_1 _res = {v___x_1010_, v_tag_1009_};
return _res;
}
else
{
uint8_t v_tag_1011_; 
v_tag_1011_ = 1;
struct lean_results_1 _res = {v___y_1007_, v_tag_1011_};
return _res;
}
}
else
{
uint8_t v_tag_1012_; 
lean_dec(v___y_998_);
v_tag_1012_ = 1;
struct lean_results_1 _res = {v___y_1000_, v_tag_1012_};
return _res;
}
}
else
{
uint8_t v_tag_1013_; 
lean_dec(v___y_998_);
v_tag_1013_ = 1;
struct lean_results_1 _res = {v___y_1000_, v_tag_1013_};
return _res;
}
}
}
else
{
uint8_t v_tag_1014_; 
lean_dec(v_expectedType_x3f_988_);
lean_dec(v_tac_987_);
lean_dec_ref(v_initialState_986_);
v_tag_1014_ = 1;
struct lean_results_1 _res = {v___y_998_, v_tag_1014_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_TryThis_isValidTactic___boxed(lean_object* v_initialState_1015_, lean_object* v_tac_1016_, lean_object* v_expectedType_x3f_1017_, lean_object* v_a_1018_, lean_object* v_a_1019_, lean_object* v_a_1020_, lean_object* v_a_1021_, lean_object* v_a_1022_, lean_object* v_a_1023_, lean_object* v_a_1024_, lean_object* v_a_1025_, lean_object* v_a_1026_){
_start:
{
lean_object* v_res_1027_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_isValidTactic(v_initialState_1015_, v_tac_1016_, v_expectedType_x3f_1017_, v_a_1018_, v_a_1019_, v_a_1020_, v_a_1021_, v_a_1022_, v_a_1023_, v_a_1024_, v_a_1025_);
v_res_1027_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1027_, 0, _res.v0);
}
lean_dec(v_a_1025_);
lean_dec_ref(v_a_1024_);
lean_dec(v_a_1023_);
lean_dec_ref(v_a_1022_);
lean_dec(v_a_1021_);
lean_dec_ref(v_a_1020_);
lean_dec(v_a_1019_);
lean_dec_ref(v_a_1018_);
return v_res_1027_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__16(void){
_start:
{
lean_object* v___x_1061_; lean_object* v___x_1062_; 
v___x_1061_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__15));
v___x_1062_ = l_Lean_stringToMessageData(v___x_1061_);
return v___x_1062_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__17(void){
_start:
{
lean_object* v___x_1063_; lean_object* v___x_1064_; 
v___x_1063_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__14));
v___x_1064_ = l_Lean_stringToMessageData(v___x_1063_);
return v___x_1064_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic(lean_object* v_tac_1065_, lean_object* v_msg_1066_, lean_object* v_initialState_1067_, lean_object* v_expectedType_x3f_1068_, lean_object* v_a_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_, lean_object* v_a_1073_, lean_object* v_a_1074_, lean_object* v_a_1075_, lean_object* v_a_1076_){
_start:
{
lean_object* v___y_1078_; uint8_t v___y_1079_; 
lean_inc(v_expectedType_x3f_1068_);
lean_inc(v_tac_1065_);
lean_inc_ref(v_initialState_1067_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_isValidTactic(v_initialState_1067_, v_tac_1065_, v_expectedType_x3f_1068_, v_a_1069_, v_a_1070_, v_a_1071_, v_a_1072_, v_a_1073_, v_a_1074_, v_a_1075_, v_a_1076_);
v___y_1078_ = _res.v0;
v___y_1079_ = _res.v1;
}
if (v___y_1079_ == 0)
{
uint8_t v___x_1080_; 
v___x_1080_ = lean_unbox(v___y_1078_);
if (v___x_1080_ == 0)
{
lean_object* v_ref_1081_; uint8_t v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___y_1102_; uint8_t v___y_1103_; 
v_ref_1081_ = lean_ctor_get(v_a_1075_, 2);
v___x_1082_ = lean_unbox(v___y_1078_);
lean_dec(v___y_1078_);
v___x_1083_ = l_Lean_SourceInfo_fromRef(v_ref_1081_, v___x_1082_);
v___x_1084_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__2));
v___x_1085_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__3));
lean_inc_n(v___x_1083_, 8);
v___x_1086_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1086_, 0, v___x_1083_);
lean_ctor_set(v___x_1086_, 1, v___x_1085_);
v___x_1087_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__5));
v___x_1088_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__7));
v___x_1089_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__9));
v___x_1090_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__11));
v___x_1091_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__12));
v___x_1092_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1092_, 0, v___x_1083_);
lean_ctor_set(v___x_1092_, 1, v___x_1091_);
v___x_1093_ = l_Lean_Syntax_node1(v___x_1083_, v___x_1090_, v___x_1092_);
v___x_1094_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__13));
v___x_1095_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1095_, 0, v___x_1083_);
lean_ctor_set(v___x_1095_, 1, v___x_1094_);
v___x_1096_ = l_Lean_Syntax_node3(v___x_1083_, v___x_1089_, v___x_1093_, v___x_1095_, v_tac_1065_);
v___x_1097_ = l_Lean_Syntax_node1(v___x_1083_, v___x_1088_, v___x_1096_);
v___x_1098_ = l_Lean_Syntax_node1(v___x_1083_, v___x_1087_, v___x_1097_);
v___x_1099_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__14));
v___x_1100_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1100_, 0, v___x_1083_);
lean_ctor_set(v___x_1100_, 1, v___x_1099_);
v___x_1101_ = l_Lean_Syntax_node3(v___x_1083_, v___x_1084_, v___x_1086_, v___x_1098_, v___x_1100_);
lean_inc(v___x_1101_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_isValidTactic(v_initialState_1067_, v___x_1101_, v_expectedType_x3f_1068_, v_a_1069_, v_a_1070_, v_a_1071_, v_a_1072_, v_a_1073_, v_a_1074_, v_a_1075_, v_a_1076_);
v___y_1102_ = _res.v0;
v___y_1103_ = _res.v1;
}
if (v___y_1103_ == 0)
{
uint8_t v___x_1104_; 
v___x_1104_ = lean_unbox(v___y_1102_);
lean_dec(v___y_1102_);
if (v___x_1104_ == 0)
{
lean_object* v___x_1105_; uint8_t v_tag_1106_; 
lean_dec(v___x_1101_);
lean_dec_ref(v_msg_1066_);
v___x_1105_ = lean_box(0);
v_tag_1106_ = 0;
struct lean_results_1 _res = {v___x_1105_, v_tag_1106_};
return _res;
}
else
{
lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; uint8_t v_tag_1113_; 
v___x_1107_ = lean_obj_once(&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__16, &l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__16_once, _init_l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__16);
v___x_1108_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1108_, 0, v___x_1107_);
lean_ctor_set(v___x_1108_, 1, v_msg_1066_);
v___x_1109_ = lean_obj_once(&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__17, &l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__17_once, _init_l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__17);
v___x_1110_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1110_, 0, v___x_1108_);
lean_ctor_set(v___x_1110_, 1, v___x_1109_);
v___x_1111_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1111_, 0, v___x_1101_);
lean_ctor_set(v___x_1111_, 1, v___x_1110_);
v___x_1112_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1112_, 0, v___x_1111_);
v_tag_1113_ = 0;
struct lean_results_1 _res = {v___x_1112_, v_tag_1113_};
return _res;
}
}
else
{
uint8_t v_tag_1114_; 
lean_dec(v___x_1101_);
lean_dec_ref(v_msg_1066_);
v_tag_1114_ = 1;
struct lean_results_1 _res = {v___y_1102_, v_tag_1114_};
return _res;
}
}
else
{
lean_object* v___x_1115_; lean_object* v___x_1116_; uint8_t v_tag_1117_; 
lean_dec(v___y_1078_);
lean_dec(v_expectedType_x3f_1068_);
lean_dec_ref(v_initialState_1067_);
v___x_1115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1115_, 0, v_tac_1065_);
lean_ctor_set(v___x_1115_, 1, v_msg_1066_);
v___x_1116_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1116_, 0, v___x_1115_);
v_tag_1117_ = 0;
struct lean_results_1 _res = {v___x_1116_, v_tag_1117_};
return _res;
}
}
else
{
uint8_t v_tag_1118_; 
lean_dec(v_expectedType_x3f_1068_);
lean_dec_ref(v_initialState_1067_);
lean_dec_ref(v_msg_1066_);
lean_dec(v_tac_1065_);
v_tag_1118_ = 1;
struct lean_results_1 _res = {v___y_1078_, v_tag_1118_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___boxed(lean_object* v_tac_1119_, lean_object* v_msg_1120_, lean_object* v_initialState_1121_, lean_object* v_expectedType_x3f_1122_, lean_object* v_a_1123_, lean_object* v_a_1124_, lean_object* v_a_1125_, lean_object* v_a_1126_, lean_object* v_a_1127_, lean_object* v_a_1128_, lean_object* v_a_1129_, lean_object* v_a_1130_, lean_object* v_a_1131_){
_start:
{
lean_object* v_res_1132_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic(v_tac_1119_, v_msg_1120_, v_initialState_1121_, v_expectedType_x3f_1122_, v_a_1123_, v_a_1124_, v_a_1125_, v_a_1126_, v_a_1127_, v_a_1128_, v_a_1129_, v_a_1130_);
v_res_1132_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1132_, 0, _res.v0);
}
lean_dec(v_a_1130_);
lean_dec_ref(v_a_1129_);
lean_dec(v_a_1128_);
lean_dec_ref(v_a_1127_);
lean_dec(v_a_1126_);
lean_dec_ref(v_a_1125_);
lean_dec(v_a_1124_);
lean_dec_ref(v_a_1123_);
return v_res_1132_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg___closed__1(void){
_start:
{
lean_object* v___x_1134_; lean_object* v___x_1135_; 
v___x_1134_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg___closed__0));
v___x_1135_ = l_Lean_stringToMessageData(v___x_1134_);
return v___x_1135_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg___closed__3(void){
_start:
{
lean_object* v___x_1137_; lean_object* v___x_1138_; 
v___x_1137_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg___closed__2));
v___x_1138_ = l_Lean_stringToMessageData(v___x_1137_);
return v___x_1138_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg___closed__5(void){
_start:
{
lean_object* v___x_1140_; lean_object* v___x_1141_; 
v___x_1140_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg___closed__4));
v___x_1141_ = l_Lean_stringToMessageData(v___x_1140_);
return v___x_1141_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg(lean_object* v_targetKind_1142_, lean_object* v_invalidTactic_1143_){
_start:
{
lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; 
v___x_1144_ = lean_obj_once(&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg___closed__1, &l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg___closed__1_once, _init_l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg___closed__1);
v___x_1145_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1145_, 0, v___x_1144_);
lean_ctor_set(v___x_1145_, 1, v_targetKind_1142_);
v___x_1146_ = lean_obj_once(&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg___closed__3, &l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg___closed__3_once, _init_l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg___closed__3);
v___x_1147_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1147_, 0, v___x_1145_);
lean_ctor_set(v___x_1147_, 1, v___x_1146_);
v___x_1148_ = l_Lean_indentD(v_invalidTactic_1143_);
v___x_1149_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1149_, 0, v___x_1147_);
lean_ctor_set(v___x_1149_, 1, v___x_1148_);
v___x_1150_ = lean_obj_once(&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg___closed__5, &l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg___closed__5_once, _init_l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg___closed__5);
v___x_1151_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1151_, 0, v___x_1149_);
lean_ctor_set(v___x_1151_, 1, v___x_1150_);
return v___x_1151_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1153_; lean_object* v___x_1154_; 
v___x_1153_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__0));
v___x_1154_ = l_Lean_stringToMessageData(v___x_1153_);
return v___x_1154_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1156_; lean_object* v___x_1157_; 
v___x_1156_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__2));
v___x_1157_ = l_Lean_stringToMessageData(v___x_1156_);
return v___x_1157_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0(lean_object* v_e_1170_, uint8_t v_useRefine_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_){
_start:
{
lean_object* v___y_1178_; lean_object* v___y_1179_; lean_object* v_tac_1183_; lean_object* v___y_1191_; uint8_t v___y_1192_; 
lean_inc_ref(v_e_1170_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax(v_e_1170_, v___y_1172_, v___y_1173_, v___y_1174_, v___y_1175_);
v___y_1191_ = _res.v0;
v___y_1192_ = _res.v1;
}
if (v___y_1192_ == 0)
{
if (v_useRefine_1171_ == 0)
{
lean_object* v_ref_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; 
v_ref_1193_ = lean_ctor_get(v___y_1174_, 2);
v___x_1194_ = l_Lean_SourceInfo_fromRef(v_ref_1193_, v_useRefine_1171_);
v___x_1195_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__4));
v___x_1196_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__5));
lean_inc(v___x_1194_);
v___x_1197_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1197_, 0, v___x_1194_);
lean_ctor_set(v___x_1197_, 1, v___x_1195_);
v___x_1198_ = l_Lean_Syntax_node2(v___x_1194_, v___x_1196_, v___x_1197_, v___y_1191_);
v_tac_1183_ = v___x_1198_;
goto v___jp_1182_;
}
else
{
lean_object* v_ref_1199_; uint8_t v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; 
v_ref_1199_ = lean_ctor_get(v___y_1174_, 2);
v___x_1200_ = 0;
v___x_1201_ = l_Lean_SourceInfo_fromRef(v_ref_1199_, v___x_1200_);
v___x_1202_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__6));
v___x_1203_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__7));
lean_inc(v___x_1201_);
v___x_1204_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1204_, 0, v___x_1201_);
lean_ctor_set(v___x_1204_, 1, v___x_1202_);
v___x_1205_ = l_Lean_Syntax_node2(v___x_1201_, v___x_1203_, v___x_1204_, v___y_1191_);
v_tac_1183_ = v___x_1205_;
goto v___jp_1182_;
}
}
else
{
uint8_t v_tag_1206_; 
lean_dec_ref(v_e_1170_);
v_tag_1206_ = 1;
struct lean_results_1 _res = {v___y_1191_, v_tag_1206_};
return _res;
}
v___jp_1177_:
{
lean_object* v___x_1180_; uint8_t v_tag_1181_; 
v___x_1180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1180_, 0, v___y_1178_);
lean_ctor_set(v___x_1180_, 1, v___y_1179_);
v_tag_1181_ = 0;
struct lean_results_1 _res = {v___x_1180_, v_tag_1181_};
return _res;
}
v___jp_1182_:
{
lean_object* v___x_1184_; lean_object* v___y_1185_; uint8_t v___y_1186_; 
v___x_1184_ = l_Lean_MessageData_ofExpr(v_e_1170_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSuggestion_spec__0(v___x_1184_, v___y_1172_, v___y_1173_, v___y_1174_, v___y_1175_);
v___y_1185_ = _res.v0;
v___y_1186_ = _res.v1;
}
if (v_useRefine_1171_ == 0)
{
lean_object* v___x_1187_; lean_object* v___x_1188_; 
v___x_1187_ = lean_obj_once(&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__1, &l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__1_once, _init_l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__1);
v___x_1188_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1188_, 0, v___x_1187_);
lean_ctor_set(v___x_1188_, 1, v___y_1185_);
v___y_1178_ = v_tac_1183_;
v___y_1179_ = v___x_1188_;
goto v___jp_1177_;
}
else
{
lean_object* v___x_1189_; lean_object* v___x_1190_; 
v___x_1189_ = lean_obj_once(&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__3, &l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___closed__3);
v___x_1190_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1190_, 0, v___x_1189_);
lean_ctor_set(v___x_1190_, 1, v___y_1185_);
v___y_1178_ = v_tac_1183_;
v___y_1179_ = v___x_1190_;
goto v___jp_1177_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___boxed(lean_object* v_e_1207_, lean_object* v_useRefine_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_){
_start:
{
uint8_t v_useRefine_boxed_1214_; lean_object* v_res_1215_; 
v_useRefine_boxed_1214_ = lean_unbox(v_useRefine_1208_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0(v_e_1207_, v_useRefine_boxed_1214_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_);
v_res_1215_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1215_, 0, _res.v0);
}
lean_dec(v___y_1212_);
lean_dec_ref(v___y_1211_);
lean_dec(v___y_1210_);
lean_dec_ref(v___y_1209_);
return v_res_1215_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax(lean_object* v_e_1216_, uint8_t v_useRefine_1217_, lean_object* v_a_1218_, lean_object* v_a_1219_, lean_object* v_a_1220_, lean_object* v_a_1221_){
_start:
{
lean_object* v_toCold_1223_; lean_object* v_currRecDepth_1224_; lean_object* v_ref_1225_; uint8_t v_suppressElabErrors_1226_; uint8_t v_checkDeprecated_1227_; uint8_t v_isRecordingDeps_1228_; lean_object* v_fileName_1229_; lean_object* v_fileMap_1230_; lean_object* v_options_1231_; lean_object* v_currNamespace_1232_; lean_object* v_openDecls_1233_; lean_object* v_initHeartbeats_1234_; lean_object* v_maxHeartbeats_1235_; lean_object* v_quotContext_1236_; lean_object* v_currMacroScope_1237_; lean_object* v_cancelTk_x3f_1238_; lean_object* v_inheritedTraceOptions_1239_; lean_object* v___x_1240_; lean_object* v___f_1241_; uint16_t v___y_1243_; lean_object* v___y_1244_; lean_object* v_fileName_1245_; lean_object* v_fileMap_1246_; lean_object* v_currNamespace_1247_; lean_object* v_openDecls_1248_; lean_object* v_initHeartbeats_1249_; lean_object* v_maxHeartbeats_1250_; lean_object* v_quotContext_1251_; lean_object* v_currMacroScope_1252_; lean_object* v_cancelTk_x3f_1253_; lean_object* v_inheritedTraceOptions_1254_; lean_object* v_currRecDepth_1255_; lean_object* v_ref_1256_; uint8_t v_suppressElabErrors_1257_; uint8_t v_checkDeprecated_1258_; uint8_t v_isRecordingDeps_1259_; lean_object* v___y_1260_; uint16_t v___y_1268_; uint8_t v___y_1269_; lean_object* v___y_1270_; lean_object* v___y_1293_; 
v_toCold_1223_ = lean_ctor_get(v_a_1220_, 0);
v_currRecDepth_1224_ = lean_ctor_get(v_a_1220_, 1);
v_ref_1225_ = lean_ctor_get(v_a_1220_, 2);
v_suppressElabErrors_1226_ = lean_ctor_get_uint8(v_a_1220_, sizeof(void*)*3 + 2);
v_checkDeprecated_1227_ = lean_ctor_get_uint8(v_a_1220_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1228_ = lean_ctor_get_uint8(v_a_1220_, sizeof(void*)*3 + 4);
v_fileName_1229_ = lean_ctor_get(v_toCold_1223_, 0);
v_fileMap_1230_ = lean_ctor_get(v_toCold_1223_, 1);
v_options_1231_ = lean_ctor_get(v_toCold_1223_, 2);
v_currNamespace_1232_ = lean_ctor_get(v_toCold_1223_, 4);
v_openDecls_1233_ = lean_ctor_get(v_toCold_1223_, 5);
v_initHeartbeats_1234_ = lean_ctor_get(v_toCold_1223_, 6);
v_maxHeartbeats_1235_ = lean_ctor_get(v_toCold_1223_, 7);
v_quotContext_1236_ = lean_ctor_get(v_toCold_1223_, 8);
v_currMacroScope_1237_ = lean_ctor_get(v_toCold_1223_, 9);
v_cancelTk_x3f_1238_ = lean_ctor_get(v_toCold_1223_, 10);
v_inheritedTraceOptions_1239_ = lean_ctor_get(v_toCold_1223_, 11);
v___x_1240_ = lean_box(v_useRefine_1217_);
v___f_1241_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___lam__0___boxed), 7, 2);
lean_closure_set(v___f_1241_, 0, v_e_1216_);
lean_closure_set(v___f_1241_, 1, v___x_1240_);
if (v_isRecordingDeps_1228_ == 0)
{
lean_object* v___x_1304_; lean_object* v___x_1305_; 
v___x_1304_ = l_Lean_pp_mvars;
lean_inc_ref(v_options_1231_);
v___x_1305_ = l_Lean_Option_set___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__1(v_options_1231_, v___x_1304_, v_isRecordingDeps_1228_);
v___y_1293_ = v___x_1305_;
goto v___jp_1292_;
}
else
{
lean_object* v___x_1306_; 
lean_inc_ref(v_options_1231_);
v___x_1306_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_1231_);
v___y_1293_ = v___x_1306_;
goto v___jp_1292_;
}
v___jp_1242_:
{
lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___y_1265_; uint8_t v___y_1266_; 
v___x_1261_ = l_Lean_maxRecDepth;
v___x_1262_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__0(v___y_1244_, v___x_1261_);
v___x_1263_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_1263_, 0, v_fileName_1245_);
lean_ctor_set(v___x_1263_, 1, v_fileMap_1246_);
lean_ctor_set(v___x_1263_, 2, v___y_1244_);
lean_ctor_set(v___x_1263_, 3, v___x_1262_);
lean_ctor_set(v___x_1263_, 4, v_currNamespace_1247_);
lean_ctor_set(v___x_1263_, 5, v_openDecls_1248_);
lean_ctor_set(v___x_1263_, 6, v_initHeartbeats_1249_);
lean_ctor_set(v___x_1263_, 7, v_maxHeartbeats_1250_);
lean_ctor_set(v___x_1263_, 8, v_quotContext_1251_);
lean_ctor_set(v___x_1263_, 9, v_currMacroScope_1252_);
lean_ctor_set(v___x_1263_, 10, v_cancelTk_x3f_1253_);
lean_ctor_set(v___x_1263_, 11, v_inheritedTraceOptions_1254_);
lean_inc(v_ref_1256_);
lean_inc(v_currRecDepth_1255_);
v___x_1264_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1264_, 0, v___x_1263_);
lean_ctor_set(v___x_1264_, 1, v_currRecDepth_1255_);
lean_ctor_set(v___x_1264_, 2, v_ref_1256_);
lean_ctor_set_uint16(v___x_1264_, sizeof(void*)*3, v___y_1243_);
lean_ctor_set_uint8(v___x_1264_, sizeof(void*)*3 + 2, v_suppressElabErrors_1257_);
lean_ctor_set_uint8(v___x_1264_, sizeof(void*)*3 + 3, v_checkDeprecated_1258_);
lean_ctor_set_uint8(v___x_1264_, sizeof(void*)*3 + 4, v_isRecordingDeps_1259_);
{
struct lean_results_1 _res = l_Lean_Meta_withExposedNames___redArg(v___f_1241_, v_a_1218_, v_a_1219_, v___x_1264_, v___y_1260_);
v___y_1265_ = _res.v0;
v___y_1266_ = _res.v1;
}
lean_dec_ref_known(v___x_1264_, 3);
struct lean_results_1 _res = {v___y_1265_, v___y_1266_};
return _res;
}
v___jp_1267_:
{
lean_object* v___x_1271_; lean_object* v_env_1272_; lean_object* v_nextMacroScope_1273_; lean_object* v_ngen_1274_; lean_object* v_auxDeclNGen_1275_; lean_object* v_traceState_1276_; lean_object* v_recordedDeps_1277_; lean_object* v_messages_1278_; lean_object* v_infoState_1279_; lean_object* v_snapshotTasks_1280_; lean_object* v___x_1282_; uint8_t v_isShared_1283_; uint8_t v_isSharedCheck_1290_; 
v___x_1271_ = lean_st_ref_take(v_a_1221_);
v_env_1272_ = lean_ctor_get(v___x_1271_, 0);
v_nextMacroScope_1273_ = lean_ctor_get(v___x_1271_, 1);
v_ngen_1274_ = lean_ctor_get(v___x_1271_, 2);
v_auxDeclNGen_1275_ = lean_ctor_get(v___x_1271_, 3);
v_traceState_1276_ = lean_ctor_get(v___x_1271_, 4);
v_recordedDeps_1277_ = lean_ctor_get(v___x_1271_, 6);
v_messages_1278_ = lean_ctor_get(v___x_1271_, 7);
v_infoState_1279_ = lean_ctor_get(v___x_1271_, 8);
v_snapshotTasks_1280_ = lean_ctor_get(v___x_1271_, 9);
v_isSharedCheck_1290_ = !lean_is_exclusive(v___x_1271_);
if (v_isSharedCheck_1290_ == 0)
{
lean_object* v_unused_1291_; 
v_unused_1291_ = lean_ctor_get(v___x_1271_, 5);
lean_dec(v_unused_1291_);
v___x_1282_ = v___x_1271_;
v_isShared_1283_ = v_isSharedCheck_1290_;
goto v_resetjp_1281_;
}
else
{
lean_inc(v_snapshotTasks_1280_);
lean_inc(v_infoState_1279_);
lean_inc(v_messages_1278_);
lean_inc(v_recordedDeps_1277_);
lean_inc(v_traceState_1276_);
lean_inc(v_auxDeclNGen_1275_);
lean_inc(v_ngen_1274_);
lean_inc(v_nextMacroScope_1273_);
lean_inc(v_env_1272_);
lean_dec(v___x_1271_);
v___x_1282_ = lean_box(0);
v_isShared_1283_ = v_isSharedCheck_1290_;
goto v_resetjp_1281_;
}
v_resetjp_1281_:
{
lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1287_; 
v___x_1284_ = l_Lean_Kernel_enableDiag(v_env_1272_, v___y_1269_);
v___x_1285_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax___closed__2, &l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax___closed__2_once, _init_l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax___closed__2);
if (v_isShared_1283_ == 0)
{
lean_ctor_set(v___x_1282_, 5, v___x_1285_);
lean_ctor_set(v___x_1282_, 0, v___x_1284_);
v___x_1287_ = v___x_1282_;
goto v_reusejp_1286_;
}
else
{
lean_object* v_reuseFailAlloc_1289_; 
v_reuseFailAlloc_1289_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1289_, 0, v___x_1284_);
lean_ctor_set(v_reuseFailAlloc_1289_, 1, v_nextMacroScope_1273_);
lean_ctor_set(v_reuseFailAlloc_1289_, 2, v_ngen_1274_);
lean_ctor_set(v_reuseFailAlloc_1289_, 3, v_auxDeclNGen_1275_);
lean_ctor_set(v_reuseFailAlloc_1289_, 4, v_traceState_1276_);
lean_ctor_set(v_reuseFailAlloc_1289_, 5, v___x_1285_);
lean_ctor_set(v_reuseFailAlloc_1289_, 6, v_recordedDeps_1277_);
lean_ctor_set(v_reuseFailAlloc_1289_, 7, v_messages_1278_);
lean_ctor_set(v_reuseFailAlloc_1289_, 8, v_infoState_1279_);
lean_ctor_set(v_reuseFailAlloc_1289_, 9, v_snapshotTasks_1280_);
v___x_1287_ = v_reuseFailAlloc_1289_;
goto v_reusejp_1286_;
}
v_reusejp_1286_:
{
lean_object* v___x_1288_; 
v___x_1288_ = lean_st_ref_put(v_a_1221_, v___x_1287_);
lean_inc_ref(v_inheritedTraceOptions_1239_);
lean_inc(v_cancelTk_x3f_1238_);
lean_inc(v_currMacroScope_1237_);
lean_inc(v_quotContext_1236_);
lean_inc(v_maxHeartbeats_1235_);
lean_inc(v_initHeartbeats_1234_);
lean_inc(v_openDecls_1233_);
lean_inc(v_currNamespace_1232_);
lean_inc_ref(v_fileMap_1230_);
lean_inc_ref(v_fileName_1229_);
v___y_1243_ = v___y_1268_;
v___y_1244_ = v___y_1270_;
v_fileName_1245_ = v_fileName_1229_;
v_fileMap_1246_ = v_fileMap_1230_;
v_currNamespace_1247_ = v_currNamespace_1232_;
v_openDecls_1248_ = v_openDecls_1233_;
v_initHeartbeats_1249_ = v_initHeartbeats_1234_;
v_maxHeartbeats_1250_ = v_maxHeartbeats_1235_;
v_quotContext_1251_ = v_quotContext_1236_;
v_currMacroScope_1252_ = v_currMacroScope_1237_;
v_cancelTk_x3f_1253_ = v_cancelTk_x3f_1238_;
v_inheritedTraceOptions_1254_ = v_inheritedTraceOptions_1239_;
v_currRecDepth_1255_ = v_currRecDepth_1224_;
v_ref_1256_ = v_ref_1225_;
v_suppressElabErrors_1257_ = v_suppressElabErrors_1226_;
v_checkDeprecated_1258_ = v_checkDeprecated_1227_;
v_isRecordingDeps_1259_ = v_isRecordingDeps_1228_;
v___y_1260_ = v_a_1221_;
goto v___jp_1242_;
}
}
}
v___jp_1292_:
{
uint16_t v___x_1294_; lean_object* v___x_1295_; lean_object* v_env_1296_; uint8_t v___x_1297_; uint16_t v___x_1298_; uint16_t v___x_1299_; uint16_t v___x_1300_; uint8_t v___x_1301_; 
v___x_1294_ = l_Lean_OptionFlags_ofOptions(v___y_1293_);
v___x_1295_ = lean_st_ref_get(v_a_1221_);
v_env_1296_ = lean_ctor_get(v___x_1295_, 0);
lean_inc_ref(v_env_1296_);
lean_dec(v___x_1295_);
v___x_1297_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_1296_);
lean_dec_ref(v_env_1296_);
v___x_1298_ = 512;
v___x_1299_ = lean_uint16_land(v___x_1294_, v___x_1298_);
v___x_1300_ = 0;
v___x_1301_ = lean_uint16_dec_eq(v___x_1299_, v___x_1300_);
if (v___x_1301_ == 0)
{
if (v___x_1297_ == 0)
{
uint8_t v___x_1302_; 
v___x_1302_ = 1;
v___y_1268_ = v___x_1294_;
v___y_1269_ = v___x_1302_;
v___y_1270_ = v___y_1293_;
goto v___jp_1267_;
}
else
{
lean_inc_ref(v_inheritedTraceOptions_1239_);
lean_inc(v_cancelTk_x3f_1238_);
lean_inc(v_currMacroScope_1237_);
lean_inc(v_quotContext_1236_);
lean_inc(v_maxHeartbeats_1235_);
lean_inc(v_initHeartbeats_1234_);
lean_inc(v_openDecls_1233_);
lean_inc(v_currNamespace_1232_);
lean_inc_ref(v_fileMap_1230_);
lean_inc_ref(v_fileName_1229_);
v___y_1243_ = v___x_1294_;
v___y_1244_ = v___y_1293_;
v_fileName_1245_ = v_fileName_1229_;
v_fileMap_1246_ = v_fileMap_1230_;
v_currNamespace_1247_ = v_currNamespace_1232_;
v_openDecls_1248_ = v_openDecls_1233_;
v_initHeartbeats_1249_ = v_initHeartbeats_1234_;
v_maxHeartbeats_1250_ = v_maxHeartbeats_1235_;
v_quotContext_1251_ = v_quotContext_1236_;
v_currMacroScope_1252_ = v_currMacroScope_1237_;
v_cancelTk_x3f_1253_ = v_cancelTk_x3f_1238_;
v_inheritedTraceOptions_1254_ = v_inheritedTraceOptions_1239_;
v_currRecDepth_1255_ = v_currRecDepth_1224_;
v_ref_1256_ = v_ref_1225_;
v_suppressElabErrors_1257_ = v_suppressElabErrors_1226_;
v_checkDeprecated_1258_ = v_checkDeprecated_1227_;
v_isRecordingDeps_1259_ = v_isRecordingDeps_1228_;
v___y_1260_ = v_a_1221_;
goto v___jp_1242_;
}
}
else
{
if (v___x_1297_ == 0)
{
lean_inc_ref(v_inheritedTraceOptions_1239_);
lean_inc(v_cancelTk_x3f_1238_);
lean_inc(v_currMacroScope_1237_);
lean_inc(v_quotContext_1236_);
lean_inc(v_maxHeartbeats_1235_);
lean_inc(v_initHeartbeats_1234_);
lean_inc(v_openDecls_1233_);
lean_inc(v_currNamespace_1232_);
lean_inc_ref(v_fileMap_1230_);
lean_inc_ref(v_fileName_1229_);
v___y_1243_ = v___x_1294_;
v___y_1244_ = v___y_1293_;
v_fileName_1245_ = v_fileName_1229_;
v_fileMap_1246_ = v_fileMap_1230_;
v_currNamespace_1247_ = v_currNamespace_1232_;
v_openDecls_1248_ = v_openDecls_1233_;
v_initHeartbeats_1249_ = v_initHeartbeats_1234_;
v_maxHeartbeats_1250_ = v_maxHeartbeats_1235_;
v_quotContext_1251_ = v_quotContext_1236_;
v_currMacroScope_1252_ = v_currMacroScope_1237_;
v_cancelTk_x3f_1253_ = v_cancelTk_x3f_1238_;
v_inheritedTraceOptions_1254_ = v_inheritedTraceOptions_1239_;
v_currRecDepth_1255_ = v_currRecDepth_1224_;
v_ref_1256_ = v_ref_1225_;
v_suppressElabErrors_1257_ = v_suppressElabErrors_1226_;
v_checkDeprecated_1258_ = v_checkDeprecated_1227_;
v_isRecordingDeps_1259_ = v_isRecordingDeps_1228_;
v___y_1260_ = v_a_1221_;
goto v___jp_1242_;
}
else
{
uint8_t v___x_1303_; 
v___x_1303_ = 0;
v___y_1268_ = v___x_1294_;
v___y_1269_ = v___x_1303_;
v___y_1270_ = v___y_1293_;
goto v___jp_1267_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax___boxed(lean_object* v_e_1307_, lean_object* v_useRefine_1308_, lean_object* v_a_1309_, lean_object* v_a_1310_, lean_object* v_a_1311_, lean_object* v_a_1312_, lean_object* v_a_1313_){
_start:
{
uint8_t v_useRefine_boxed_1314_; lean_object* v_res_1315_; 
v_useRefine_boxed_1314_ = lean_unbox(v_useRefine_1308_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax(v_e_1307_, v_useRefine_boxed_1314_, v_a_1309_, v_a_1310_, v_a_1311_, v_a_1312_);
v_res_1315_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1315_, 0, _res.v0);
}
lean_dec(v_a_1312_);
lean_dec_ref(v_a_1311_);
lean_dec(v_a_1310_);
lean_dec_ref(v_a_1309_);
return v_res_1315_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore_spec__0___redArg(lean_object* v_as_1319_, size_t v_sz_1320_, size_t v_i_1321_, lean_object* v_b_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_){
_start:
{
uint8_t v___x_1328_; 
v___x_1328_ = lean_usize_dec_lt(v_i_1321_, v_sz_1320_);
if (v___x_1328_ == 0)
{
uint8_t v_tag_1329_; 
v_tag_1329_ = 0;
struct lean_results_1 _res = {v_b_1322_, v_tag_1329_};
return _res;
}
else
{
lean_object* v_a_1330_; lean_object* v___y_1331_; uint8_t v___y_1332_; 
v_a_1330_ = lean_array_uget_borrowed(v_as_1319_, v_i_1321_);
lean_inc(v_a_1330_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_a_1330_, v___y_1323_, v___y_1324_, v___y_1325_, v___y_1326_);
v___y_1331_ = _res.v0;
v___y_1332_ = _res.v1;
}
if (v___y_1332_ == 0)
{
lean_object* v___y_1333_; uint8_t v___y_1334_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__1___redArg(v___y_1331_, v___y_1324_);
v___y_1333_ = _res.v0;
v___y_1334_ = _res.v1;
}
if (v___y_1334_ == 0)
{
lean_object* v___x_1335_; lean_object* v___y_1336_; uint8_t v___y_1337_; 
v___x_1335_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_ppExpr___boxed), 6, 1);
lean_closure_set(v___x_1335_, 0, v___y_1333_);
{
struct lean_results_1 _res = l_Lean_Meta_withExposedNames___redArg(v___x_1335_, v___y_1323_, v___y_1324_, v___y_1325_, v___y_1326_);
v___y_1336_ = _res.v0;
v___y_1337_ = _res.v1;
}
if (v___y_1337_ == 0)
{
lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; size_t v___x_1344_; size_t v___x_1345_; 
v___x_1338_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore_spec__0___redArg___closed__1));
v___x_1339_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1339_, 0, v___x_1338_);
lean_ctor_set(v___x_1339_, 1, v___y_1336_);
v___x_1340_ = l_Std_Format_defWidth;
v___x_1341_ = lean_unsigned_to_nat(0u);
v___x_1342_ = l_Std_Format_pretty(v___x_1339_, v___x_1340_, v___x_1341_, v___x_1341_);
v___x_1343_ = lean_string_append(v_b_1322_, v___x_1342_);
lean_dec_ref(v___x_1342_);
v___x_1344_ = ((size_t)1ULL);
v___x_1345_ = lean_usize_add(v_i_1321_, v___x_1344_);
v_i_1321_ = v___x_1345_;
v_b_1322_ = v___x_1343_;
goto _start;
}
else
{
uint8_t v_tag_1348_; 
lean_dec_ref(v_b_1322_);
v_tag_1348_ = 1;
struct lean_results_1 _res = {v___y_1336_, v_tag_1348_};
return _res;
}
}
else
{
uint8_t v_tag_1349_; 
lean_dec_ref(v_b_1322_);
v_tag_1349_ = 1;
struct lean_results_1 _res = {v___y_1333_, v_tag_1349_};
return _res;
}
}
else
{
uint8_t v_tag_1350_; 
lean_dec_ref(v_b_1322_);
v_tag_1350_ = 1;
struct lean_results_1 _res = {v___y_1331_, v_tag_1350_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore_spec__0___redArg___boxed(lean_object* v_as_1351_, lean_object* v_sz_1352_, lean_object* v_i_1353_, lean_object* v_b_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_){
_start:
{
size_t v_sz_boxed_1360_; size_t v_i_boxed_1361_; lean_object* v_res_1362_; 
v_sz_boxed_1360_ = lean_unbox_usize(v_sz_1352_);
lean_dec(v_sz_1352_);
v_i_boxed_1361_ = lean_unbox_usize(v_i_1353_);
lean_dec(v_i_1353_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore_spec__0___redArg(v_as_1351_, v_sz_boxed_1360_, v_i_boxed_1361_, v_b_1354_, v___y_1355_, v___y_1356_, v___y_1357_, v___y_1358_);
v_res_1362_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1362_, 0, _res.v0);
}
lean_dec(v___y_1358_);
lean_dec_ref(v___y_1357_);
lean_dec(v___y_1356_);
lean_dec_ref(v___y_1355_);
lean_dec_ref(v_as_1351_);
return v_res_1362_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__1(void){
_start:
{
lean_object* v___x_1364_; lean_object* v___x_1365_; 
v___x_1364_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__0));
v___x_1365_ = l_Lean_stringToMessageData(v___x_1364_);
return v___x_1365_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__6(void){
_start:
{
lean_object* v___x_1371_; lean_object* v___x_1372_; 
v___x_1371_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__5));
v___x_1372_ = l_Lean_stringToMessageData(v___x_1371_);
return v___x_1372_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore(uint8_t v_addSubgoalsMsg_1374_, lean_object* v_checkState_x3f_1375_, lean_object* v_e_1376_, lean_object* v_a_1377_, lean_object* v_a_1378_, lean_object* v_a_1379_, lean_object* v_a_1380_, lean_object* v_a_1381_, lean_object* v_a_1382_, lean_object* v_a_1383_, lean_object* v_a_1384_){
_start:
{
lean_object* v___y_1387_; lean_object* v___y_1388_; lean_object* v___y_1389_; lean_object* v___y_1398_; lean_object* v___y_1399_; lean_object* v_postInfo_x3f_1400_; lean_object* v___y_1409_; lean_object* v___y_1410_; lean_object* v___y_1413_; lean_object* v___y_1414_; lean_object* v___y_1415_; uint8_t v___y_1416_; uint8_t v___y_1417_; uint16_t v___y_1476_; lean_object* v___y_1477_; lean_object* v_fileName_1478_; lean_object* v_fileMap_1479_; lean_object* v_currNamespace_1480_; lean_object* v_openDecls_1481_; lean_object* v_initHeartbeats_1482_; lean_object* v_maxHeartbeats_1483_; lean_object* v_quotContext_1484_; lean_object* v_currMacroScope_1485_; lean_object* v_cancelTk_x3f_1486_; lean_object* v_inheritedTraceOptions_1487_; lean_object* v_currRecDepth_1488_; lean_object* v_ref_1489_; uint8_t v_suppressElabErrors_1490_; uint8_t v_checkDeprecated_1491_; uint8_t v_isRecordingDeps_1492_; lean_object* v___y_1493_; lean_object* v_toCold_1506_; lean_object* v_currRecDepth_1507_; lean_object* v_ref_1508_; uint8_t v_suppressElabErrors_1509_; uint8_t v_checkDeprecated_1510_; uint8_t v_isRecordingDeps_1511_; lean_object* v_fileName_1512_; lean_object* v_fileMap_1513_; lean_object* v_options_1514_; lean_object* v_currNamespace_1515_; lean_object* v_openDecls_1516_; lean_object* v_initHeartbeats_1517_; lean_object* v_maxHeartbeats_1518_; lean_object* v_quotContext_1519_; lean_object* v_currMacroScope_1520_; lean_object* v_cancelTk_x3f_1521_; lean_object* v_inheritedTraceOptions_1522_; uint8_t v___y_1524_; lean_object* v___y_1525_; uint16_t v___y_1526_; lean_object* v___y_1549_; 
v_toCold_1506_ = lean_ctor_get(v_a_1383_, 0);
v_currRecDepth_1507_ = lean_ctor_get(v_a_1383_, 1);
v_ref_1508_ = lean_ctor_get(v_a_1383_, 2);
v_suppressElabErrors_1509_ = lean_ctor_get_uint8(v_a_1383_, sizeof(void*)*3 + 2);
v_checkDeprecated_1510_ = lean_ctor_get_uint8(v_a_1383_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1511_ = lean_ctor_get_uint8(v_a_1383_, sizeof(void*)*3 + 4);
v_fileName_1512_ = lean_ctor_get(v_toCold_1506_, 0);
v_fileMap_1513_ = lean_ctor_get(v_toCold_1506_, 1);
v_options_1514_ = lean_ctor_get(v_toCold_1506_, 2);
v_currNamespace_1515_ = lean_ctor_get(v_toCold_1506_, 4);
v_openDecls_1516_ = lean_ctor_get(v_toCold_1506_, 5);
v_initHeartbeats_1517_ = lean_ctor_get(v_toCold_1506_, 6);
v_maxHeartbeats_1518_ = lean_ctor_get(v_toCold_1506_, 7);
v_quotContext_1519_ = lean_ctor_get(v_toCold_1506_, 8);
v_currMacroScope_1520_ = lean_ctor_get(v_toCold_1506_, 9);
v_cancelTk_x3f_1521_ = lean_ctor_get(v_toCold_1506_, 10);
v_inheritedTraceOptions_1522_ = lean_ctor_get(v_toCold_1506_, 11);
if (v_isRecordingDeps_1511_ == 0)
{
lean_object* v___x_1560_; lean_object* v___x_1561_; 
v___x_1560_ = l_Lean_pp_mvars;
lean_inc_ref(v_options_1514_);
v___x_1561_ = l_Lean_Option_set___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__1(v_options_1514_, v___x_1560_, v_isRecordingDeps_1511_);
v___y_1549_ = v___x_1561_;
goto v___jp_1548_;
}
else
{
lean_object* v___x_1562_; 
lean_inc_ref(v_options_1514_);
v___x_1562_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_1514_);
v___y_1549_ = v___x_1562_;
goto v___jp_1548_;
}
v___jp_1386_:
{
lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; uint8_t v_tag_1396_; 
lean_inc_ref(v___y_1389_);
v___x_1390_ = l_Lean_stringToMessageData(v___y_1389_);
lean_inc_ref(v___y_1388_);
v___x_1391_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1391_, 0, v___y_1388_);
lean_ctor_set(v___x_1391_, 1, v___x_1390_);
v___x_1392_ = lean_obj_once(&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__1, &l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__1_once, _init_l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__1);
v___x_1393_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1393_, 0, v___x_1391_);
lean_ctor_set(v___x_1393_, 1, v___x_1392_);
v___x_1394_ = l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg(v___x_1393_, v___y_1387_);
v___x_1395_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1395_, 0, v___x_1394_);
v_tag_1396_ = 0;
struct lean_results_1 _res = {v___x_1395_, v_tag_1396_};
return _res;
}
v___jp_1397_:
{
lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; uint8_t v_tag_1407_; 
v___x_1401_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__3));
v___x_1402_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1402_, 0, v___x_1401_);
lean_ctor_set(v___x_1402_, 1, v___y_1398_);
v___x_1403_ = lean_box(0);
v___x_1404_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1404_, 0, v___y_1399_);
v___x_1405_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1405_, 0, v___x_1402_);
lean_ctor_set(v___x_1405_, 1, v___x_1403_);
lean_ctor_set(v___x_1405_, 2, v_postInfo_x3f_1400_);
lean_ctor_set(v___x_1405_, 3, v___x_1403_);
lean_ctor_set(v___x_1405_, 4, v___x_1404_);
lean_ctor_set(v___x_1405_, 5, v___x_1403_);
v___x_1406_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1406_, 0, v___x_1405_);
v_tag_1407_ = 0;
struct lean_results_1 _res = {v___x_1406_, v_tag_1407_};
return _res;
}
v___jp_1408_:
{
lean_object* v___x_1411_; 
v___x_1411_ = lean_box(0);
v___y_1398_ = v___y_1409_;
v___y_1399_ = v___y_1410_;
v_postInfo_x3f_1400_ = v___x_1411_;
goto v___jp_1397_;
}
v___jp_1412_:
{
lean_object* v___y_1418_; uint8_t v___y_1419_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkExactSuggestionSyntax(v_e_1376_, v___y_1417_, v_a_1381_, v_a_1382_, v___y_1413_, v___y_1415_);
v___y_1418_ = _res.v0;
v___y_1419_ = _res.v1;
}
if (v___y_1419_ == 0)
{
if (lean_obj_tag(v_checkState_x3f_1375_) == 1)
{
lean_object* v_fst_1420_; lean_object* v_snd_1421_; lean_object* v___x_1423_; uint8_t v_isShared_1424_; uint8_t v_isSharedCheck_1459_; 
v_fst_1420_ = lean_ctor_get(v___y_1418_, 0);
v_snd_1421_ = lean_ctor_get(v___y_1418_, 1);
v_isSharedCheck_1459_ = !lean_is_exclusive(v___y_1418_);
if (v_isSharedCheck_1459_ == 0)
{
v___x_1423_ = v___y_1418_;
v_isShared_1424_ = v_isSharedCheck_1459_;
goto v_resetjp_1422_;
}
else
{
lean_inc(v_snd_1421_);
lean_inc(v_fst_1420_);
lean_dec(v___y_1418_);
v___x_1423_ = lean_box(0);
v_isShared_1424_ = v_isSharedCheck_1459_;
goto v_resetjp_1422_;
}
v_resetjp_1422_:
{
lean_object* v_val_1425_; lean_object* v___x_1426_; lean_object* v___y_1427_; uint8_t v___y_1428_; 
v_val_1425_ = lean_ctor_get(v_checkState_x3f_1375_, 0);
lean_inc(v_val_1425_);
lean_dec_ref_known(v_checkState_x3f_1375_, 1);
v___x_1426_ = lean_box(0);
lean_inc(v_snd_1421_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic(v_fst_1420_, v_snd_1421_, v_val_1425_, v___x_1426_, v_a_1377_, v_a_1378_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_, v___y_1413_, v___y_1415_);
v___y_1427_ = _res.v0;
v___y_1428_ = _res.v1;
}
if (v___y_1428_ == 0)
{
if (lean_obj_tag(v___y_1427_) == 1)
{
lean_object* v_val_1429_; lean_object* v___x_1431_; uint8_t v_isShared_1432_; uint8_t v_isSharedCheck_1448_; 
lean_del_object(v___x_1423_);
lean_dec(v_snd_1421_);
v_val_1429_ = lean_ctor_get(v___y_1427_, 0);
v_isSharedCheck_1448_ = !lean_is_exclusive(v___y_1427_);
if (v_isSharedCheck_1448_ == 0)
{
v___x_1431_ = v___y_1427_;
v_isShared_1432_ = v_isSharedCheck_1448_;
goto v_resetjp_1430_;
}
else
{
lean_inc(v_val_1429_);
lean_dec(v___y_1427_);
v___x_1431_ = lean_box(0);
v_isShared_1432_ = v_isSharedCheck_1448_;
goto v_resetjp_1430_;
}
v_resetjp_1430_:
{
if (v_addSubgoalsMsg_1374_ == 0)
{
lean_object* v_fst_1433_; lean_object* v_snd_1434_; 
lean_del_object(v___x_1431_);
lean_dec_ref(v___y_1414_);
lean_dec_ref(v___y_1413_);
v_fst_1433_ = lean_ctor_get(v_val_1429_, 0);
lean_inc(v_fst_1433_);
v_snd_1434_ = lean_ctor_get(v_val_1429_, 1);
lean_inc(v_snd_1434_);
lean_dec(v_val_1429_);
v___y_1409_ = v_fst_1433_;
v___y_1410_ = v_snd_1434_;
goto v___jp_1408_;
}
else
{
if (v___y_1416_ == 0)
{
lean_object* v_fst_1435_; lean_object* v_snd_1436_; lean_object* v___x_1437_; size_t v_sz_1438_; size_t v___x_1439_; lean_object* v___y_1440_; uint8_t v___y_1441_; 
v_fst_1435_ = lean_ctor_get(v_val_1429_, 0);
lean_inc(v_fst_1435_);
v_snd_1436_ = lean_ctor_get(v_val_1429_, 1);
lean_inc(v_snd_1436_);
lean_dec(v_val_1429_);
v___x_1437_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__4));
v_sz_1438_ = lean_array_size(v___y_1414_);
v___x_1439_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore_spec__0___redArg(v___y_1414_, v_sz_1438_, v___x_1439_, v___x_1437_, v_a_1381_, v_a_1382_, v___y_1413_, v___y_1415_);
v___y_1440_ = _res.v0;
v___y_1441_ = _res.v1;
}
lean_dec_ref(v___y_1413_);
lean_dec_ref(v___y_1414_);
if (v___y_1441_ == 0)
{
lean_object* v___x_1443_; 
if (v_isShared_1432_ == 0)
{
lean_ctor_set(v___x_1431_, 0, v___y_1440_);
v___x_1443_ = v___x_1431_;
goto v_reusejp_1442_;
}
else
{
lean_object* v_reuseFailAlloc_1444_; 
v_reuseFailAlloc_1444_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1444_, 0, v___y_1440_);
v___x_1443_ = v_reuseFailAlloc_1444_;
goto v_reusejp_1442_;
}
v_reusejp_1442_:
{
v___y_1398_ = v_fst_1435_;
v___y_1399_ = v_snd_1436_;
v_postInfo_x3f_1400_ = v___x_1443_;
goto v___jp_1397_;
}
}
else
{
uint8_t v_tag_1445_; 
lean_dec(v_snd_1436_);
lean_dec(v_fst_1435_);
lean_del_object(v___x_1431_);
v_tag_1445_ = 1;
struct lean_results_1 _res = {v___y_1440_, v_tag_1445_};
return _res;
}
}
else
{
lean_object* v_fst_1446_; lean_object* v_snd_1447_; 
lean_del_object(v___x_1431_);
lean_dec_ref(v___y_1414_);
lean_dec_ref(v___y_1413_);
v_fst_1446_ = lean_ctor_get(v_val_1429_, 0);
lean_inc(v_fst_1446_);
v_snd_1447_ = lean_ctor_get(v_val_1429_, 1);
lean_inc(v_snd_1447_);
lean_dec(v_val_1429_);
v___y_1409_ = v_fst_1446_;
v___y_1410_ = v_snd_1447_;
goto v___jp_1408_;
}
}
}
}
else
{
lean_object* v___x_1449_; lean_object* v___x_1451_; 
lean_dec(v___y_1427_);
lean_dec_ref(v___y_1414_);
lean_dec_ref(v___y_1413_);
v___x_1449_ = lean_obj_once(&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__16, &l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__16_once, _init_l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__16);
if (v_isShared_1424_ == 0)
{
lean_ctor_set_tag(v___x_1423_, 8);
lean_ctor_set(v___x_1423_, 0, v___x_1449_);
v___x_1451_ = v___x_1423_;
goto v_reusejp_1450_;
}
else
{
lean_object* v_reuseFailAlloc_1457_; 
v_reuseFailAlloc_1457_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1457_, 0, v___x_1449_);
lean_ctor_set(v_reuseFailAlloc_1457_, 1, v_snd_1421_);
v___x_1451_ = v_reuseFailAlloc_1457_;
goto v_reusejp_1450_;
}
v_reusejp_1450_:
{
lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; 
v___x_1452_ = lean_obj_once(&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__17, &l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__17_once, _init_l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__17);
v___x_1453_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1453_, 0, v___x_1451_);
lean_ctor_set(v___x_1453_, 1, v___x_1452_);
v___x_1454_ = lean_obj_once(&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__6, &l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__6_once, _init_l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__6);
if (v___y_1417_ == 0)
{
lean_object* v___x_1455_; 
v___x_1455_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___closed__0));
v___y_1387_ = v___x_1453_;
v___y_1388_ = v___x_1454_;
v___y_1389_ = v___x_1455_;
goto v___jp_1386_;
}
else
{
lean_object* v___x_1456_; 
v___x_1456_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__7));
v___y_1387_ = v___x_1453_;
v___y_1388_ = v___x_1454_;
v___y_1389_ = v___x_1456_;
goto v___jp_1386_;
}
}
}
}
else
{
uint8_t v_tag_1458_; 
lean_del_object(v___x_1423_);
lean_dec(v_snd_1421_);
lean_dec_ref(v___y_1414_);
lean_dec_ref(v___y_1413_);
v_tag_1458_ = 1;
struct lean_results_1 _res = {v___y_1427_, v_tag_1458_};
return _res;
}
}
}
else
{
lean_object* v_fst_1460_; lean_object* v___x_1462_; uint8_t v_isShared_1463_; uint8_t v_isSharedCheck_1472_; 
lean_dec_ref(v___y_1414_);
lean_dec_ref(v___y_1413_);
lean_dec(v_checkState_x3f_1375_);
v_fst_1460_ = lean_ctor_get(v___y_1418_, 0);
v_isSharedCheck_1472_ = !lean_is_exclusive(v___y_1418_);
if (v_isSharedCheck_1472_ == 0)
{
lean_object* v_unused_1473_; 
v_unused_1473_ = lean_ctor_get(v___y_1418_, 1);
lean_dec(v_unused_1473_);
v___x_1462_ = v___y_1418_;
v_isShared_1463_ = v_isSharedCheck_1472_;
goto v_resetjp_1461_;
}
else
{
lean_inc(v_fst_1460_);
lean_dec(v___y_1418_);
v___x_1462_ = lean_box(0);
v_isShared_1463_ = v_isSharedCheck_1472_;
goto v_resetjp_1461_;
}
v_resetjp_1461_:
{
lean_object* v___x_1464_; lean_object* v___x_1466_; 
v___x_1464_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__3));
if (v_isShared_1463_ == 0)
{
lean_ctor_set(v___x_1462_, 1, v_fst_1460_);
lean_ctor_set(v___x_1462_, 0, v___x_1464_);
v___x_1466_ = v___x_1462_;
goto v_reusejp_1465_;
}
else
{
lean_object* v_reuseFailAlloc_1471_; 
v_reuseFailAlloc_1471_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1471_, 0, v___x_1464_);
lean_ctor_set(v_reuseFailAlloc_1471_, 1, v_fst_1460_);
v___x_1466_ = v_reuseFailAlloc_1471_;
goto v_reusejp_1465_;
}
v_reusejp_1465_:
{
lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; uint8_t v_tag_1470_; 
v___x_1467_ = lean_box(0);
v___x_1468_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1468_, 0, v___x_1466_);
lean_ctor_set(v___x_1468_, 1, v___x_1467_);
lean_ctor_set(v___x_1468_, 2, v___x_1467_);
lean_ctor_set(v___x_1468_, 3, v___x_1467_);
lean_ctor_set(v___x_1468_, 4, v___x_1467_);
lean_ctor_set(v___x_1468_, 5, v___x_1467_);
v___x_1469_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1469_, 0, v___x_1468_);
v_tag_1470_ = 0;
struct lean_results_1 _res = {v___x_1469_, v_tag_1470_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1474_; 
lean_dec_ref(v___y_1414_);
lean_dec_ref(v___y_1413_);
lean_dec(v_checkState_x3f_1375_);
v_tag_1474_ = 1;
struct lean_results_1 _res = {v___y_1418_, v_tag_1474_};
return _res;
}
}
v___jp_1475_:
{
lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; lean_object* v___y_1498_; uint8_t v___y_1499_; 
v___x_1494_ = l_Lean_maxRecDepth;
v___x_1495_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSyntax_spec__0(v___y_1477_, v___x_1494_);
v___x_1496_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_1496_, 0, v_fileName_1478_);
lean_ctor_set(v___x_1496_, 1, v_fileMap_1479_);
lean_ctor_set(v___x_1496_, 2, v___y_1477_);
lean_ctor_set(v___x_1496_, 3, v___x_1495_);
lean_ctor_set(v___x_1496_, 4, v_currNamespace_1480_);
lean_ctor_set(v___x_1496_, 5, v_openDecls_1481_);
lean_ctor_set(v___x_1496_, 6, v_initHeartbeats_1482_);
lean_ctor_set(v___x_1496_, 7, v_maxHeartbeats_1483_);
lean_ctor_set(v___x_1496_, 8, v_quotContext_1484_);
lean_ctor_set(v___x_1496_, 9, v_currMacroScope_1485_);
lean_ctor_set(v___x_1496_, 10, v_cancelTk_x3f_1486_);
lean_ctor_set(v___x_1496_, 11, v_inheritedTraceOptions_1487_);
lean_inc(v_ref_1489_);
lean_inc(v_currRecDepth_1488_);
v___x_1497_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1497_, 0, v___x_1496_);
lean_ctor_set(v___x_1497_, 1, v_currRecDepth_1488_);
lean_ctor_set(v___x_1497_, 2, v_ref_1489_);
lean_ctor_set_uint16(v___x_1497_, sizeof(void*)*3, v___y_1476_);
lean_ctor_set_uint8(v___x_1497_, sizeof(void*)*3 + 2, v_suppressElabErrors_1490_);
lean_ctor_set_uint8(v___x_1497_, sizeof(void*)*3 + 3, v_checkDeprecated_1491_);
lean_ctor_set_uint8(v___x_1497_, sizeof(void*)*3 + 4, v_isRecordingDeps_1492_);
lean_inc_ref(v_e_1376_);
{
struct lean_results_1 _res = l_Lean_Meta_getMVars(v_e_1376_, v_a_1381_, v_a_1382_, v___x_1497_, v___y_1493_);
v___y_1498_ = _res.v0;
v___y_1499_ = _res.v1;
}
if (v___y_1499_ == 0)
{
lean_object* v___x_1500_; lean_object* v___x_1501_; uint8_t v___x_1502_; 
v___x_1500_ = lean_array_get_size(v___y_1498_);
v___x_1501_ = lean_unsigned_to_nat(0u);
v___x_1502_ = lean_nat_dec_eq(v___x_1500_, v___x_1501_);
if (v___x_1502_ == 0)
{
uint8_t v___x_1503_; 
v___x_1503_ = 1;
v___y_1413_ = v___x_1497_;
v___y_1414_ = v___y_1498_;
v___y_1415_ = v___y_1493_;
v___y_1416_ = v___x_1502_;
v___y_1417_ = v___x_1503_;
goto v___jp_1412_;
}
else
{
uint8_t v___x_1504_; 
v___x_1504_ = 0;
v___y_1413_ = v___x_1497_;
v___y_1414_ = v___y_1498_;
v___y_1415_ = v___y_1493_;
v___y_1416_ = v___x_1502_;
v___y_1417_ = v___x_1504_;
goto v___jp_1412_;
}
}
else
{
uint8_t v_tag_1505_; 
lean_dec_ref_known(v___x_1497_, 3);
lean_dec_ref(v_e_1376_);
lean_dec(v_checkState_x3f_1375_);
v_tag_1505_ = 1;
struct lean_results_1 _res = {v___y_1498_, v_tag_1505_};
return _res;
}
}
v___jp_1523_:
{
lean_object* v___x_1527_; lean_object* v_env_1528_; lean_object* v_nextMacroScope_1529_; lean_object* v_ngen_1530_; lean_object* v_auxDeclNGen_1531_; lean_object* v_traceState_1532_; lean_object* v_recordedDeps_1533_; lean_object* v_messages_1534_; lean_object* v_infoState_1535_; lean_object* v_snapshotTasks_1536_; lean_object* v___x_1538_; uint8_t v_isShared_1539_; uint8_t v_isSharedCheck_1546_; 
v___x_1527_ = lean_st_ref_take(v_a_1384_);
v_env_1528_ = lean_ctor_get(v___x_1527_, 0);
v_nextMacroScope_1529_ = lean_ctor_get(v___x_1527_, 1);
v_ngen_1530_ = lean_ctor_get(v___x_1527_, 2);
v_auxDeclNGen_1531_ = lean_ctor_get(v___x_1527_, 3);
v_traceState_1532_ = lean_ctor_get(v___x_1527_, 4);
v_recordedDeps_1533_ = lean_ctor_get(v___x_1527_, 6);
v_messages_1534_ = lean_ctor_get(v___x_1527_, 7);
v_infoState_1535_ = lean_ctor_get(v___x_1527_, 8);
v_snapshotTasks_1536_ = lean_ctor_get(v___x_1527_, 9);
v_isSharedCheck_1546_ = !lean_is_exclusive(v___x_1527_);
if (v_isSharedCheck_1546_ == 0)
{
lean_object* v_unused_1547_; 
v_unused_1547_ = lean_ctor_get(v___x_1527_, 5);
lean_dec(v_unused_1547_);
v___x_1538_ = v___x_1527_;
v_isShared_1539_ = v_isSharedCheck_1546_;
goto v_resetjp_1537_;
}
else
{
lean_inc(v_snapshotTasks_1536_);
lean_inc(v_infoState_1535_);
lean_inc(v_messages_1534_);
lean_inc(v_recordedDeps_1533_);
lean_inc(v_traceState_1532_);
lean_inc(v_auxDeclNGen_1531_);
lean_inc(v_ngen_1530_);
lean_inc(v_nextMacroScope_1529_);
lean_inc(v_env_1528_);
lean_dec(v___x_1527_);
v___x_1538_ = lean_box(0);
v_isShared_1539_ = v_isSharedCheck_1546_;
goto v_resetjp_1537_;
}
v_resetjp_1537_:
{
lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1543_; 
v___x_1540_ = l_Lean_Kernel_enableDiag(v_env_1528_, v___y_1524_);
v___x_1541_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax___closed__2, &l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax___closed__2_once, _init_l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax___closed__2);
if (v_isShared_1539_ == 0)
{
lean_ctor_set(v___x_1538_, 5, v___x_1541_);
lean_ctor_set(v___x_1538_, 0, v___x_1540_);
v___x_1543_ = v___x_1538_;
goto v_reusejp_1542_;
}
else
{
lean_object* v_reuseFailAlloc_1545_; 
v_reuseFailAlloc_1545_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1545_, 0, v___x_1540_);
lean_ctor_set(v_reuseFailAlloc_1545_, 1, v_nextMacroScope_1529_);
lean_ctor_set(v_reuseFailAlloc_1545_, 2, v_ngen_1530_);
lean_ctor_set(v_reuseFailAlloc_1545_, 3, v_auxDeclNGen_1531_);
lean_ctor_set(v_reuseFailAlloc_1545_, 4, v_traceState_1532_);
lean_ctor_set(v_reuseFailAlloc_1545_, 5, v___x_1541_);
lean_ctor_set(v_reuseFailAlloc_1545_, 6, v_recordedDeps_1533_);
lean_ctor_set(v_reuseFailAlloc_1545_, 7, v_messages_1534_);
lean_ctor_set(v_reuseFailAlloc_1545_, 8, v_infoState_1535_);
lean_ctor_set(v_reuseFailAlloc_1545_, 9, v_snapshotTasks_1536_);
v___x_1543_ = v_reuseFailAlloc_1545_;
goto v_reusejp_1542_;
}
v_reusejp_1542_:
{
lean_object* v___x_1544_; 
v___x_1544_ = lean_st_ref_put(v_a_1384_, v___x_1543_);
lean_inc_ref(v_inheritedTraceOptions_1522_);
lean_inc(v_cancelTk_x3f_1521_);
lean_inc(v_currMacroScope_1520_);
lean_inc(v_quotContext_1519_);
lean_inc(v_maxHeartbeats_1518_);
lean_inc(v_initHeartbeats_1517_);
lean_inc(v_openDecls_1516_);
lean_inc(v_currNamespace_1515_);
lean_inc_ref(v_fileMap_1513_);
lean_inc_ref(v_fileName_1512_);
v___y_1476_ = v___y_1526_;
v___y_1477_ = v___y_1525_;
v_fileName_1478_ = v_fileName_1512_;
v_fileMap_1479_ = v_fileMap_1513_;
v_currNamespace_1480_ = v_currNamespace_1515_;
v_openDecls_1481_ = v_openDecls_1516_;
v_initHeartbeats_1482_ = v_initHeartbeats_1517_;
v_maxHeartbeats_1483_ = v_maxHeartbeats_1518_;
v_quotContext_1484_ = v_quotContext_1519_;
v_currMacroScope_1485_ = v_currMacroScope_1520_;
v_cancelTk_x3f_1486_ = v_cancelTk_x3f_1521_;
v_inheritedTraceOptions_1487_ = v_inheritedTraceOptions_1522_;
v_currRecDepth_1488_ = v_currRecDepth_1507_;
v_ref_1489_ = v_ref_1508_;
v_suppressElabErrors_1490_ = v_suppressElabErrors_1509_;
v_checkDeprecated_1491_ = v_checkDeprecated_1510_;
v_isRecordingDeps_1492_ = v_isRecordingDeps_1511_;
v___y_1493_ = v_a_1384_;
goto v___jp_1475_;
}
}
}
v___jp_1548_:
{
uint16_t v___x_1550_; lean_object* v___x_1551_; lean_object* v_env_1552_; uint8_t v___x_1553_; uint16_t v___x_1554_; uint16_t v___x_1555_; uint16_t v___x_1556_; uint8_t v___x_1557_; 
v___x_1550_ = l_Lean_OptionFlags_ofOptions(v___y_1549_);
v___x_1551_ = lean_st_ref_get(v_a_1384_);
v_env_1552_ = lean_ctor_get(v___x_1551_, 0);
lean_inc_ref(v_env_1552_);
lean_dec(v___x_1551_);
v___x_1553_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_1552_);
lean_dec_ref(v_env_1552_);
v___x_1554_ = 512;
v___x_1555_ = lean_uint16_land(v___x_1550_, v___x_1554_);
v___x_1556_ = 0;
v___x_1557_ = lean_uint16_dec_eq(v___x_1555_, v___x_1556_);
if (v___x_1557_ == 0)
{
if (v___x_1553_ == 0)
{
uint8_t v___x_1558_; 
v___x_1558_ = 1;
v___y_1524_ = v___x_1558_;
v___y_1525_ = v___y_1549_;
v___y_1526_ = v___x_1550_;
goto v___jp_1523_;
}
else
{
lean_inc_ref(v_inheritedTraceOptions_1522_);
lean_inc(v_cancelTk_x3f_1521_);
lean_inc(v_currMacroScope_1520_);
lean_inc(v_quotContext_1519_);
lean_inc(v_maxHeartbeats_1518_);
lean_inc(v_initHeartbeats_1517_);
lean_inc(v_openDecls_1516_);
lean_inc(v_currNamespace_1515_);
lean_inc_ref(v_fileMap_1513_);
lean_inc_ref(v_fileName_1512_);
v___y_1476_ = v___x_1550_;
v___y_1477_ = v___y_1549_;
v_fileName_1478_ = v_fileName_1512_;
v_fileMap_1479_ = v_fileMap_1513_;
v_currNamespace_1480_ = v_currNamespace_1515_;
v_openDecls_1481_ = v_openDecls_1516_;
v_initHeartbeats_1482_ = v_initHeartbeats_1517_;
v_maxHeartbeats_1483_ = v_maxHeartbeats_1518_;
v_quotContext_1484_ = v_quotContext_1519_;
v_currMacroScope_1485_ = v_currMacroScope_1520_;
v_cancelTk_x3f_1486_ = v_cancelTk_x3f_1521_;
v_inheritedTraceOptions_1487_ = v_inheritedTraceOptions_1522_;
v_currRecDepth_1488_ = v_currRecDepth_1507_;
v_ref_1489_ = v_ref_1508_;
v_suppressElabErrors_1490_ = v_suppressElabErrors_1509_;
v_checkDeprecated_1491_ = v_checkDeprecated_1510_;
v_isRecordingDeps_1492_ = v_isRecordingDeps_1511_;
v___y_1493_ = v_a_1384_;
goto v___jp_1475_;
}
}
else
{
if (v___x_1553_ == 0)
{
lean_inc_ref(v_inheritedTraceOptions_1522_);
lean_inc(v_cancelTk_x3f_1521_);
lean_inc(v_currMacroScope_1520_);
lean_inc(v_quotContext_1519_);
lean_inc(v_maxHeartbeats_1518_);
lean_inc(v_initHeartbeats_1517_);
lean_inc(v_openDecls_1516_);
lean_inc(v_currNamespace_1515_);
lean_inc_ref(v_fileMap_1513_);
lean_inc_ref(v_fileName_1512_);
v___y_1476_ = v___x_1550_;
v___y_1477_ = v___y_1549_;
v_fileName_1478_ = v_fileName_1512_;
v_fileMap_1479_ = v_fileMap_1513_;
v_currNamespace_1480_ = v_currNamespace_1515_;
v_openDecls_1481_ = v_openDecls_1516_;
v_initHeartbeats_1482_ = v_initHeartbeats_1517_;
v_maxHeartbeats_1483_ = v_maxHeartbeats_1518_;
v_quotContext_1484_ = v_quotContext_1519_;
v_currMacroScope_1485_ = v_currMacroScope_1520_;
v_cancelTk_x3f_1486_ = v_cancelTk_x3f_1521_;
v_inheritedTraceOptions_1487_ = v_inheritedTraceOptions_1522_;
v_currRecDepth_1488_ = v_currRecDepth_1507_;
v_ref_1489_ = v_ref_1508_;
v_suppressElabErrors_1490_ = v_suppressElabErrors_1509_;
v_checkDeprecated_1491_ = v_checkDeprecated_1510_;
v_isRecordingDeps_1492_ = v_isRecordingDeps_1511_;
v___y_1493_ = v_a_1384_;
goto v___jp_1475_;
}
else
{
uint8_t v___x_1559_; 
v___x_1559_ = 0;
v___y_1524_ = v___x_1559_;
v___y_1525_ = v___y_1549_;
v___y_1526_ = v___x_1550_;
goto v___jp_1523_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___boxed(lean_object* v_addSubgoalsMsg_1563_, lean_object* v_checkState_x3f_1564_, lean_object* v_e_1565_, lean_object* v_a_1566_, lean_object* v_a_1567_, lean_object* v_a_1568_, lean_object* v_a_1569_, lean_object* v_a_1570_, lean_object* v_a_1571_, lean_object* v_a_1572_, lean_object* v_a_1573_, lean_object* v_a_1574_){
_start:
{
uint8_t v_addSubgoalsMsg_boxed_1575_; lean_object* v_res_1576_; 
v_addSubgoalsMsg_boxed_1575_ = lean_unbox(v_addSubgoalsMsg_1563_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore(v_addSubgoalsMsg_boxed_1575_, v_checkState_x3f_1564_, v_e_1565_, v_a_1566_, v_a_1567_, v_a_1568_, v_a_1569_, v_a_1570_, v_a_1571_, v_a_1572_, v_a_1573_);
v_res_1576_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1576_, 0, _res.v0);
}
lean_dec(v_a_1573_);
lean_dec_ref(v_a_1572_);
lean_dec(v_a_1571_);
lean_dec_ref(v_a_1570_);
lean_dec(v_a_1569_);
lean_dec_ref(v_a_1568_);
lean_dec(v_a_1567_);
lean_dec_ref(v_a_1566_);
return v_res_1576_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore_spec__0(lean_object* v_as_1577_, size_t v_sz_1578_, size_t v_i_1579_, lean_object* v_b_1580_, lean_object* v___y_1581_, lean_object* v___y_1582_, lean_object* v___y_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore_spec__0___redArg(v_as_1577_, v_sz_1578_, v_i_1579_, v_b_1580_, v___y_1585_, v___y_1586_, v___y_1587_, v___y_1588_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore_spec__0___boxed(lean_object* v_as_1592_, lean_object* v_sz_1593_, lean_object* v_i_1594_, lean_object* v_b_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_, lean_object* v___y_1598_, lean_object* v___y_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_){
_start:
{
size_t v_sz_boxed_1605_; size_t v_i_boxed_1606_; lean_object* v_res_1607_; 
v_sz_boxed_1605_ = lean_unbox_usize(v_sz_1593_);
lean_dec(v_sz_1593_);
v_i_boxed_1606_ = lean_unbox_usize(v_i_1594_);
lean_dec(v_i_1594_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore_spec__0(v_as_1592_, v_sz_boxed_1605_, v_i_boxed_1606_, v_b_1595_, v___y_1596_, v___y_1597_, v___y_1598_, v___y_1599_, v___y_1600_, v___y_1601_, v___y_1602_, v___y_1603_);
v_res_1607_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1607_, 0, _res.v0);
}
lean_dec(v___y_1603_);
lean_dec_ref(v___y_1602_);
lean_dec(v___y_1601_);
lean_dec_ref(v___y_1600_);
lean_dec(v___y_1599_);
lean_dec_ref(v___y_1598_);
lean_dec(v___y_1597_);
lean_dec_ref(v___y_1596_);
lean_dec_ref(v_as_1592_);
return v_res_1607_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Tactic_TryThis_addExactSuggestion_spec__0_spec__0_spec__1___redArg(lean_object* v_ref_1608_, lean_object* v_msgData_1609_, uint8_t v_severity_1610_, uint8_t v_isSilent_1611_, lean_object* v___y_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_){
_start:
{
uint8_t v___y_1618_; lean_object* v___y_1619_; lean_object* v___y_1620_; lean_object* v___y_1621_; lean_object* v___y_1622_; uint8_t v___y_1623_; lean_object* v___y_1624_; lean_object* v_toCold_1625_; lean_object* v___y_1626_; lean_object* v___y_1655_; lean_object* v___y_1656_; uint8_t v___y_1657_; uint8_t v___y_1658_; lean_object* v___y_1659_; uint8_t v___y_1660_; lean_object* v___y_1661_; lean_object* v___y_1662_; uint8_t v___y_1676_; lean_object* v___y_1677_; lean_object* v___y_1678_; uint8_t v___y_1679_; uint8_t v___y_1680_; lean_object* v___y_1681_; lean_object* v___y_1682_; uint8_t v___y_1686_; uint8_t v___y_1687_; uint8_t v___x_1697_; uint8_t v___y_1699_; uint8_t v___x_1705_; 
v___x_1697_ = 2;
v___x_1705_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1610_, v___x_1697_);
if (v___x_1705_ == 0)
{
v___y_1699_ = v___x_1705_;
goto v___jp_1698_;
}
else
{
uint8_t v___x_1706_; 
lean_inc_ref(v_msgData_1609_);
v___x_1706_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_1609_);
if (v___x_1706_ == 0)
{
v___y_1699_ = v___x_1706_;
goto v___jp_1698_;
}
else
{
lean_object* v___x_1707_; uint8_t v_tag_1708_; 
lean_dec_ref(v_msgData_1609_);
v___x_1707_ = lean_box(0);
v_tag_1708_ = 0;
struct lean_results_1 _res = {v___x_1707_, v_tag_1708_};
return _res;
}
}
v___jp_1617_:
{
lean_object* v_currNamespace_1627_; lean_object* v_openDecls_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; lean_object* v___x_1632_; lean_object* v_env_1633_; lean_object* v_nextMacroScope_1634_; lean_object* v_ngen_1635_; lean_object* v_auxDeclNGen_1636_; lean_object* v_traceState_1637_; lean_object* v_cache_1638_; lean_object* v_recordedDeps_1639_; lean_object* v_messages_1640_; lean_object* v_infoState_1641_; lean_object* v_snapshotTasks_1642_; lean_object* v___x_1644_; uint8_t v_isShared_1645_; uint8_t v_isSharedCheck_1653_; 
v_currNamespace_1627_ = lean_ctor_get(v_toCold_1625_, 4);
v_openDecls_1628_ = lean_ctor_get(v_toCold_1625_, 5);
lean_inc(v_openDecls_1628_);
lean_inc(v_currNamespace_1627_);
v___x_1629_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1629_, 0, v_currNamespace_1627_);
lean_ctor_set(v___x_1629_, 1, v_openDecls_1628_);
v___x_1630_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1630_, 0, v___x_1629_);
lean_ctor_set(v___x_1630_, 1, v___y_1624_);
lean_inc_ref(v___y_1622_);
lean_inc_ref(v___y_1621_);
v___x_1631_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1631_, 0, v___y_1621_);
lean_ctor_set(v___x_1631_, 1, v___y_1620_);
lean_ctor_set(v___x_1631_, 2, v___y_1619_);
lean_ctor_set(v___x_1631_, 3, v___y_1622_);
lean_ctor_set(v___x_1631_, 4, v___x_1630_);
lean_ctor_set_uint8(v___x_1631_, sizeof(void*)*5, v___y_1623_);
lean_ctor_set_uint8(v___x_1631_, sizeof(void*)*5 + 1, v___y_1618_);
lean_ctor_set_uint8(v___x_1631_, sizeof(void*)*5 + 2, v_isSilent_1611_);
v___x_1632_ = lean_st_ref_take(v___y_1626_);
v_env_1633_ = lean_ctor_get(v___x_1632_, 0);
v_nextMacroScope_1634_ = lean_ctor_get(v___x_1632_, 1);
v_ngen_1635_ = lean_ctor_get(v___x_1632_, 2);
v_auxDeclNGen_1636_ = lean_ctor_get(v___x_1632_, 3);
v_traceState_1637_ = lean_ctor_get(v___x_1632_, 4);
v_cache_1638_ = lean_ctor_get(v___x_1632_, 5);
v_recordedDeps_1639_ = lean_ctor_get(v___x_1632_, 6);
v_messages_1640_ = lean_ctor_get(v___x_1632_, 7);
v_infoState_1641_ = lean_ctor_get(v___x_1632_, 8);
v_snapshotTasks_1642_ = lean_ctor_get(v___x_1632_, 9);
v_isSharedCheck_1653_ = !lean_is_exclusive(v___x_1632_);
if (v_isSharedCheck_1653_ == 0)
{
v___x_1644_ = v___x_1632_;
v_isShared_1645_ = v_isSharedCheck_1653_;
goto v_resetjp_1643_;
}
else
{
lean_inc(v_snapshotTasks_1642_);
lean_inc(v_infoState_1641_);
lean_inc(v_messages_1640_);
lean_inc(v_recordedDeps_1639_);
lean_inc(v_cache_1638_);
lean_inc(v_traceState_1637_);
lean_inc(v_auxDeclNGen_1636_);
lean_inc(v_ngen_1635_);
lean_inc(v_nextMacroScope_1634_);
lean_inc(v_env_1633_);
lean_dec(v___x_1632_);
v___x_1644_ = lean_box(0);
v_isShared_1645_ = v_isSharedCheck_1653_;
goto v_resetjp_1643_;
}
v_resetjp_1643_:
{
lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1649_; 
v___x_1646_ = lean_box(0);
v___x_1647_ = l_Lean_MessageLog_add(v___x_1631_, v_messages_1640_);
if (v_isShared_1645_ == 0)
{
lean_ctor_set(v___x_1644_, 7, v___x_1647_);
v___x_1649_ = v___x_1644_;
goto v_reusejp_1648_;
}
else
{
lean_object* v_reuseFailAlloc_1652_; 
v_reuseFailAlloc_1652_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1652_, 0, v_env_1633_);
lean_ctor_set(v_reuseFailAlloc_1652_, 1, v_nextMacroScope_1634_);
lean_ctor_set(v_reuseFailAlloc_1652_, 2, v_ngen_1635_);
lean_ctor_set(v_reuseFailAlloc_1652_, 3, v_auxDeclNGen_1636_);
lean_ctor_set(v_reuseFailAlloc_1652_, 4, v_traceState_1637_);
lean_ctor_set(v_reuseFailAlloc_1652_, 5, v_cache_1638_);
lean_ctor_set(v_reuseFailAlloc_1652_, 6, v_recordedDeps_1639_);
lean_ctor_set(v_reuseFailAlloc_1652_, 7, v___x_1647_);
lean_ctor_set(v_reuseFailAlloc_1652_, 8, v_infoState_1641_);
lean_ctor_set(v_reuseFailAlloc_1652_, 9, v_snapshotTasks_1642_);
v___x_1649_ = v_reuseFailAlloc_1652_;
goto v_reusejp_1648_;
}
v_reusejp_1648_:
{
lean_object* v___x_1650_; uint8_t v_tag_1651_; 
v___x_1650_ = lean_st_ref_put(v___y_1626_, v___x_1649_);
v_tag_1651_ = 0;
struct lean_results_1 _res = {v___x_1646_, v_tag_1651_};
return _res;
}
}
}
v___jp_1654_:
{
lean_object* v_fileName_1663_; lean_object* v_fileMap_1664_; lean_object* v___x_1665_; lean_object* v___y_1666_; uint8_t v___y_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; 
v_fileName_1663_ = lean_ctor_get(v___y_1661_, 0);
v_fileMap_1664_ = lean_ctor_get(v___y_1661_, 1);
v___x_1665_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_1609_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSuggestion_spec__0(v___x_1665_, v___y_1612_, v___y_1613_, v___y_1614_, v___y_1615_);
v___y_1666_ = _res.v0;
v___y_1667_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_1664_, 2);
v___x_1668_ = l_Lean_FileMap_toPosition(v_fileMap_1664_, v___y_1659_);
lean_dec(v___y_1659_);
v___x_1669_ = l_Lean_FileMap_toPosition(v_fileMap_1664_, v___y_1662_);
lean_dec(v___y_1662_);
v___x_1670_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1670_, 0, v___x_1669_);
v___x_1671_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___closed__0));
if (v___y_1660_ == 0)
{
lean_dec_ref(v___y_1656_);
v___y_1618_ = v___y_1657_;
v___y_1619_ = v___x_1670_;
v___y_1620_ = v___x_1668_;
v___y_1621_ = v_fileName_1663_;
v___y_1622_ = v___x_1671_;
v___y_1623_ = v___y_1658_;
v___y_1624_ = v___y_1666_;
v_toCold_1625_ = v___y_1655_;
v___y_1626_ = v___y_1615_;
goto v___jp_1617_;
}
else
{
uint8_t v___x_1672_; 
lean_inc(v___y_1666_);
v___x_1672_ = l_Lean_MessageData_hasTag(v___y_1656_, v___y_1666_);
if (v___x_1672_ == 0)
{
lean_object* v___x_1673_; uint8_t v_tag_1674_; 
lean_dec_ref_known(v___x_1670_, 1);
lean_dec_ref(v___x_1668_);
lean_dec(v___y_1666_);
v___x_1673_ = lean_box(0);
v_tag_1674_ = 0;
struct lean_results_1 _res = {v___x_1673_, v_tag_1674_};
return _res;
}
else
{
v___y_1618_ = v___y_1657_;
v___y_1619_ = v___x_1670_;
v___y_1620_ = v___x_1668_;
v___y_1621_ = v_fileName_1663_;
v___y_1622_ = v___x_1671_;
v___y_1623_ = v___y_1658_;
v___y_1624_ = v___y_1666_;
v_toCold_1625_ = v___y_1655_;
v___y_1626_ = v___y_1615_;
goto v___jp_1617_;
}
}
}
v___jp_1675_:
{
lean_object* v___x_1683_; 
v___x_1683_ = l_Lean_Syntax_getTailPos_x3f(v___y_1681_, v___y_1680_);
lean_dec(v___y_1681_);
if (!lean_is_scalar(v___x_1683_))
{
lean_object* v_val_1684_; 
v_val_1684_ = lean_ctor_get(v___x_1683_, 0);
lean_inc(v_val_1684_);
lean_dec_ref_known(v___x_1683_, 1);
v___y_1655_ = v___y_1677_;
v___y_1656_ = v___y_1678_;
v___y_1657_ = v___y_1679_;
v___y_1658_ = v___y_1680_;
v___y_1659_ = v___y_1682_;
v___y_1660_ = v___y_1676_;
v___y_1661_ = v___y_1677_;
v___y_1662_ = v_val_1684_;
goto v___jp_1654_;
}
else
{
lean_inc(v___y_1682_);
v___y_1655_ = v___y_1677_;
v___y_1656_ = v___y_1678_;
v___y_1657_ = v___y_1679_;
v___y_1658_ = v___y_1680_;
v___y_1659_ = v___y_1682_;
v___y_1660_ = v___y_1676_;
v___y_1661_ = v___y_1677_;
v___y_1662_ = v___y_1682_;
goto v___jp_1654_;
}
}
v___jp_1685_:
{
lean_object* v_toCold_1688_; lean_object* v_ref_1689_; uint8_t v_suppressElabErrors_1690_; lean_object* v___x_1691_; lean_object* v___f_1692_; lean_object* v_ref_1693_; lean_object* v___x_1694_; 
v_toCold_1688_ = lean_ctor_get(v___y_1614_, 0);
v_ref_1689_ = lean_ctor_get(v___y_1614_, 2);
v_suppressElabErrors_1690_ = lean_ctor_get_uint8(v___y_1614_, sizeof(void*)*3 + 2);
v___x_1691_ = lean_box(v_suppressElabErrors_1690_);
v___f_1692_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1692_, 0, v___x_1691_);
v_ref_1693_ = l_Lean_replaceRef(v_ref_1608_, v_ref_1689_);
v___x_1694_ = l_Lean_Syntax_getPos_x3f(v_ref_1693_, v___y_1686_);
if (!lean_is_scalar(v___x_1694_))
{
lean_object* v_val_1696_; 
v_val_1696_ = lean_ctor_get(v___x_1694_, 0);
lean_inc(v_val_1696_);
lean_dec_ref_known(v___x_1694_, 1);
v___y_1676_ = v_suppressElabErrors_1690_;
v___y_1677_ = v_toCold_1688_;
v___y_1678_ = v___f_1692_;
v___y_1679_ = v___y_1687_;
v___y_1680_ = v___y_1686_;
v___y_1681_ = v_ref_1693_;
v___y_1682_ = v_val_1696_;
goto v___jp_1675_;
}
else
{
lean_object* v___x_1695_; 
v___x_1695_ = lean_unsigned_to_nat(0u);
v___y_1676_ = v_suppressElabErrors_1690_;
v___y_1677_ = v_toCold_1688_;
v___y_1678_ = v___f_1692_;
v___y_1679_ = v___y_1687_;
v___y_1680_ = v___y_1686_;
v___y_1681_ = v_ref_1693_;
v___y_1682_ = v___x_1695_;
goto v___jp_1675_;
}
}
v___jp_1698_:
{
uint8_t v___x_1700_; uint8_t v___x_1701_; 
v___x_1700_ = 1;
v___x_1701_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1610_, v___x_1700_);
if (v___x_1701_ == 0)
{
v___y_1686_ = v___y_1699_;
v___y_1687_ = v_severity_1610_;
goto v___jp_1685_;
}
else
{
lean_object* v___x_1702_; lean_object* v___x_1703_; uint8_t v___x_1704_; 
v___x_1702_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1614_);
v___x_1703_ = l_Lean_warningAsError;
v___x_1704_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0_spec__2(v___x_1702_, v___x_1703_);
lean_dec_ref(v___x_1702_);
if (v___x_1704_ == 0)
{
v___y_1686_ = v___y_1699_;
v___y_1687_ = v_severity_1610_;
goto v___jp_1685_;
}
else
{
v___y_1686_ = v___y_1699_;
v___y_1687_ = v___x_1697_;
goto v___jp_1685_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Tactic_TryThis_addExactSuggestion_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_ref_1709_, lean_object* v_msgData_1710_, lean_object* v_severity_1711_, lean_object* v_isSilent_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_){
_start:
{
uint8_t v_severity_boxed_1718_; uint8_t v_isSilent_boxed_1719_; lean_object* v_res_1720_; 
v_severity_boxed_1718_ = lean_unbox(v_severity_1711_);
v_isSilent_boxed_1719_ = lean_unbox(v_isSilent_1712_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Tactic_TryThis_addExactSuggestion_spec__0_spec__0_spec__1___redArg(v_ref_1709_, v_msgData_1710_, v_severity_boxed_1718_, v_isSilent_boxed_1719_, v___y_1713_, v___y_1714_, v___y_1715_, v___y_1716_);
v_res_1720_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1720_, 0, _res.v0);
}
lean_dec(v___y_1716_);
lean_dec_ref(v___y_1715_);
lean_dec(v___y_1714_);
lean_dec_ref(v___y_1713_);
lean_dec(v_ref_1709_);
return v_res_1720_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Tactic_TryThis_addExactSuggestion_spec__0_spec__0(lean_object* v_msgData_1721_, uint8_t v_severity_1722_, uint8_t v_isSilent_1723_, lean_object* v___y_1724_, lean_object* v___y_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_){
_start:
{
lean_object* v_ref_1733_; 
v_ref_1733_ = lean_ctor_get(v___y_1730_, 2);
return l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Tactic_TryThis_addExactSuggestion_spec__0_spec__0_spec__1___redArg(v_ref_1733_, v_msgData_1721_, v_severity_1722_, v_isSilent_1723_, v___y_1728_, v___y_1729_, v___y_1730_, v___y_1731_);
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Tactic_TryThis_addExactSuggestion_spec__0_spec__0___boxed(lean_object* v_msgData_1736_, lean_object* v_severity_1737_, lean_object* v_isSilent_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_){
_start:
{
uint8_t v_severity_boxed_1748_; uint8_t v_isSilent_boxed_1749_; lean_object* v_res_1750_; 
v_severity_boxed_1748_ = lean_unbox(v_severity_1737_);
v_isSilent_boxed_1749_ = lean_unbox(v_isSilent_1738_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Tactic_TryThis_addExactSuggestion_spec__0_spec__0(v_msgData_1736_, v_severity_boxed_1748_, v_isSilent_boxed_1749_, v___y_1739_, v___y_1740_, v___y_1741_, v___y_1742_, v___y_1743_, v___y_1744_, v___y_1745_, v___y_1746_);
v_res_1750_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1750_, 0, _res.v0);
}
lean_dec(v___y_1746_);
lean_dec_ref(v___y_1745_);
lean_dec(v___y_1744_);
lean_dec_ref(v___y_1743_);
lean_dec(v___y_1742_);
lean_dec_ref(v___y_1741_);
lean_dec(v___y_1740_);
lean_dec_ref(v___y_1739_);
return v_res_1750_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logInfo___at___00Lean_Meta_Tactic_TryThis_addExactSuggestion_spec__0(lean_object* v_msgData_1751_, lean_object* v___y_1752_, lean_object* v___y_1753_, lean_object* v___y_1754_, lean_object* v___y_1755_, lean_object* v___y_1756_, lean_object* v___y_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_){
_start:
{
uint8_t v___x_1761_; uint8_t v___x_1762_; 
v___x_1761_ = 0;
v___x_1762_ = 0;
return l_Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Tactic_TryThis_addExactSuggestion_spec__0_spec__0(v_msgData_1751_, v___x_1761_, v___x_1762_, v___y_1752_, v___y_1753_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_, v___y_1759_);
}
}
LEAN_EXPORT lean_object* l_Lean_logInfo___at___00Lean_Meta_Tactic_TryThis_addExactSuggestion_spec__0___boxed(lean_object* v_msgData_1765_, lean_object* v___y_1766_, lean_object* v___y_1767_, lean_object* v___y_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_, lean_object* v___y_1771_, lean_object* v___y_1772_, lean_object* v___y_1773_, lean_object* v___y_1774_){
_start:
{
lean_object* v_res_1775_; 
{
struct lean_results_1 _res = l_Lean_logInfo___at___00Lean_Meta_Tactic_TryThis_addExactSuggestion_spec__0(v_msgData_1765_, v___y_1766_, v___y_1767_, v___y_1768_, v___y_1769_, v___y_1770_, v___y_1771_, v___y_1772_, v___y_1773_);
v_res_1775_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1775_, 0, _res.v0);
}
lean_dec(v___y_1773_);
lean_dec_ref(v___y_1772_);
lean_dec(v___y_1771_);
lean_dec_ref(v___y_1770_);
lean_dec(v___y_1769_);
lean_dec_ref(v___y_1768_);
lean_dec(v___y_1767_);
lean_dec_ref(v___y_1766_);
return v_res_1775_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addExactSuggestion(lean_object* v_ref_1777_, lean_object* v_e_1778_, lean_object* v_origSpan_x3f_1779_, uint8_t v_addSubgoalsMsg_1780_, lean_object* v_codeActionPrefix_x3f_1781_, lean_object* v_checkState_x3f_1782_, uint8_t v_tacticErrorAsInfo_1783_, lean_object* v_a_1784_, lean_object* v_a_1785_, lean_object* v_a_1786_, lean_object* v_a_1787_, lean_object* v_a_1788_, lean_object* v_a_1789_, lean_object* v_a_1790_, lean_object* v_a_1791_){
_start:
{
lean_object* v___y_1793_; uint8_t v___y_1794_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore(v_addSubgoalsMsg_1780_, v_checkState_x3f_1782_, v_e_1778_, v_a_1784_, v_a_1785_, v_a_1786_, v_a_1787_, v_a_1788_, v_a_1789_, v_a_1790_, v_a_1791_);
v___y_1793_ = _res.v0;
v___y_1794_ = _res.v1;
}
if (v___y_1794_ == 0)
{
if (lean_obj_tag(v___y_1793_) == 0)
{
lean_object* v_val_1795_; lean_object* v___x_1796_; uint8_t v___x_1797_; lean_object* v___x_1798_; 
v_val_1795_ = lean_ctor_get(v___y_1793_, 0);
lean_inc(v_val_1795_);
lean_dec_ref_known(v___y_1793_, 1);
v___x_1796_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addExactSuggestion___closed__0));
v___x_1797_ = 4;
v___x_1798_ = l_Lean_MessageData_nil;
return l_Lean_Meta_Tactic_TryThis_addSuggestion(v_ref_1777_, v_val_1795_, v_origSpan_x3f_1779_, v___x_1796_, v_codeActionPrefix_x3f_1781_, v___x_1797_, v___x_1798_, v_a_1790_, v_a_1791_);
}
else
{
lean_dec(v_codeActionPrefix_x3f_1781_);
lean_dec(v_origSpan_x3f_1779_);
lean_dec(v_ref_1777_);
if (v_tacticErrorAsInfo_1783_ == 0)
{
lean_object* v_val_1801_; 
v_val_1801_ = lean_ctor_get(v___y_1793_, 0);
lean_inc(v_val_1801_);
lean_dec_ref_known(v___y_1793_, 1);
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__2___redArg(v_val_1801_, v_a_1788_, v_a_1789_, v_a_1790_, v_a_1791_);
}
else
{
lean_object* v_val_1804_; 
v_val_1804_ = lean_ctor_get(v___y_1793_, 0);
lean_inc(v_val_1804_);
lean_dec_ref_known(v___y_1793_, 1);
return l_Lean_logInfo___at___00Lean_Meta_Tactic_TryThis_addExactSuggestion_spec__0(v_val_1804_, v_a_1784_, v_a_1785_, v_a_1786_, v_a_1787_, v_a_1788_, v_a_1789_, v_a_1790_, v_a_1791_);
}
}
}
else
{
uint8_t v_tag_1807_; 
lean_dec(v_codeActionPrefix_x3f_1781_);
lean_dec(v_origSpan_x3f_1779_);
lean_dec(v_ref_1777_);
v_tag_1807_ = 1;
struct lean_results_1 _res = {v___y_1793_, v_tag_1807_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_TryThis_addExactSuggestion___boxed(lean_object* v_ref_1808_, lean_object* v_e_1809_, lean_object* v_origSpan_x3f_1810_, lean_object* v_addSubgoalsMsg_1811_, lean_object* v_codeActionPrefix_x3f_1812_, lean_object* v_checkState_x3f_1813_, lean_object* v_tacticErrorAsInfo_1814_, lean_object* v_a_1815_, lean_object* v_a_1816_, lean_object* v_a_1817_, lean_object* v_a_1818_, lean_object* v_a_1819_, lean_object* v_a_1820_, lean_object* v_a_1821_, lean_object* v_a_1822_, lean_object* v_a_1823_){
_start:
{
uint8_t v_addSubgoalsMsg_boxed_1824_; uint8_t v_tacticErrorAsInfo_boxed_1825_; lean_object* v_res_1826_; 
v_addSubgoalsMsg_boxed_1824_ = lean_unbox(v_addSubgoalsMsg_1811_);
v_tacticErrorAsInfo_boxed_1825_ = lean_unbox(v_tacticErrorAsInfo_1814_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_addExactSuggestion(v_ref_1808_, v_e_1809_, v_origSpan_x3f_1810_, v_addSubgoalsMsg_boxed_1824_, v_codeActionPrefix_x3f_1812_, v_checkState_x3f_1813_, v_tacticErrorAsInfo_boxed_1825_, v_a_1815_, v_a_1816_, v_a_1817_, v_a_1818_, v_a_1819_, v_a_1820_, v_a_1821_, v_a_1822_);
v_res_1826_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1826_, 0, _res.v0);
}
lean_dec(v_a_1822_);
lean_dec_ref(v_a_1821_);
lean_dec(v_a_1820_);
lean_dec_ref(v_a_1819_);
lean_dec(v_a_1818_);
lean_dec_ref(v_a_1817_);
lean_dec(v_a_1816_);
lean_dec_ref(v_a_1815_);
return v_res_1826_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Tactic_TryThis_addExactSuggestion_spec__0_spec__0_spec__1(lean_object* v_ref_1827_, lean_object* v_msgData_1828_, uint8_t v_severity_1829_, uint8_t v_isSilent_1830_, lean_object* v___y_1831_, lean_object* v___y_1832_, lean_object* v___y_1833_, lean_object* v___y_1834_, lean_object* v___y_1835_, lean_object* v___y_1836_, lean_object* v___y_1837_, lean_object* v___y_1838_){
_start:
{
return l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Tactic_TryThis_addExactSuggestion_spec__0_spec__0_spec__1___redArg(v_ref_1827_, v_msgData_1828_, v_severity_1829_, v_isSilent_1830_, v___y_1835_, v___y_1836_, v___y_1837_, v___y_1838_);
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Tactic_TryThis_addExactSuggestion_spec__0_spec__0_spec__1___boxed(lean_object* v_ref_1842_, lean_object* v_msgData_1843_, lean_object* v_severity_1844_, lean_object* v_isSilent_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_, lean_object* v___y_1849_, lean_object* v___y_1850_, lean_object* v___y_1851_, lean_object* v___y_1852_, lean_object* v___y_1853_, lean_object* v___y_1854_){
_start:
{
uint8_t v_severity_boxed_1855_; uint8_t v_isSilent_boxed_1856_; lean_object* v_res_1857_; 
v_severity_boxed_1855_ = lean_unbox(v_severity_1844_);
v_isSilent_boxed_1856_ = lean_unbox(v_isSilent_1845_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Tactic_TryThis_addExactSuggestion_spec__0_spec__0_spec__1(v_ref_1842_, v_msgData_1843_, v_severity_boxed_1855_, v_isSilent_boxed_1856_, v___y_1846_, v___y_1847_, v___y_1848_, v___y_1849_, v___y_1850_, v___y_1851_, v___y_1852_, v___y_1853_);
v_res_1857_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1857_, 0, _res.v0);
}
lean_dec(v___y_1853_);
lean_dec_ref(v___y_1852_);
lean_dec(v___y_1851_);
lean_dec_ref(v___y_1850_);
lean_dec(v___y_1849_);
lean_dec_ref(v___y_1848_);
lean_dec(v___y_1847_);
lean_dec_ref(v___y_1846_);
lean_dec(v_ref_1842_);
return v_res_1857_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_TryThis_addExactSuggestions_spec__1___redArg(uint8_t v_tacticErrorAsInfo_1858_, lean_object* v_as_1859_, size_t v_sz_1860_, size_t v_i_1861_, lean_object* v_b_1862_, lean_object* v___y_1863_, lean_object* v___y_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_){
_start:
{
lean_object* v_a_1869_; uint8_t v___x_1874_; 
v___x_1874_ = lean_usize_dec_lt(v_i_1861_, v_sz_1860_);
if (v___x_1874_ == 0)
{
uint8_t v_tag_1875_; 
v_tag_1875_ = 0;
struct lean_results_1 _res = {v_b_1862_, v_tag_1875_};
return _res;
}
else
{
lean_object* v_fst_1876_; lean_object* v_snd_1877_; lean_object* v___x_1879_; uint8_t v_isShared_1880_; uint8_t v_isSharedCheck_1896_; 
v_fst_1876_ = lean_ctor_get(v_b_1862_, 0);
v_snd_1877_ = lean_ctor_get(v_b_1862_, 1);
v_isSharedCheck_1896_ = !lean_is_exclusive(v_b_1862_);
if (v_isSharedCheck_1896_ == 0)
{
v___x_1879_ = v_b_1862_;
v_isShared_1880_ = v_isSharedCheck_1896_;
goto v_resetjp_1878_;
}
else
{
lean_inc(v_snd_1877_);
lean_inc(v_fst_1876_);
lean_dec(v_b_1862_);
v___x_1879_ = lean_box(0);
v_isShared_1880_ = v_isSharedCheck_1896_;
goto v_resetjp_1878_;
}
v_resetjp_1878_:
{
lean_object* v_a_1881_; 
v_a_1881_ = lean_array_uget_borrowed(v_as_1859_, v_i_1861_);
if (lean_obj_tag(v_a_1881_) == 0)
{
lean_object* v_val_1882_; lean_object* v___x_1883_; lean_object* v___x_1885_; 
v_val_1882_ = lean_ctor_get(v_a_1881_, 0);
lean_inc(v_val_1882_);
v___x_1883_ = lean_array_push(v_fst_1876_, v_val_1882_);
if (v_isShared_1880_ == 0)
{
lean_ctor_set(v___x_1879_, 0, v___x_1883_);
v___x_1885_ = v___x_1879_;
goto v_reusejp_1884_;
}
else
{
lean_object* v_reuseFailAlloc_1886_; 
v_reuseFailAlloc_1886_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1886_, 0, v___x_1883_);
lean_ctor_set(v_reuseFailAlloc_1886_, 1, v_snd_1877_);
v___x_1885_ = v_reuseFailAlloc_1886_;
goto v_reusejp_1884_;
}
v_reusejp_1884_:
{
v_a_1869_ = v___x_1885_;
goto v___jp_1868_;
}
}
else
{
lean_object* v_val_1887_; 
v_val_1887_ = lean_ctor_get(v_a_1881_, 0);
if (v_tacticErrorAsInfo_1858_ == 0)
{
lean_object* v___y_1893_; uint8_t v___y_1894_; 
lean_inc(v_val_1887_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_evalTacticWithState_spec__2___redArg(v_val_1887_, v___y_1863_, v___y_1864_, v___y_1865_, v___y_1866_);
v___y_1893_ = _res.v0;
v___y_1894_ = _res.v1;
}
if (v___y_1894_ == 0)
{
lean_dec(v___y_1893_);
goto v___jp_1888_;
}
else
{
uint8_t v_tag_1895_; 
lean_del_object(v___x_1879_);
lean_dec(v_snd_1877_);
lean_dec(v_fst_1876_);
v_tag_1895_ = 1;
struct lean_results_1 _res = {v___y_1893_, v_tag_1895_};
return _res;
}
}
else
{
goto v___jp_1888_;
}
v___jp_1888_:
{
lean_object* v___x_1889_; lean_object* v___x_1891_; 
lean_inc(v_val_1887_);
v___x_1889_ = lean_array_push(v_snd_1877_, v_val_1887_);
if (v_isShared_1880_ == 0)
{
lean_ctor_set(v___x_1879_, 1, v___x_1889_);
v___x_1891_ = v___x_1879_;
goto v_reusejp_1890_;
}
else
{
lean_object* v_reuseFailAlloc_1892_; 
v_reuseFailAlloc_1892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1892_, 0, v_fst_1876_);
lean_ctor_set(v_reuseFailAlloc_1892_, 1, v___x_1889_);
v___x_1891_ = v_reuseFailAlloc_1892_;
goto v_reusejp_1890_;
}
v_reusejp_1890_:
{
v_a_1869_ = v___x_1891_;
goto v___jp_1868_;
}
}
}
}
}
v___jp_1868_:
{
size_t v___x_1870_; size_t v___x_1871_; 
v___x_1870_ = ((size_t)1ULL);
v___x_1871_ = lean_usize_add(v_i_1861_, v___x_1870_);
v_i_1861_ = v___x_1871_;
v_b_1862_ = v_a_1869_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_TryThis_addExactSuggestions_spec__1___redArg___boxed(lean_object* v_tacticErrorAsInfo_1897_, lean_object* v_as_1898_, lean_object* v_sz_1899_, lean_object* v_i_1900_, lean_object* v_b_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_, lean_object* v___y_1904_, lean_object* v___y_1905_, lean_object* v___y_1906_){
_start:
{
uint8_t v_tacticErrorAsInfo_boxed_1907_; size_t v_sz_boxed_1908_; size_t v_i_boxed_1909_; lean_object* v_res_1910_; 
v_tacticErrorAsInfo_boxed_1907_ = lean_unbox(v_tacticErrorAsInfo_1897_);
v_sz_boxed_1908_ = lean_unbox_usize(v_sz_1899_);
lean_dec(v_sz_1899_);
v_i_boxed_1909_ = lean_unbox_usize(v_i_1900_);
lean_dec(v_i_1900_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_TryThis_addExactSuggestions_spec__1___redArg(v_tacticErrorAsInfo_boxed_1907_, v_as_1898_, v_sz_boxed_1908_, v_i_boxed_1909_, v_b_1901_, v___y_1902_, v___y_1903_, v___y_1904_, v___y_1905_);
v_res_1910_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1910_, 0, _res.v0);
}
lean_dec(v___y_1905_);
lean_dec_ref(v___y_1904_);
lean_dec(v___y_1903_);
lean_dec_ref(v___y_1902_);
lean_dec_ref(v_as_1898_);
return v_res_1910_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addExactSuggestions_spec__0(uint8_t v_addSubgoalsMsg_1911_, lean_object* v_checkState_x3f_1912_, size_t v_sz_1913_, size_t v_i_1914_, lean_object* v_bs_1915_, lean_object* v___y_1916_, lean_object* v___y_1917_, lean_object* v___y_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_, lean_object* v___y_1921_, lean_object* v___y_1922_, lean_object* v___y_1923_){
_start:
{
uint8_t v___x_1925_; 
v___x_1925_ = lean_usize_dec_lt(v_i_1914_, v_sz_1913_);
if (v___x_1925_ == 0)
{
uint8_t v_tag_1926_; 
lean_dec(v_checkState_x3f_1912_);
v_tag_1926_ = 0;
struct lean_results_1 _res = {v_bs_1915_, v_tag_1926_};
return _res;
}
else
{
lean_object* v_v_1927_; lean_object* v___x_1928_; lean_object* v_bs_x27_1929_; lean_object* v___y_1930_; uint8_t v___y_1931_; 
v_v_1927_ = lean_array_uget(v_bs_1915_, v_i_1914_);
v___x_1928_ = lean_unsigned_to_nat(0u);
v_bs_x27_1929_ = lean_array_uset(v_bs_1915_, v_i_1914_, v___x_1928_);
lean_inc(v_checkState_x3f_1912_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore(v_addSubgoalsMsg_1911_, v_checkState_x3f_1912_, v_v_1927_, v___y_1916_, v___y_1917_, v___y_1918_, v___y_1919_, v___y_1920_, v___y_1921_, v___y_1922_, v___y_1923_);
v___y_1930_ = _res.v0;
v___y_1931_ = _res.v1;
}
if (v___y_1931_ == 0)
{
size_t v___x_1932_; size_t v___x_1933_; lean_object* v___x_1934_; 
v___x_1932_ = ((size_t)1ULL);
v___x_1933_ = lean_usize_add(v_i_1914_, v___x_1932_);
v___x_1934_ = lean_array_uset(v_bs_x27_1929_, v_i_1914_, v___y_1930_);
v_i_1914_ = v___x_1933_;
v_bs_1915_ = v___x_1934_;
goto _start;
}
else
{
uint8_t v_tag_1937_; 
lean_dec_ref(v_bs_x27_1929_);
lean_dec(v_checkState_x3f_1912_);
v_tag_1937_ = 1;
struct lean_results_1 _res = {v___y_1930_, v_tag_1937_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addExactSuggestions_spec__0___boxed(lean_object* v_addSubgoalsMsg_1938_, lean_object* v_checkState_x3f_1939_, lean_object* v_sz_1940_, lean_object* v_i_1941_, lean_object* v_bs_1942_, lean_object* v___y_1943_, lean_object* v___y_1944_, lean_object* v___y_1945_, lean_object* v___y_1946_, lean_object* v___y_1947_, lean_object* v___y_1948_, lean_object* v___y_1949_, lean_object* v___y_1950_, lean_object* v___y_1951_){
_start:
{
uint8_t v_addSubgoalsMsg_boxed_1952_; size_t v_sz_boxed_1953_; size_t v_i_boxed_1954_; lean_object* v_res_1955_; 
v_addSubgoalsMsg_boxed_1952_ = lean_unbox(v_addSubgoalsMsg_1938_);
v_sz_boxed_1953_ = lean_unbox_usize(v_sz_1940_);
lean_dec(v_sz_1940_);
v_i_boxed_1954_ = lean_unbox_usize(v_i_1941_);
lean_dec(v_i_1941_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addExactSuggestions_spec__0(v_addSubgoalsMsg_boxed_1952_, v_checkState_x3f_1939_, v_sz_boxed_1953_, v_i_boxed_1954_, v_bs_1942_, v___y_1943_, v___y_1944_, v___y_1945_, v___y_1946_, v___y_1947_, v___y_1948_, v___y_1949_, v___y_1950_);
v_res_1955_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1955_, 0, _res.v0);
}
lean_dec(v___y_1950_);
lean_dec_ref(v___y_1949_);
lean_dec(v___y_1948_);
lean_dec_ref(v___y_1947_);
lean_dec(v___y_1946_);
lean_dec_ref(v___y_1945_);
lean_dec(v___y_1944_);
lean_dec_ref(v___y_1943_);
return v_res_1955_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_TryThis_addExactSuggestions_spec__2(lean_object* v_as_1956_, size_t v_sz_1957_, size_t v_i_1958_, lean_object* v_b_1959_, lean_object* v___y_1960_, lean_object* v___y_1961_, lean_object* v___y_1962_, lean_object* v___y_1963_, lean_object* v___y_1964_, lean_object* v___y_1965_, lean_object* v___y_1966_, lean_object* v___y_1967_){
_start:
{
uint8_t v___x_1969_; 
v___x_1969_ = lean_usize_dec_lt(v_i_1958_, v_sz_1957_);
if (v___x_1969_ == 0)
{
uint8_t v_tag_1970_; 
v_tag_1970_ = 0;
struct lean_results_1 _res = {v_b_1959_, v_tag_1970_};
return _res;
}
else
{
lean_object* v___x_1971_; lean_object* v_a_1972_; lean_object* v___y_1973_; uint8_t v___y_1974_; 
v___x_1971_ = lean_box(0);
v_a_1972_ = lean_array_uget_borrowed(v_as_1956_, v_i_1958_);
lean_inc(v_a_1972_);
{
struct lean_results_1 _res = l_Lean_logInfo___at___00Lean_Meta_Tactic_TryThis_addExactSuggestion_spec__0(v_a_1972_, v___y_1960_, v___y_1961_, v___y_1962_, v___y_1963_, v___y_1964_, v___y_1965_, v___y_1966_, v___y_1967_);
v___y_1973_ = _res.v0;
v___y_1974_ = _res.v1;
}
if (v___y_1974_ == 0)
{
size_t v___x_1975_; size_t v___x_1976_; 
lean_dec(v___y_1973_);
v___x_1975_ = ((size_t)1ULL);
v___x_1976_ = lean_usize_add(v_i_1958_, v___x_1975_);
v_i_1958_ = v___x_1976_;
v_b_1959_ = v___x_1971_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1973_, v___y_1974_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_TryThis_addExactSuggestions_spec__2___boxed(lean_object* v_as_1979_, lean_object* v_sz_1980_, lean_object* v_i_1981_, lean_object* v_b_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_, lean_object* v___y_1988_, lean_object* v___y_1989_, lean_object* v___y_1990_, lean_object* v___y_1991_){
_start:
{
size_t v_sz_boxed_1992_; size_t v_i_boxed_1993_; lean_object* v_res_1994_; 
v_sz_boxed_1992_ = lean_unbox_usize(v_sz_1980_);
lean_dec(v_sz_1980_);
v_i_boxed_1993_ = lean_unbox_usize(v_i_1981_);
lean_dec(v_i_1981_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_TryThis_addExactSuggestions_spec__2(v_as_1979_, v_sz_boxed_1992_, v_i_boxed_1993_, v_b_1982_, v___y_1983_, v___y_1984_, v___y_1985_, v___y_1986_, v___y_1987_, v___y_1988_, v___y_1989_, v___y_1990_);
v_res_1994_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1994_, 0, _res.v0);
}
lean_dec(v___y_1990_);
lean_dec_ref(v___y_1989_);
lean_dec(v___y_1988_);
lean_dec_ref(v___y_1987_);
lean_dec(v___y_1986_);
lean_dec_ref(v___y_1985_);
lean_dec(v___y_1984_);
lean_dec_ref(v___y_1983_);
lean_dec_ref(v_as_1979_);
return v_res_1994_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addExactSuggestions(lean_object* v_ref_2000_, lean_object* v_es_2001_, lean_object* v_origSpan_x3f_2002_, uint8_t v_addSubgoalsMsg_2003_, lean_object* v_codeActionPrefix_x3f_2004_, lean_object* v_checkState_x3f_2005_, uint8_t v_tacticErrorAsInfo_2006_, lean_object* v_a_2007_, lean_object* v_a_2008_, lean_object* v_a_2009_, lean_object* v_a_2010_, lean_object* v_a_2011_, lean_object* v_a_2012_, lean_object* v_a_2013_, lean_object* v_a_2014_){
_start:
{
size_t v_sz_2016_; size_t v___x_2017_; lean_object* v___y_2018_; uint8_t v___y_2019_; 
v_sz_2016_ = lean_array_size(v_es_2001_);
v___x_2017_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addExactSuggestions_spec__0(v_addSubgoalsMsg_2003_, v_checkState_x3f_2005_, v_sz_2016_, v___x_2017_, v_es_2001_, v_a_2007_, v_a_2008_, v_a_2009_, v_a_2010_, v_a_2011_, v_a_2012_, v_a_2013_, v_a_2014_);
v___y_2018_ = _res.v0;
v___y_2019_ = _res.v1;
}
if (v___y_2019_ == 0)
{
lean_object* v___x_2020_; size_t v_sz_2021_; lean_object* v___y_2022_; uint8_t v___y_2023_; 
v___x_2020_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addExactSuggestions___closed__1));
v_sz_2021_ = lean_array_size(v___y_2018_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_TryThis_addExactSuggestions_spec__1___redArg(v_tacticErrorAsInfo_2006_, v___y_2018_, v_sz_2021_, v___x_2017_, v___x_2020_, v_a_2011_, v_a_2012_, v_a_2013_, v_a_2014_);
v___y_2022_ = _res.v0;
v___y_2023_ = _res.v1;
}
lean_dec(v___y_2018_);
if (v___y_2023_ == 0)
{
lean_object* v_fst_2024_; lean_object* v_snd_2025_; lean_object* v___x_2026_; uint8_t v___x_2027_; lean_object* v___x_2028_; lean_object* v___y_2029_; uint8_t v___y_2030_; 
v_fst_2024_ = lean_ctor_get(v___y_2022_, 0);
lean_inc(v_fst_2024_);
v_snd_2025_ = lean_ctor_get(v___y_2022_, 1);
lean_inc(v_snd_2025_);
lean_dec(v___y_2022_);
v___x_2026_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addExactSuggestions___closed__2));
v___x_2027_ = 4;
v___x_2028_ = l_Lean_MessageData_nil;
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_addSuggestions___redArg(v_ref_2000_, v_fst_2024_, v_origSpan_x3f_2002_, v___x_2026_, v_codeActionPrefix_x3f_2004_, v___x_2027_, v___x_2028_, v_a_2013_, v_a_2014_);
v___y_2029_ = _res.v0;
v___y_2030_ = _res.v1;
}
if (v___y_2030_ == 0)
{
lean_object* v___x_2031_; size_t v_sz_2032_; lean_object* v___y_2033_; uint8_t v___y_2034_; 
lean_dec(v___y_2029_);
v___x_2031_ = lean_box(0);
v_sz_2032_ = lean_array_size(v_snd_2025_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_TryThis_addExactSuggestions_spec__2(v_snd_2025_, v_sz_2032_, v___x_2017_, v___x_2031_, v_a_2007_, v_a_2008_, v_a_2009_, v_a_2010_, v_a_2011_, v_a_2012_, v_a_2013_, v_a_2014_);
v___y_2033_ = _res.v0;
v___y_2034_ = _res.v1;
}
lean_dec(v_snd_2025_);
if (v___y_2034_ == 0)
{
uint8_t v_tag_2035_; 
lean_dec(v___y_2033_);
v_tag_2035_ = 0;
struct lean_results_1 _res = {v___x_2031_, v_tag_2035_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2033_, v___y_2034_};
return _res;
}
}
else
{
lean_dec(v_snd_2025_);
struct lean_results_1 _res = {v___y_2029_, v___y_2030_};
return _res;
}
}
else
{
uint8_t v_tag_2036_; 
lean_dec(v_codeActionPrefix_x3f_2004_);
lean_dec(v_origSpan_x3f_2002_);
lean_dec(v_ref_2000_);
v_tag_2036_ = 1;
struct lean_results_1 _res = {v___y_2022_, v_tag_2036_};
return _res;
}
}
else
{
uint8_t v_tag_2037_; 
lean_dec(v_codeActionPrefix_x3f_2004_);
lean_dec(v_origSpan_x3f_2002_);
lean_dec(v_ref_2000_);
v_tag_2037_ = 1;
struct lean_results_1 _res = {v___y_2018_, v_tag_2037_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_TryThis_addExactSuggestions___boxed(lean_object* v_ref_2038_, lean_object* v_es_2039_, lean_object* v_origSpan_x3f_2040_, lean_object* v_addSubgoalsMsg_2041_, lean_object* v_codeActionPrefix_x3f_2042_, lean_object* v_checkState_x3f_2043_, lean_object* v_tacticErrorAsInfo_2044_, lean_object* v_a_2045_, lean_object* v_a_2046_, lean_object* v_a_2047_, lean_object* v_a_2048_, lean_object* v_a_2049_, lean_object* v_a_2050_, lean_object* v_a_2051_, lean_object* v_a_2052_, lean_object* v_a_2053_){
_start:
{
uint8_t v_addSubgoalsMsg_boxed_2054_; uint8_t v_tacticErrorAsInfo_boxed_2055_; lean_object* v_res_2056_; 
v_addSubgoalsMsg_boxed_2054_ = lean_unbox(v_addSubgoalsMsg_2041_);
v_tacticErrorAsInfo_boxed_2055_ = lean_unbox(v_tacticErrorAsInfo_2044_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_addExactSuggestions(v_ref_2038_, v_es_2039_, v_origSpan_x3f_2040_, v_addSubgoalsMsg_boxed_2054_, v_codeActionPrefix_x3f_2042_, v_checkState_x3f_2043_, v_tacticErrorAsInfo_boxed_2055_, v_a_2045_, v_a_2046_, v_a_2047_, v_a_2048_, v_a_2049_, v_a_2050_, v_a_2051_, v_a_2052_);
v_res_2056_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2056_, 0, _res.v0);
}
lean_dec(v_a_2052_);
lean_dec_ref(v_a_2051_);
lean_dec(v_a_2050_);
lean_dec_ref(v_a_2049_);
lean_dec(v_a_2048_);
lean_dec_ref(v_a_2047_);
lean_dec(v_a_2046_);
lean_dec_ref(v_a_2045_);
return v_res_2056_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_TryThis_addExactSuggestions_spec__1(uint8_t v_tacticErrorAsInfo_2057_, lean_object* v_as_2058_, size_t v_sz_2059_, size_t v_i_2060_, lean_object* v_b_2061_, lean_object* v___y_2062_, lean_object* v___y_2063_, lean_object* v___y_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_, lean_object* v___y_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_TryThis_addExactSuggestions_spec__1___redArg(v_tacticErrorAsInfo_2057_, v_as_2058_, v_sz_2059_, v_i_2060_, v_b_2061_, v___y_2066_, v___y_2067_, v___y_2068_, v___y_2069_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_TryThis_addExactSuggestions_spec__1___boxed(lean_object* v_tacticErrorAsInfo_2073_, lean_object* v_as_2074_, lean_object* v_sz_2075_, lean_object* v_i_2076_, lean_object* v_b_2077_, lean_object* v___y_2078_, lean_object* v___y_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_, lean_object* v___y_2084_, lean_object* v___y_2085_, lean_object* v___y_2086_){
_start:
{
uint8_t v_tacticErrorAsInfo_boxed_2087_; size_t v_sz_boxed_2088_; size_t v_i_boxed_2089_; lean_object* v_res_2090_; 
v_tacticErrorAsInfo_boxed_2087_ = lean_unbox(v_tacticErrorAsInfo_2073_);
v_sz_boxed_2088_ = lean_unbox_usize(v_sz_2075_);
lean_dec(v_sz_2075_);
v_i_boxed_2089_ = lean_unbox_usize(v_i_2076_);
lean_dec(v_i_2076_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_TryThis_addExactSuggestions_spec__1(v_tacticErrorAsInfo_boxed_2087_, v_as_2074_, v_sz_boxed_2088_, v_i_boxed_2089_, v_b_2077_, v___y_2078_, v___y_2079_, v___y_2080_, v___y_2081_, v___y_2082_, v___y_2083_, v___y_2084_, v___y_2085_);
v_res_2090_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2090_, 0, _res.v0);
}
lean_dec(v___y_2085_);
lean_dec_ref(v___y_2084_);
lean_dec(v___y_2083_);
lean_dec_ref(v___y_2082_);
lean_dec(v___y_2081_);
lean_dec_ref(v___y_2080_);
lean_dec(v___y_2079_);
lean_dec_ref(v___y_2078_);
lean_dec_ref(v_as_2074_);
return v_res_2090_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addTermSuggestion(lean_object* v_ref_2091_, lean_object* v_e_2092_, lean_object* v_origSpan_x3f_2093_, lean_object* v_header_2094_, lean_object* v_codeActionPrefix_x3f_2095_, lean_object* v_a_2096_, lean_object* v_a_2097_, lean_object* v_a_2098_, lean_object* v_a_2099_){
_start:
{
lean_object* v___y_2101_; uint8_t v___y_2102_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_delabToRefinableSuggestion(v_e_2092_, v_a_2096_, v_a_2097_, v_a_2098_, v_a_2099_);
v___y_2101_ = _res.v0;
v___y_2102_ = _res.v1;
}
if (v___y_2102_ == 0)
{
uint8_t v___x_2103_; lean_object* v___x_2104_; 
v___x_2103_ = 4;
v___x_2104_ = l_Lean_MessageData_nil;
return l_Lean_Meta_Tactic_TryThis_addSuggestion(v_ref_2091_, v___y_2101_, v_origSpan_x3f_2093_, v_header_2094_, v_codeActionPrefix_x3f_2095_, v___x_2103_, v___x_2104_, v_a_2098_, v_a_2099_);
}
else
{
uint8_t v_tag_2107_; 
lean_dec(v_codeActionPrefix_x3f_2095_);
lean_dec_ref(v_header_2094_);
lean_dec(v_origSpan_x3f_2093_);
lean_dec(v_ref_2091_);
v_tag_2107_ = 1;
struct lean_results_1 _res = {v___y_2101_, v_tag_2107_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_TryThis_addTermSuggestion___boxed(lean_object* v_ref_2108_, lean_object* v_e_2109_, lean_object* v_origSpan_x3f_2110_, lean_object* v_header_2111_, lean_object* v_codeActionPrefix_x3f_2112_, lean_object* v_a_2113_, lean_object* v_a_2114_, lean_object* v_a_2115_, lean_object* v_a_2116_, lean_object* v_a_2117_){
_start:
{
lean_object* v_res_2118_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_addTermSuggestion(v_ref_2108_, v_e_2109_, v_origSpan_x3f_2110_, v_header_2111_, v_codeActionPrefix_x3f_2112_, v_a_2113_, v_a_2114_, v_a_2115_, v_a_2116_);
v_res_2118_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2118_, 0, _res.v0);
}
lean_dec(v_a_2116_);
lean_dec_ref(v_a_2115_);
lean_dec(v_a_2114_);
lean_dec_ref(v_a_2113_);
return v_res_2118_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addTermSuggestions_spec__0(size_t v_sz_2119_, size_t v_i_2120_, lean_object* v_bs_2121_, lean_object* v___y_2122_, lean_object* v___y_2123_, lean_object* v___y_2124_, lean_object* v___y_2125_){
_start:
{
uint8_t v___x_2127_; 
v___x_2127_ = lean_usize_dec_lt(v_i_2120_, v_sz_2119_);
if (v___x_2127_ == 0)
{
uint8_t v_tag_2128_; 
v_tag_2128_ = 0;
struct lean_results_1 _res = {v_bs_2121_, v_tag_2128_};
return _res;
}
else
{
lean_object* v_v_2129_; lean_object* v___x_2130_; lean_object* v_bs_x27_2131_; lean_object* v___y_2132_; uint8_t v___y_2133_; 
v_v_2129_ = lean_array_uget(v_bs_2121_, v_i_2120_);
v___x_2130_ = lean_unsigned_to_nat(0u);
v_bs_x27_2131_ = lean_array_uset(v_bs_2121_, v_i_2120_, v___x_2130_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_delabToRefinableSuggestion(v_v_2129_, v___y_2122_, v___y_2123_, v___y_2124_, v___y_2125_);
v___y_2132_ = _res.v0;
v___y_2133_ = _res.v1;
}
if (v___y_2133_ == 0)
{
size_t v___x_2134_; size_t v___x_2135_; lean_object* v___x_2136_; 
v___x_2134_ = ((size_t)1ULL);
v___x_2135_ = lean_usize_add(v_i_2120_, v___x_2134_);
v___x_2136_ = lean_array_uset(v_bs_x27_2131_, v_i_2120_, v___y_2132_);
v_i_2120_ = v___x_2135_;
v_bs_2121_ = v___x_2136_;
goto _start;
}
else
{
uint8_t v_tag_2139_; 
lean_dec_ref(v_bs_x27_2131_);
v_tag_2139_ = 1;
struct lean_results_1 _res = {v___y_2132_, v_tag_2139_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addTermSuggestions_spec__0___boxed(lean_object* v_sz_2140_, lean_object* v_i_2141_, lean_object* v_bs_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_){
_start:
{
size_t v_sz_boxed_2148_; size_t v_i_boxed_2149_; lean_object* v_res_2150_; 
v_sz_boxed_2148_ = lean_unbox_usize(v_sz_2140_);
lean_dec(v_sz_2140_);
v_i_boxed_2149_ = lean_unbox_usize(v_i_2141_);
lean_dec(v_i_2141_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addTermSuggestions_spec__0(v_sz_boxed_2148_, v_i_boxed_2149_, v_bs_2142_, v___y_2143_, v___y_2144_, v___y_2145_, v___y_2146_);
v_res_2150_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2150_, 0, _res.v0);
}
lean_dec(v___y_2146_);
lean_dec_ref(v___y_2145_);
lean_dec(v___y_2144_);
lean_dec_ref(v___y_2143_);
return v_res_2150_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addTermSuggestions(lean_object* v_ref_2151_, lean_object* v_es_2152_, lean_object* v_origSpan_x3f_2153_, lean_object* v_header_2154_, lean_object* v_codeActionPrefix_x3f_2155_, lean_object* v_a_2156_, lean_object* v_a_2157_, lean_object* v_a_2158_, lean_object* v_a_2159_){
_start:
{
size_t v_sz_2161_; size_t v___x_2162_; lean_object* v___y_2163_; uint8_t v___y_2164_; 
v_sz_2161_ = lean_array_size(v_es_2152_);
v___x_2162_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addTermSuggestions_spec__0(v_sz_2161_, v___x_2162_, v_es_2152_, v_a_2156_, v_a_2157_, v_a_2158_, v_a_2159_);
v___y_2163_ = _res.v0;
v___y_2164_ = _res.v1;
}
if (v___y_2164_ == 0)
{
uint8_t v___x_2165_; lean_object* v___x_2166_; 
v___x_2165_ = 4;
v___x_2166_ = l_Lean_MessageData_nil;
return l_Lean_Meta_Tactic_TryThis_addSuggestions___redArg(v_ref_2151_, v___y_2163_, v_origSpan_x3f_2153_, v_header_2154_, v_codeActionPrefix_x3f_2155_, v___x_2165_, v___x_2166_, v_a_2158_, v_a_2159_);
}
else
{
uint8_t v_tag_2169_; 
lean_dec(v_codeActionPrefix_x3f_2155_);
lean_dec_ref(v_header_2154_);
lean_dec(v_origSpan_x3f_2153_);
lean_dec(v_ref_2151_);
v_tag_2169_ = 1;
struct lean_results_1 _res = {v___y_2163_, v_tag_2169_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_TryThis_addTermSuggestions___boxed(lean_object* v_ref_2170_, lean_object* v_es_2171_, lean_object* v_origSpan_x3f_2172_, lean_object* v_header_2173_, lean_object* v_codeActionPrefix_x3f_2174_, lean_object* v_a_2175_, lean_object* v_a_2176_, lean_object* v_a_2177_, lean_object* v_a_2178_, lean_object* v_a_2179_){
_start:
{
lean_object* v_res_2180_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_addTermSuggestions(v_ref_2170_, v_es_2171_, v_origSpan_x3f_2172_, v_header_2173_, v_codeActionPrefix_x3f_2174_, v_a_2175_, v_a_2176_, v_a_2177_, v_a_2178_);
v_res_2180_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2180_, 0, _res.v0);
}
lean_dec(v_a_2178_);
lean_dec_ref(v_a_2177_);
lean_dec(v_a_2176_);
lean_dec_ref(v_a_2175_);
return v_res_2180_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__6(void){
_start:
{
lean_object* v___x_2195_; 
v___x_2195_ = l_Array_mkArray0___redArg();
return v___x_2195_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__15(void){
_start:
{
lean_object* v___x_2216_; lean_object* v___x_2217_; 
v___x_2216_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__14));
v___x_2217_ = l_Lean_stringToMessageData(v___x_2216_);
return v___x_2217_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__17(void){
_start:
{
lean_object* v___x_2219_; lean_object* v___x_2220_; 
v___x_2219_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__16));
v___x_2220_ = l_Lean_stringToMessageData(v___x_2219_);
return v___x_2220_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__22(void){
_start:
{
lean_object* v___x_2229_; lean_object* v___x_2230_; 
v___x_2229_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__21));
v___x_2230_ = l_Lean_stringToMessageData(v___x_2229_);
return v___x_2230_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__30(void){
_start:
{
lean_object* v___x_2244_; lean_object* v___x_2245_; 
v___x_2244_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___closed__0));
v___x_2245_ = l_String_toRawSubstring_x27(v___x_2244_);
return v___x_2245_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__81(void){
_start:
{
lean_object* v___x_2383_; lean_object* v___x_2384_; 
v___x_2383_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__80));
v___x_2384_ = l_Lean_stringToMessageData(v___x_2383_);
return v___x_2384_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__83(void){
_start:
{
lean_object* v___x_2386_; lean_object* v___x_2387_; 
v___x_2386_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__82));
v___x_2387_ = l_Lean_stringToMessageData(v___x_2386_);
return v___x_2387_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__85(void){
_start:
{
lean_object* v___x_2389_; lean_object* v___x_2390_; 
v___x_2389_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__84));
v___x_2390_ = l_Lean_stringToMessageData(v___x_2389_);
return v___x_2390_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0(lean_object* v_e_2391_, lean_object* v_t_x3f_2392_, uint8_t v_a_2393_, lean_object* v_h_x3f_2394_, lean_object* v___y_2395_, lean_object* v___y_2396_, lean_object* v___y_2397_, lean_object* v___y_2398_){
_start:
{
lean_object* v_fst_2401_; lean_object* v_snd_2402_; lean_object* v___y_2407_; uint8_t v___y_2408_; 
lean_inc_ref(v_e_2391_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax(v_e_2391_, v___y_2395_, v___y_2396_, v___y_2397_, v___y_2398_);
v___y_2407_ = _res.v0;
v___y_2408_ = _res.v1;
}
if (v___y_2408_ == 0)
{
lean_object* v___y_2410_; 
if (lean_obj_tag(v_t_x3f_2392_) == 1)
{
lean_object* v_val_2438_; lean_object* v___y_2439_; uint8_t v___y_2440_; 
v_val_2438_ = lean_ctor_get(v_t_x3f_2392_, 0);
lean_inc_n(v_val_2438_, 2);
lean_dec_ref_known(v_t_x3f_2392_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax(v_val_2438_, v___y_2395_, v___y_2396_, v___y_2397_, v___y_2398_);
v___y_2439_ = _res.v0;
v___y_2440_ = _res.v1;
}
if (v___y_2440_ == 0)
{
lean_object* v___y_2442_; 
if (v_a_2393_ == 0)
{
if (!lean_is_scalar(v_h_x3f_2394_))
{
lean_object* v_val_2480_; 
v_val_2480_ = lean_ctor_get(v_h_x3f_2394_, 0);
lean_inc(v_val_2480_);
lean_dec_ref_known(v_h_x3f_2394_, 1);
v___y_2442_ = v_val_2480_;
goto v___jp_2441_;
}
else
{
lean_object* v___x_2479_; 
v___x_2479_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__24));
v___y_2442_ = v___x_2479_;
goto v___jp_2441_;
}
}
else
{
if (!lean_is_scalar(v_h_x3f_2394_))
{
lean_object* v_val_2523_; lean_object* v_ref_2524_; uint8_t v___x_2525_; lean_object* v___x_2526_; lean_object* v___x_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; lean_object* v___x_2533_; lean_object* v___x_2534_; lean_object* v___x_2535_; lean_object* v___x_2536_; lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; lean_object* v___x_2550_; lean_object* v___x_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___x_2559_; lean_object* v___x_2560_; 
v_val_2523_ = lean_ctor_get(v_h_x3f_2394_, 0);
lean_inc_n(v_val_2523_, 2);
lean_dec_ref_known(v_h_x3f_2394_, 1);
v_ref_2524_ = lean_ctor_get(v___y_2397_, 2);
v___x_2525_ = 0;
v___x_2526_ = l_Lean_SourceInfo_fromRef(v_ref_2524_, v___x_2525_);
v___x_2527_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__26));
v___x_2528_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__27));
lean_inc_n(v___x_2526_, 10);
v___x_2529_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2529_, 0, v___x_2526_);
lean_ctor_set(v___x_2529_, 1, v___x_2528_);
v___x_2530_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__5));
v___x_2531_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__9));
v___x_2532_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__6, &l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__6_once, _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__6);
v___x_2533_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2533_, 0, v___x_2526_);
lean_ctor_set(v___x_2533_, 1, v___x_2531_);
lean_ctor_set(v___x_2533_, 2, v___x_2532_);
lean_inc_ref(v___x_2533_);
v___x_2534_ = l_Lean_Syntax_node1(v___x_2526_, v___x_2530_, v___x_2533_);
v___x_2535_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__8));
v___x_2536_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__10));
v___x_2537_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__12));
v___x_2538_ = l_Lean_mkIdent(v_val_2523_);
v___x_2539_ = l_Lean_Syntax_node1(v___x_2526_, v___x_2537_, v___x_2538_);
v___x_2540_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__19));
v___x_2541_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__20));
v___x_2542_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2542_, 0, v___x_2526_);
lean_ctor_set(v___x_2542_, 1, v___x_2541_);
v___x_2543_ = l_Lean_Syntax_node2(v___x_2526_, v___x_2540_, v___x_2542_, v___y_2439_);
v___x_2544_ = l_Lean_Syntax_node1(v___x_2526_, v___x_2531_, v___x_2543_);
v___x_2545_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__13));
v___x_2546_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2546_, 0, v___x_2526_);
lean_ctor_set(v___x_2546_, 1, v___x_2545_);
v___x_2547_ = l_Lean_Syntax_node5(v___x_2526_, v___x_2536_, v___x_2539_, v___x_2533_, v___x_2544_, v___x_2546_, v___y_2407_);
v___x_2548_ = l_Lean_Syntax_node1(v___x_2526_, v___x_2535_, v___x_2547_);
v___x_2549_ = l_Lean_Syntax_node3(v___x_2526_, v___x_2527_, v___x_2529_, v___x_2534_, v___x_2548_);
v___x_2550_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__83, &l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__83_once, _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__83);
v___x_2551_ = l_Lean_MessageData_ofName(v_val_2523_);
v___x_2552_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2552_, 0, v___x_2550_);
lean_ctor_set(v___x_2552_, 1, v___x_2551_);
v___x_2553_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__22, &l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__22_once, _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__22);
v___x_2554_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2554_, 0, v___x_2552_);
lean_ctor_set(v___x_2554_, 1, v___x_2553_);
v___x_2555_ = l_Lean_MessageData_ofExpr(v_val_2438_);
v___x_2556_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2556_, 0, v___x_2554_);
lean_ctor_set(v___x_2556_, 1, v___x_2555_);
v___x_2557_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__17, &l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__17_once, _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__17);
v___x_2558_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2558_, 0, v___x_2556_);
lean_ctor_set(v___x_2558_, 1, v___x_2557_);
v___x_2559_ = l_Lean_MessageData_ofExpr(v_e_2391_);
v___x_2560_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2560_, 0, v___x_2558_);
lean_ctor_set(v___x_2560_, 1, v___x_2559_);
v_fst_2401_ = v___x_2549_;
v_snd_2402_ = v___x_2560_;
goto v___jp_2400_;
}
else
{
lean_object* v_toCold_2481_; lean_object* v_ref_2482_; lean_object* v_quotContext_2483_; lean_object* v_currMacroScope_2484_; uint8_t v___x_2485_; lean_object* v___x_2486_; lean_object* v___x_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; lean_object* v___x_2491_; lean_object* v___x_2492_; lean_object* v___x_2493_; lean_object* v___x_2494_; lean_object* v___x_2495_; lean_object* v___x_2496_; lean_object* v___x_2497_; lean_object* v___x_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2503_; lean_object* v___x_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; lean_object* v___x_2516_; lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; lean_object* v___x_2522_; 
v_toCold_2481_ = lean_ctor_get(v___y_2397_, 0);
v_ref_2482_ = lean_ctor_get(v___y_2397_, 2);
v_quotContext_2483_ = lean_ctor_get(v_toCold_2481_, 8);
v_currMacroScope_2484_ = lean_ctor_get(v_toCold_2481_, 9);
v___x_2485_ = 0;
v___x_2486_ = l_Lean_SourceInfo_fromRef(v_ref_2482_, v___x_2485_);
v___x_2487_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__26));
v___x_2488_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__27));
lean_inc_n(v___x_2486_, 12);
v___x_2489_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2489_, 0, v___x_2486_);
lean_ctor_set(v___x_2489_, 1, v___x_2488_);
v___x_2490_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__5));
v___x_2491_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__9));
v___x_2492_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__6, &l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__6_once, _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__6);
v___x_2493_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2493_, 0, v___x_2486_);
lean_ctor_set(v___x_2493_, 1, v___x_2491_);
lean_ctor_set(v___x_2493_, 2, v___x_2492_);
lean_inc_ref(v___x_2493_);
v___x_2494_ = l_Lean_Syntax_node1(v___x_2486_, v___x_2490_, v___x_2493_);
v___x_2495_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__8));
v___x_2496_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__10));
v___x_2497_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__12));
v___x_2498_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__29));
v___x_2499_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__30, &l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__30_once, _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__30);
v___x_2500_ = lean_box(0);
lean_inc(v_currMacroScope_2484_);
lean_inc(v_quotContext_2483_);
v___x_2501_ = l_Lean_addMacroScope(v_quotContext_2483_, v___x_2500_, v_currMacroScope_2484_);
v___x_2502_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__79));
v___x_2503_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2503_, 0, v___x_2486_);
lean_ctor_set(v___x_2503_, 1, v___x_2499_);
lean_ctor_set(v___x_2503_, 2, v___x_2501_);
lean_ctor_set(v___x_2503_, 3, v___x_2502_);
v___x_2504_ = l_Lean_Syntax_node1(v___x_2486_, v___x_2498_, v___x_2503_);
v___x_2505_ = l_Lean_Syntax_node1(v___x_2486_, v___x_2497_, v___x_2504_);
v___x_2506_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__19));
v___x_2507_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__20));
v___x_2508_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2508_, 0, v___x_2486_);
lean_ctor_set(v___x_2508_, 1, v___x_2507_);
v___x_2509_ = l_Lean_Syntax_node2(v___x_2486_, v___x_2506_, v___x_2508_, v___y_2439_);
v___x_2510_ = l_Lean_Syntax_node1(v___x_2486_, v___x_2491_, v___x_2509_);
v___x_2511_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__13));
v___x_2512_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2512_, 0, v___x_2486_);
lean_ctor_set(v___x_2512_, 1, v___x_2511_);
v___x_2513_ = l_Lean_Syntax_node5(v___x_2486_, v___x_2496_, v___x_2505_, v___x_2493_, v___x_2510_, v___x_2512_, v___y_2407_);
v___x_2514_ = l_Lean_Syntax_node1(v___x_2486_, v___x_2495_, v___x_2513_);
v___x_2515_ = l_Lean_Syntax_node3(v___x_2486_, v___x_2487_, v___x_2489_, v___x_2494_, v___x_2514_);
v___x_2516_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__81, &l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__81_once, _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__81);
v___x_2517_ = l_Lean_MessageData_ofExpr(v_val_2438_);
v___x_2518_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2518_, 0, v___x_2516_);
lean_ctor_set(v___x_2518_, 1, v___x_2517_);
v___x_2519_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__17, &l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__17_once, _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__17);
v___x_2520_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2520_, 0, v___x_2518_);
lean_ctor_set(v___x_2520_, 1, v___x_2519_);
v___x_2521_ = l_Lean_MessageData_ofExpr(v_e_2391_);
v___x_2522_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2522_, 0, v___x_2520_);
lean_ctor_set(v___x_2522_, 1, v___x_2521_);
v_fst_2401_ = v___x_2515_;
v_snd_2402_ = v___x_2522_;
goto v___jp_2400_;
}
}
v___jp_2441_:
{
lean_object* v_ref_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; lean_object* v___x_2450_; lean_object* v___x_2451_; lean_object* v___x_2452_; lean_object* v___x_2453_; lean_object* v___x_2454_; lean_object* v___x_2455_; lean_object* v___x_2456_; lean_object* v___x_2457_; lean_object* v___x_2458_; lean_object* v___x_2459_; lean_object* v___x_2460_; lean_object* v___x_2461_; lean_object* v___x_2462_; lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; 
v_ref_2443_ = lean_ctor_get(v___y_2397_, 2);
v___x_2444_ = l_Lean_SourceInfo_fromRef(v_ref_2443_, v_a_2393_);
v___x_2445_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__1));
v___x_2446_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__2));
lean_inc_n(v___x_2444_, 10);
v___x_2447_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2447_, 0, v___x_2444_);
lean_ctor_set(v___x_2447_, 1, v___x_2446_);
v___x_2448_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__5));
v___x_2449_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__9));
v___x_2450_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__6, &l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__6_once, _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__6);
v___x_2451_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2451_, 0, v___x_2444_);
lean_ctor_set(v___x_2451_, 1, v___x_2449_);
lean_ctor_set(v___x_2451_, 2, v___x_2450_);
lean_inc_ref(v___x_2451_);
v___x_2452_ = l_Lean_Syntax_node1(v___x_2444_, v___x_2448_, v___x_2451_);
v___x_2453_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__8));
v___x_2454_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__10));
v___x_2455_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__12));
lean_inc(v___y_2442_);
v___x_2456_ = l_Lean_mkIdent(v___y_2442_);
v___x_2457_ = l_Lean_Syntax_node1(v___x_2444_, v___x_2455_, v___x_2456_);
v___x_2458_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__19));
v___x_2459_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__20));
v___x_2460_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2460_, 0, v___x_2444_);
lean_ctor_set(v___x_2460_, 1, v___x_2459_);
v___x_2461_ = l_Lean_Syntax_node2(v___x_2444_, v___x_2458_, v___x_2460_, v___y_2439_);
v___x_2462_ = l_Lean_Syntax_node1(v___x_2444_, v___x_2449_, v___x_2461_);
v___x_2463_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__13));
v___x_2464_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2464_, 0, v___x_2444_);
lean_ctor_set(v___x_2464_, 1, v___x_2463_);
v___x_2465_ = l_Lean_Syntax_node5(v___x_2444_, v___x_2454_, v___x_2457_, v___x_2451_, v___x_2462_, v___x_2464_, v___y_2407_);
v___x_2466_ = l_Lean_Syntax_node1(v___x_2444_, v___x_2453_, v___x_2465_);
v___x_2467_ = l_Lean_Syntax_node3(v___x_2444_, v___x_2445_, v___x_2447_, v___x_2452_, v___x_2466_);
v___x_2468_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__15, &l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__15_once, _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__15);
v___x_2469_ = l_Lean_MessageData_ofName(v___y_2442_);
v___x_2470_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2470_, 0, v___x_2468_);
lean_ctor_set(v___x_2470_, 1, v___x_2469_);
v___x_2471_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__22, &l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__22_once, _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__22);
v___x_2472_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2472_, 0, v___x_2470_);
lean_ctor_set(v___x_2472_, 1, v___x_2471_);
v___x_2473_ = l_Lean_MessageData_ofExpr(v_val_2438_);
v___x_2474_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2474_, 0, v___x_2472_);
lean_ctor_set(v___x_2474_, 1, v___x_2473_);
v___x_2475_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__17, &l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__17_once, _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__17);
v___x_2476_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2476_, 0, v___x_2474_);
lean_ctor_set(v___x_2476_, 1, v___x_2475_);
v___x_2477_ = l_Lean_MessageData_ofExpr(v_e_2391_);
v___x_2478_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2478_, 0, v___x_2476_);
lean_ctor_set(v___x_2478_, 1, v___x_2477_);
v_fst_2401_ = v___x_2467_;
v_snd_2402_ = v___x_2478_;
goto v___jp_2400_;
}
}
else
{
uint8_t v_tag_2561_; 
lean_dec(v_val_2438_);
lean_dec(v___y_2407_);
lean_dec_ref(v___y_2397_);
lean_dec(v_h_x3f_2394_);
lean_dec_ref(v_e_2391_);
v_tag_2561_ = 1;
struct lean_results_1 _res = {v___y_2439_, v_tag_2561_};
return _res;
}
}
else
{
lean_dec(v_t_x3f_2392_);
if (v_a_2393_ == 0)
{
if (!lean_is_scalar(v_h_x3f_2394_))
{
lean_object* v_val_2563_; 
v_val_2563_ = lean_ctor_get(v_h_x3f_2394_, 0);
lean_inc(v_val_2563_);
lean_dec_ref_known(v_h_x3f_2394_, 1);
v___y_2410_ = v_val_2563_;
goto v___jp_2409_;
}
else
{
lean_object* v___x_2562_; 
v___x_2562_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__24));
v___y_2410_ = v___x_2562_;
goto v___jp_2409_;
}
}
else
{
if (!lean_is_scalar(v_h_x3f_2394_))
{
lean_object* v_val_2597_; lean_object* v_ref_2598_; uint8_t v___x_2599_; lean_object* v___x_2600_; lean_object* v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; lean_object* v___x_2605_; lean_object* v___x_2606_; lean_object* v___x_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; 
v_val_2597_ = lean_ctor_get(v_h_x3f_2394_, 0);
lean_inc_n(v_val_2597_, 2);
lean_dec_ref_known(v_h_x3f_2394_, 1);
v_ref_2598_ = lean_ctor_get(v___y_2397_, 2);
v___x_2599_ = 0;
v___x_2600_ = l_Lean_SourceInfo_fromRef(v_ref_2598_, v___x_2599_);
v___x_2601_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__26));
v___x_2602_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__27));
lean_inc_n(v___x_2600_, 7);
v___x_2603_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2603_, 0, v___x_2600_);
lean_ctor_set(v___x_2603_, 1, v___x_2602_);
v___x_2604_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__5));
v___x_2605_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__9));
v___x_2606_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__6, &l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__6_once, _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__6);
v___x_2607_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2607_, 0, v___x_2600_);
lean_ctor_set(v___x_2607_, 1, v___x_2605_);
lean_ctor_set(v___x_2607_, 2, v___x_2606_);
lean_inc_ref_n(v___x_2607_, 2);
v___x_2608_ = l_Lean_Syntax_node1(v___x_2600_, v___x_2604_, v___x_2607_);
v___x_2609_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__8));
v___x_2610_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__10));
v___x_2611_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__12));
v___x_2612_ = l_Lean_mkIdent(v_val_2597_);
v___x_2613_ = l_Lean_Syntax_node1(v___x_2600_, v___x_2611_, v___x_2612_);
v___x_2614_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__13));
v___x_2615_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2615_, 0, v___x_2600_);
lean_ctor_set(v___x_2615_, 1, v___x_2614_);
v___x_2616_ = l_Lean_Syntax_node5(v___x_2600_, v___x_2610_, v___x_2613_, v___x_2607_, v___x_2607_, v___x_2615_, v___y_2407_);
v___x_2617_ = l_Lean_Syntax_node1(v___x_2600_, v___x_2609_, v___x_2616_);
v___x_2618_ = l_Lean_Syntax_node3(v___x_2600_, v___x_2601_, v___x_2603_, v___x_2608_, v___x_2617_);
v___x_2619_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__83, &l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__83_once, _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__83);
v___x_2620_ = l_Lean_MessageData_ofName(v_val_2597_);
v___x_2621_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2621_, 0, v___x_2619_);
lean_ctor_set(v___x_2621_, 1, v___x_2620_);
v___x_2622_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__17, &l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__17_once, _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__17);
v___x_2623_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2623_, 0, v___x_2621_);
lean_ctor_set(v___x_2623_, 1, v___x_2622_);
v___x_2624_ = l_Lean_MessageData_ofExpr(v_e_2391_);
v___x_2625_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2625_, 0, v___x_2623_);
lean_ctor_set(v___x_2625_, 1, v___x_2624_);
v_fst_2401_ = v___x_2618_;
v_snd_2402_ = v___x_2625_;
goto v___jp_2400_;
}
else
{
lean_object* v_toCold_2564_; lean_object* v_ref_2565_; lean_object* v_quotContext_2566_; lean_object* v_currMacroScope_2567_; uint8_t v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; lean_object* v___x_2572_; lean_object* v___x_2573_; lean_object* v___x_2574_; lean_object* v___x_2575_; lean_object* v___x_2576_; lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v___x_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; lean_object* v___x_2583_; lean_object* v___x_2584_; lean_object* v___x_2585_; lean_object* v___x_2586_; lean_object* v___x_2587_; lean_object* v___x_2588_; lean_object* v___x_2589_; lean_object* v___x_2590_; lean_object* v___x_2591_; lean_object* v___x_2592_; lean_object* v___x_2593_; lean_object* v___x_2594_; lean_object* v___x_2595_; lean_object* v___x_2596_; 
v_toCold_2564_ = lean_ctor_get(v___y_2397_, 0);
v_ref_2565_ = lean_ctor_get(v___y_2397_, 2);
v_quotContext_2566_ = lean_ctor_get(v_toCold_2564_, 8);
v_currMacroScope_2567_ = lean_ctor_get(v_toCold_2564_, 9);
v___x_2568_ = 0;
v___x_2569_ = l_Lean_SourceInfo_fromRef(v_ref_2565_, v___x_2568_);
v___x_2570_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__26));
v___x_2571_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__27));
lean_inc_n(v___x_2569_, 9);
v___x_2572_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2572_, 0, v___x_2569_);
lean_ctor_set(v___x_2572_, 1, v___x_2571_);
v___x_2573_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__5));
v___x_2574_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__9));
v___x_2575_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__6, &l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__6_once, _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__6);
v___x_2576_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2576_, 0, v___x_2569_);
lean_ctor_set(v___x_2576_, 1, v___x_2574_);
lean_ctor_set(v___x_2576_, 2, v___x_2575_);
lean_inc_ref_n(v___x_2576_, 2);
v___x_2577_ = l_Lean_Syntax_node1(v___x_2569_, v___x_2573_, v___x_2576_);
v___x_2578_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__8));
v___x_2579_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__10));
v___x_2580_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__12));
v___x_2581_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__29));
v___x_2582_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__30, &l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__30_once, _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__30);
v___x_2583_ = lean_box(0);
lean_inc(v_currMacroScope_2567_);
lean_inc(v_quotContext_2566_);
v___x_2584_ = l_Lean_addMacroScope(v_quotContext_2566_, v___x_2583_, v_currMacroScope_2567_);
v___x_2585_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__79));
v___x_2586_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2586_, 0, v___x_2569_);
lean_ctor_set(v___x_2586_, 1, v___x_2582_);
lean_ctor_set(v___x_2586_, 2, v___x_2584_);
lean_ctor_set(v___x_2586_, 3, v___x_2585_);
v___x_2587_ = l_Lean_Syntax_node1(v___x_2569_, v___x_2581_, v___x_2586_);
v___x_2588_ = l_Lean_Syntax_node1(v___x_2569_, v___x_2580_, v___x_2587_);
v___x_2589_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__13));
v___x_2590_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2590_, 0, v___x_2569_);
lean_ctor_set(v___x_2590_, 1, v___x_2589_);
v___x_2591_ = l_Lean_Syntax_node5(v___x_2569_, v___x_2579_, v___x_2588_, v___x_2576_, v___x_2576_, v___x_2590_, v___y_2407_);
v___x_2592_ = l_Lean_Syntax_node1(v___x_2569_, v___x_2578_, v___x_2591_);
v___x_2593_ = l_Lean_Syntax_node3(v___x_2569_, v___x_2570_, v___x_2572_, v___x_2577_, v___x_2592_);
v___x_2594_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__85, &l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__85_once, _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__85);
v___x_2595_ = l_Lean_MessageData_ofExpr(v_e_2391_);
v___x_2596_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2596_, 0, v___x_2594_);
lean_ctor_set(v___x_2596_, 1, v___x_2595_);
v_fst_2401_ = v___x_2593_;
v_snd_2402_ = v___x_2596_;
goto v___jp_2400_;
}
}
}
v___jp_2409_:
{
lean_object* v_ref_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; lean_object* v___x_2419_; lean_object* v___x_2420_; lean_object* v___x_2421_; lean_object* v___x_2422_; lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; lean_object* v___x_2426_; lean_object* v___x_2427_; lean_object* v___x_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; lean_object* v___x_2431_; lean_object* v___x_2432_; lean_object* v___x_2433_; lean_object* v___x_2434_; lean_object* v___x_2435_; lean_object* v___x_2436_; lean_object* v___x_2437_; 
v_ref_2411_ = lean_ctor_get(v___y_2397_, 2);
v___x_2412_ = l_Lean_SourceInfo_fromRef(v_ref_2411_, v_a_2393_);
v___x_2413_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__1));
v___x_2414_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__2));
lean_inc_n(v___x_2412_, 7);
v___x_2415_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2415_, 0, v___x_2412_);
lean_ctor_set(v___x_2415_, 1, v___x_2414_);
v___x_2416_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__5));
v___x_2417_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__9));
v___x_2418_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__6, &l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__6_once, _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__6);
v___x_2419_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2419_, 0, v___x_2412_);
lean_ctor_set(v___x_2419_, 1, v___x_2417_);
lean_ctor_set(v___x_2419_, 2, v___x_2418_);
lean_inc_ref_n(v___x_2419_, 2);
v___x_2420_ = l_Lean_Syntax_node1(v___x_2412_, v___x_2416_, v___x_2419_);
v___x_2421_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__8));
v___x_2422_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__10));
v___x_2423_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__12));
lean_inc(v___y_2410_);
v___x_2424_ = l_Lean_mkIdent(v___y_2410_);
v___x_2425_ = l_Lean_Syntax_node1(v___x_2412_, v___x_2423_, v___x_2424_);
v___x_2426_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__13));
v___x_2427_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2427_, 0, v___x_2412_);
lean_ctor_set(v___x_2427_, 1, v___x_2426_);
v___x_2428_ = l_Lean_Syntax_node5(v___x_2412_, v___x_2422_, v___x_2425_, v___x_2419_, v___x_2419_, v___x_2427_, v___y_2407_);
v___x_2429_ = l_Lean_Syntax_node1(v___x_2412_, v___x_2421_, v___x_2428_);
v___x_2430_ = l_Lean_Syntax_node3(v___x_2412_, v___x_2413_, v___x_2415_, v___x_2420_, v___x_2429_);
v___x_2431_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__15, &l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__15_once, _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__15);
v___x_2432_ = l_Lean_MessageData_ofName(v___y_2410_);
v___x_2433_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2433_, 0, v___x_2431_);
lean_ctor_set(v___x_2433_, 1, v___x_2432_);
v___x_2434_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__17, &l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__17_once, _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__17);
v___x_2435_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2435_, 0, v___x_2433_);
lean_ctor_set(v___x_2435_, 1, v___x_2434_);
v___x_2436_ = l_Lean_MessageData_ofExpr(v_e_2391_);
v___x_2437_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2437_, 0, v___x_2435_);
lean_ctor_set(v___x_2437_, 1, v___x_2436_);
v_fst_2401_ = v___x_2430_;
v_snd_2402_ = v___x_2437_;
goto v___jp_2400_;
}
}
else
{
uint8_t v_tag_2626_; 
lean_dec_ref(v___y_2397_);
lean_dec(v_h_x3f_2394_);
lean_dec(v_t_x3f_2392_);
lean_dec_ref(v_e_2391_);
v_tag_2626_ = 1;
struct lean_results_1 _res = {v___y_2407_, v_tag_2626_};
return _res;
}
v___jp_2400_:
{
lean_object* v___y_2403_; uint8_t v___y_2404_; lean_object* v___x_2405_; uint8_t v_tag_2406_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSuggestion_spec__0(v_snd_2402_, v___y_2395_, v___y_2396_, v___y_2397_, v___y_2398_);
v___y_2403_ = _res.v0;
v___y_2404_ = _res.v1;
}
lean_dec_ref(v___y_2397_);
v___x_2405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2405_, 0, v_fst_2401_);
lean_ctor_set(v___x_2405_, 1, v___y_2403_);
v_tag_2406_ = 0;
struct lean_results_1 _res = {v___x_2405_, v_tag_2406_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___boxed(lean_object* v_e_2627_, lean_object* v_t_x3f_2628_, lean_object* v_a_2629_, lean_object* v_h_x3f_2630_, lean_object* v___y_2631_, lean_object* v___y_2632_, lean_object* v___y_2633_, lean_object* v___y_2634_, lean_object* v___y_2635_){
_start:
{
uint8_t v_a_14735__boxed_2636_; lean_object* v_res_2637_; 
v_a_14735__boxed_2636_ = lean_unbox(v_a_2629_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0(v_e_2627_, v_t_x3f_2628_, v_a_14735__boxed_2636_, v_h_x3f_2630_, v___y_2631_, v___y_2632_, v___y_2633_, v___y_2634_);
v_res_2637_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2637_, 0, _res.v0);
}
lean_dec(v___y_2634_);
lean_dec(v___y_2632_);
lean_dec_ref(v___y_2631_);
return v_res_2637_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addHaveSuggestion(lean_object* v_ref_2643_, lean_object* v_h_x3f_2644_, lean_object* v_t_x3f_2645_, lean_object* v_e_2646_, lean_object* v_origSpan_x3f_2647_, lean_object* v_checkState_x3f_2648_, lean_object* v_a_2649_, lean_object* v_a_2650_, lean_object* v_a_2651_, lean_object* v_a_2652_, lean_object* v_a_2653_, lean_object* v_a_2654_, lean_object* v_a_2655_, lean_object* v_a_2656_){
_start:
{
lean_object* v_tac_2659_; lean_object* v_msg_2660_; lean_object* v___y_2661_; lean_object* v___y_2662_; lean_object* v___x_2673_; 
lean_inc_ref(v_e_2646_);
v___x_2673_ = lean_infer_type(v_e_2646_, v_a_2653_, v_a_2654_, v_a_2655_, v_a_2656_);
if (lean_ptr_tag(v___x_2673_) == 0)
{
lean_object* v_a_2674_; lean_object* v___y_2675_; uint8_t v___y_2676_; 
v_a_2674_ = lean_ctor_get(v___x_2673_, 0);
lean_inc(v_a_2674_);
lean_dec_ref_known(v___x_2673_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_a_2674_, v_a_2653_, v_a_2654_, v_a_2655_, v_a_2656_);
v___y_2675_ = _res.v0;
v___y_2676_ = _res.v1;
}
if (v___y_2676_ == 0)
{
lean_object* v___f_2677_; lean_object* v___y_2678_; uint8_t v___y_2679_; 
v___f_2677_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___boxed), 9, 4);
lean_closure_set(v___f_2677_, 0, v_e_2646_);
lean_closure_set(v___f_2677_, 1, v_t_x3f_2645_);
lean_closure_set(v___f_2677_, 2, v___y_2675_);
lean_closure_set(v___f_2677_, 3, v_h_x3f_2644_);
{
struct lean_results_1 _res = l_Lean_Meta_withExposedNames___redArg(v___f_2677_, v_a_2653_, v_a_2654_, v_a_2655_, v_a_2656_);
v___y_2678_ = _res.v0;
v___y_2679_ = _res.v1;
}
if (v___y_2679_ == 0)
{
if (lean_obj_tag(v_checkState_x3f_2648_) == 1)
{
lean_object* v_fst_2680_; lean_object* v_snd_2681_; lean_object* v_val_2682_; lean_object* v___x_2683_; lean_object* v___y_2684_; uint8_t v___y_2685_; 
v_fst_2680_ = lean_ctor_get(v___y_2678_, 0);
lean_inc(v_fst_2680_);
v_snd_2681_ = lean_ctor_get(v___y_2678_, 1);
lean_inc_n(v_snd_2681_, 2);
lean_dec(v___y_2678_);
v_val_2682_ = lean_ctor_get(v_checkState_x3f_2648_, 0);
lean_inc(v_val_2682_);
lean_dec_ref_known(v_checkState_x3f_2648_, 1);
v___x_2683_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic(v_fst_2680_, v_snd_2681_, v_val_2682_, v___x_2683_, v_a_2649_, v_a_2650_, v_a_2651_, v_a_2652_, v_a_2653_, v_a_2654_, v_a_2655_, v_a_2656_);
v___y_2684_ = _res.v0;
v___y_2685_ = _res.v1;
}
if (v___y_2685_ == 0)
{
if (lean_obj_tag(v___y_2684_) == 1)
{
lean_object* v_val_2686_; lean_object* v_fst_2687_; lean_object* v_snd_2688_; 
lean_dec(v_snd_2681_);
v_val_2686_ = lean_ctor_get(v___y_2684_, 0);
lean_inc(v_val_2686_);
lean_dec_ref_known(v___y_2684_, 1);
v_fst_2687_ = lean_ctor_get(v_val_2686_, 0);
lean_inc(v_fst_2687_);
v_snd_2688_ = lean_ctor_get(v_val_2686_, 1);
lean_inc(v_snd_2688_);
lean_dec(v_val_2686_);
v_tac_2659_ = v_fst_2687_;
v_msg_2660_ = v_snd_2688_;
v___y_2661_ = v_a_2655_;
v___y_2662_ = v_a_2656_;
goto v___jp_2658_;
}
else
{
lean_object* v___x_2689_; lean_object* v___x_2690_; lean_object* v___y_2691_; uint8_t v___y_2692_; 
lean_dec(v___y_2684_);
lean_dec(v_origSpan_x3f_2647_);
lean_dec(v_ref_2643_);
v___x_2689_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___closed__2));
v___x_2690_ = l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg(v___x_2689_, v_snd_2681_);
{
struct lean_results_1 _res = l_Lean_logInfo___at___00Lean_Meta_Tactic_TryThis_addExactSuggestion_spec__0(v___x_2690_, v_a_2649_, v_a_2650_, v_a_2651_, v_a_2652_, v_a_2653_, v_a_2654_, v_a_2655_, v_a_2656_);
v___y_2691_ = _res.v0;
v___y_2692_ = _res.v1;
}
if (v___y_2692_ == 0)
{
lean_object* v___x_2693_; uint8_t v_tag_2694_; 
lean_dec(v___y_2691_);
v___x_2693_ = lean_box(0);
v_tag_2694_ = 0;
struct lean_results_1 _res = {v___x_2693_, v_tag_2694_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2691_, v___y_2692_};
return _res;
}
}
}
else
{
uint8_t v_tag_2695_; 
lean_dec(v_snd_2681_);
lean_dec(v_origSpan_x3f_2647_);
lean_dec(v_ref_2643_);
v_tag_2695_ = 1;
struct lean_results_1 _res = {v___y_2684_, v_tag_2695_};
return _res;
}
}
else
{
lean_object* v_fst_2696_; lean_object* v_snd_2697_; 
lean_dec(v_checkState_x3f_2648_);
v_fst_2696_ = lean_ctor_get(v___y_2678_, 0);
lean_inc(v_fst_2696_);
v_snd_2697_ = lean_ctor_get(v___y_2678_, 1);
lean_inc(v_snd_2697_);
lean_dec(v___y_2678_);
v_tac_2659_ = v_fst_2696_;
v_msg_2660_ = v_snd_2697_;
v___y_2661_ = v_a_2655_;
v___y_2662_ = v_a_2656_;
goto v___jp_2658_;
}
}
else
{
uint8_t v_tag_2698_; 
lean_dec(v_checkState_x3f_2648_);
lean_dec(v_origSpan_x3f_2647_);
lean_dec(v_ref_2643_);
v_tag_2698_ = 1;
struct lean_results_1 _res = {v___y_2678_, v_tag_2698_};
return _res;
}
}
else
{
uint8_t v_tag_2699_; 
lean_dec(v_checkState_x3f_2648_);
lean_dec(v_origSpan_x3f_2647_);
lean_dec_ref(v_e_2646_);
lean_dec(v_t_x3f_2645_);
lean_dec(v_h_x3f_2644_);
lean_dec(v_ref_2643_);
v_tag_2699_ = 1;
struct lean_results_1 _res = {v___y_2675_, v_tag_2699_};
return _res;
}
}
else
{
lean_object* v_a_2700_; uint8_t v_tag_2701_; 
lean_dec(v_checkState_x3f_2648_);
lean_dec(v_origSpan_x3f_2647_);
lean_dec_ref(v_e_2646_);
lean_dec(v_t_x3f_2645_);
lean_dec(v_h_x3f_2644_);
lean_dec(v_ref_2643_);
v_a_2700_ = lean_ctor_get(v___x_2673_, 0);
lean_inc(v_a_2700_);
lean_dec_ref_known(v___x_2673_, 1);
v_tag_2701_ = 1;
struct lean_results_1 _res = {v_a_2700_, v_tag_2701_};
return _res;
}
v___jp_2658_:
{
lean_object* v___x_2663_; lean_object* v___x_2664_; lean_object* v___x_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; uint8_t v___x_2669_; lean_object* v___x_2670_; 
v___x_2663_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__3));
v___x_2664_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2664_, 0, v___x_2663_);
lean_ctor_set(v___x_2664_, 1, v_tac_2659_);
v___x_2665_ = lean_box(0);
v___x_2666_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2666_, 0, v_msg_2660_);
v___x_2667_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2667_, 0, v___x_2664_);
lean_ctor_set(v___x_2667_, 1, v___x_2665_);
lean_ctor_set(v___x_2667_, 2, v___x_2665_);
lean_ctor_set(v___x_2667_, 3, v___x_2665_);
lean_ctor_set(v___x_2667_, 4, v___x_2666_);
lean_ctor_set(v___x_2667_, 5, v___x_2665_);
v___x_2668_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addExactSuggestion___closed__0));
v___x_2669_ = 4;
v___x_2670_ = l_Lean_MessageData_nil;
return l_Lean_Meta_Tactic_TryThis_addSuggestion(v_ref_2643_, v___x_2667_, v_origSpan_x3f_2647_, v___x_2668_, v___x_2665_, v___x_2669_, v___x_2670_, v___y_2661_, v___y_2662_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___boxed(lean_object* v_ref_2702_, lean_object* v_h_x3f_2703_, lean_object* v_t_x3f_2704_, lean_object* v_e_2705_, lean_object* v_origSpan_x3f_2706_, lean_object* v_checkState_x3f_2707_, lean_object* v_a_2708_, lean_object* v_a_2709_, lean_object* v_a_2710_, lean_object* v_a_2711_, lean_object* v_a_2712_, lean_object* v_a_2713_, lean_object* v_a_2714_, lean_object* v_a_2715_, lean_object* v_a_2716_){
_start:
{
lean_object* v_res_2717_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_addHaveSuggestion(v_ref_2702_, v_h_x3f_2703_, v_t_x3f_2704_, v_e_2705_, v_origSpan_x3f_2706_, v_checkState_x3f_2707_, v_a_2708_, v_a_2709_, v_a_2710_, v_a_2711_, v_a_2712_, v_a_2713_, v_a_2714_, v_a_2715_);
v_res_2717_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2717_, 0, _res.v0);
}
lean_dec(v_a_2715_);
lean_dec_ref(v_a_2714_);
lean_dec(v_a_2713_);
lean_dec_ref(v_a_2712_);
lean_dec(v_a_2711_);
lean_dec_ref(v_a_2710_);
lean_dec(v_a_2709_);
lean_dec_ref(v_a_2708_);
return v_res_2717_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__1(lean_object* v_a_2719_, lean_object* v_a_2720_){
_start:
{
if (!lean_is_scalar(v_a_2719_))
{
lean_object* v_head_2722_; lean_object* v_tail_2723_; lean_object* v___x_2725_; uint8_t v_isShared_2726_; uint8_t v_isSharedCheck_2755_; 
v_head_2722_ = lean_ctor_get(v_a_2719_, 0);
v_tail_2723_ = lean_ctor_get(v_a_2719_, 1);
v_isSharedCheck_2755_ = !lean_is_exclusive(v_a_2719_);
if (v_isSharedCheck_2755_ == 0)
{
v___x_2725_ = v_a_2719_;
v_isShared_2726_ = v_isSharedCheck_2755_;
goto v_resetjp_2724_;
}
else
{
lean_inc(v_tail_2723_);
lean_inc(v_head_2722_);
lean_dec(v_a_2719_);
v___x_2725_ = lean_box(0);
v_isShared_2726_ = v_isSharedCheck_2755_;
goto v_resetjp_2724_;
}
v_resetjp_2724_:
{
lean_object* v___y_2728_; lean_object* v_fst_2733_; lean_object* v_snd_2734_; lean_object* v___x_2736_; uint8_t v_isShared_2737_; uint8_t v_isSharedCheck_2754_; 
v_fst_2733_ = lean_ctor_get(v_head_2722_, 0);
v_snd_2734_ = lean_ctor_get(v_head_2722_, 1);
v_isSharedCheck_2754_ = !lean_is_exclusive(v_head_2722_);
if (v_isSharedCheck_2754_ == 0)
{
v___x_2736_ = v_head_2722_;
v_isShared_2737_ = v_isSharedCheck_2754_;
goto v_resetjp_2735_;
}
else
{
lean_inc(v_snd_2734_);
lean_inc(v_fst_2733_);
lean_dec(v_head_2722_);
v___x_2736_ = lean_box(0);
v_isShared_2737_ = v_isSharedCheck_2754_;
goto v_resetjp_2735_;
}
v___jp_2727_:
{
lean_object* v___x_2730_; 
if (v_isShared_2726_ == 0)
{
lean_ctor_set(v___x_2725_, 1, v_a_2720_);
lean_ctor_set(v___x_2725_, 0, v___y_2728_);
v___x_2730_ = v___x_2725_;
goto v_reusejp_2729_;
}
else
{
lean_object* v_reuseFailAlloc_2732_; 
v_reuseFailAlloc_2732_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2732_, 0, v___y_2728_);
lean_ctor_set(v_reuseFailAlloc_2732_, 1, v_a_2720_);
v___x_2730_ = v_reuseFailAlloc_2732_;
goto v_reusejp_2729_;
}
v_reusejp_2729_:
{
v_a_2719_ = v_tail_2723_;
v_a_2720_ = v___x_2730_;
goto _start;
}
}
v_resetjp_2735_:
{
lean_object* v___y_2739_; uint8_t v___x_2751_; 
v___x_2751_ = lean_unbox(v_snd_2734_);
lean_dec(v_snd_2734_);
if (v___x_2751_ == 0)
{
lean_object* v___x_2752_; 
v___x_2752_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___closed__0));
v___y_2739_ = v___x_2752_;
goto v___jp_2738_;
}
else
{
lean_object* v___x_2753_; 
v___x_2753_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__1___closed__0));
v___y_2739_ = v___x_2753_;
goto v___jp_2738_;
}
v___jp_2738_:
{
lean_object* v___x_2740_; lean_object* v___x_2741_; uint8_t v___x_2742_; 
lean_inc_ref(v___y_2739_);
v___x_2740_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2740_, 0, v___y_2739_);
v___x_2741_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2741_, 0, v___x_2740_);
v___x_2742_ = l_Lean_Expr_isConst(v_fst_2733_);
if (v___x_2742_ == 0)
{
lean_object* v___x_2743_; lean_object* v___x_2745_; 
v___x_2743_ = l_Lean_MessageData_ofExpr(v_fst_2733_);
if (v_isShared_2737_ == 0)
{
lean_ctor_set_tag(v___x_2736_, 8);
lean_ctor_set(v___x_2736_, 1, v___x_2743_);
lean_ctor_set(v___x_2736_, 0, v___x_2741_);
v___x_2745_ = v___x_2736_;
goto v_reusejp_2744_;
}
else
{
lean_object* v_reuseFailAlloc_2746_; 
v_reuseFailAlloc_2746_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2746_, 0, v___x_2741_);
lean_ctor_set(v_reuseFailAlloc_2746_, 1, v___x_2743_);
v___x_2745_ = v_reuseFailAlloc_2746_;
goto v_reusejp_2744_;
}
v_reusejp_2744_:
{
v___y_2728_ = v___x_2745_;
goto v___jp_2727_;
}
}
else
{
lean_object* v___x_2747_; lean_object* v___x_2749_; 
v___x_2747_ = l_Lean_MessageData_ofConst(v_fst_2733_);
if (v_isShared_2737_ == 0)
{
lean_ctor_set_tag(v___x_2736_, 8);
lean_ctor_set(v___x_2736_, 1, v___x_2747_);
lean_ctor_set(v___x_2736_, 0, v___x_2741_);
v___x_2749_ = v___x_2736_;
goto v_reusejp_2748_;
}
else
{
lean_object* v_reuseFailAlloc_2750_; 
v_reuseFailAlloc_2750_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2750_, 0, v___x_2741_);
lean_ctor_set(v_reuseFailAlloc_2750_, 1, v___x_2747_);
v___x_2749_ = v_reuseFailAlloc_2750_;
goto v_reusejp_2748_;
}
v_reusejp_2748_:
{
v___y_2728_ = v___x_2749_;
goto v___jp_2727_;
}
}
}
}
}
}
else
{
lean_object* v___x_2721_; 
v___x_2721_ = l_List_reverse___redArg(v_a_2720_);
return v___x_2721_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__0(size_t v_sz_2763_, size_t v_i_2764_, lean_object* v_bs_2765_, lean_object* v___y_2766_, lean_object* v___y_2767_, lean_object* v___y_2768_, lean_object* v___y_2769_){
_start:
{
uint8_t v___x_2771_; 
v___x_2771_ = lean_usize_dec_lt(v_i_2764_, v_sz_2763_);
if (v___x_2771_ == 0)
{
uint8_t v_tag_2772_; 
v_tag_2772_ = 0;
struct lean_results_1 _res = {v_bs_2765_, v_tag_2772_};
return _res;
}
else
{
lean_object* v_v_2773_; lean_object* v_fst_2774_; lean_object* v_snd_2775_; lean_object* v___x_2777_; uint8_t v_isShared_2778_; uint8_t v_isSharedCheck_2811_; 
v_v_2773_ = lean_array_uget(v_bs_2765_, v_i_2764_);
v_fst_2774_ = lean_ctor_get(v_v_2773_, 0);
v_snd_2775_ = lean_ctor_get(v_v_2773_, 1);
v_isSharedCheck_2811_ = !lean_is_exclusive(v_v_2773_);
if (v_isSharedCheck_2811_ == 0)
{
v___x_2777_ = v_v_2773_;
v_isShared_2778_ = v_isSharedCheck_2811_;
goto v_resetjp_2776_;
}
else
{
lean_inc(v_snd_2775_);
lean_inc(v_fst_2774_);
lean_dec(v_v_2773_);
v___x_2777_ = lean_box(0);
v_isShared_2778_ = v_isSharedCheck_2811_;
goto v_resetjp_2776_;
}
v_resetjp_2776_:
{
lean_object* v___x_2779_; lean_object* v_bs_x27_2780_; lean_object* v_a_2782_; lean_object* v___y_2788_; uint8_t v___y_2789_; 
v___x_2779_ = lean_unsigned_to_nat(0u);
v_bs_x27_2780_ = lean_array_uset(v_bs_2765_, v_i_2764_, v___x_2779_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_delabToRefinableSyntax(v_fst_2774_, v___y_2766_, v___y_2767_, v___y_2768_, v___y_2769_);
v___y_2788_ = _res.v0;
v___y_2789_ = _res.v1;
}
if (v___y_2789_ == 0)
{
uint8_t v___x_2790_; 
v___x_2790_ = lean_unbox(v_snd_2775_);
if (v___x_2790_ == 0)
{
lean_object* v_ref_2791_; uint8_t v___x_2792_; lean_object* v___x_2793_; lean_object* v___x_2794_; lean_object* v___x_2795_; lean_object* v___x_2796_; lean_object* v___x_2797_; lean_object* v___x_2798_; 
lean_del_object(v___x_2777_);
v_ref_2791_ = lean_ctor_get(v___y_2768_, 2);
v___x_2792_ = lean_unbox(v_snd_2775_);
lean_dec(v_snd_2775_);
v___x_2793_ = l_Lean_SourceInfo_fromRef(v_ref_2791_, v___x_2792_);
v___x_2794_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__0___closed__1));
v___x_2795_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__9));
v___x_2796_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__6, &l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__6_once, _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__6);
lean_inc(v___x_2793_);
v___x_2797_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2797_, 0, v___x_2793_);
lean_ctor_set(v___x_2797_, 1, v___x_2795_);
lean_ctor_set(v___x_2797_, 2, v___x_2796_);
v___x_2798_ = l_Lean_Syntax_node2(v___x_2793_, v___x_2794_, v___x_2797_, v___y_2788_);
v_a_2782_ = v___x_2798_;
goto v___jp_2781_;
}
else
{
lean_object* v_ref_2799_; uint8_t v___x_2800_; lean_object* v___x_2801_; lean_object* v___x_2802_; lean_object* v___x_2803_; lean_object* v___x_2804_; lean_object* v___x_2806_; 
lean_dec(v_snd_2775_);
v_ref_2799_ = lean_ctor_get(v___y_2768_, 2);
v___x_2800_ = 0;
v___x_2801_ = l_Lean_SourceInfo_fromRef(v_ref_2799_, v___x_2800_);
v___x_2802_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__0___closed__1));
v___x_2803_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__9));
v___x_2804_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__0___closed__2));
lean_inc(v___x_2801_);
if (v_isShared_2778_ == 0)
{
lean_ctor_set_tag(v___x_2777_, 2);
lean_ctor_set(v___x_2777_, 1, v___x_2804_);
lean_ctor_set(v___x_2777_, 0, v___x_2801_);
v___x_2806_ = v___x_2777_;
goto v_reusejp_2805_;
}
else
{
lean_object* v_reuseFailAlloc_2809_; 
v_reuseFailAlloc_2809_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2809_, 0, v___x_2801_);
lean_ctor_set(v_reuseFailAlloc_2809_, 1, v___x_2804_);
v___x_2806_ = v_reuseFailAlloc_2809_;
goto v_reusejp_2805_;
}
v_reusejp_2805_:
{
lean_object* v___x_2807_; lean_object* v___x_2808_; 
lean_inc(v___x_2801_);
v___x_2807_ = l_Lean_Syntax_node1(v___x_2801_, v___x_2803_, v___x_2806_);
v___x_2808_ = l_Lean_Syntax_node2(v___x_2801_, v___x_2802_, v___x_2807_, v___y_2788_);
v_a_2782_ = v___x_2808_;
goto v___jp_2781_;
}
}
}
else
{
uint8_t v_tag_2810_; 
lean_dec_ref(v_bs_x27_2780_);
lean_del_object(v___x_2777_);
lean_dec(v_snd_2775_);
v_tag_2810_ = 1;
struct lean_results_1 _res = {v___y_2788_, v_tag_2810_};
return _res;
}
v___jp_2781_:
{
size_t v___x_2783_; size_t v___x_2784_; lean_object* v___x_2785_; 
v___x_2783_ = ((size_t)1ULL);
v___x_2784_ = lean_usize_add(v_i_2764_, v___x_2783_);
v___x_2785_ = lean_array_uset(v_bs_x27_2780_, v_i_2764_, v_a_2782_);
v_i_2764_ = v___x_2784_;
v_bs_2765_ = v___x_2785_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__0___boxed(lean_object* v_sz_2812_, lean_object* v_i_2813_, lean_object* v_bs_2814_, lean_object* v___y_2815_, lean_object* v___y_2816_, lean_object* v___y_2817_, lean_object* v___y_2818_, lean_object* v___y_2819_){
_start:
{
size_t v_sz_boxed_2820_; size_t v_i_boxed_2821_; lean_object* v_res_2822_; 
v_sz_boxed_2820_ = lean_unbox_usize(v_sz_2812_);
lean_dec(v_sz_2812_);
v_i_boxed_2821_ = lean_unbox_usize(v_i_2813_);
lean_dec(v_i_2813_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__0(v_sz_boxed_2820_, v_i_boxed_2821_, v_bs_2814_, v___y_2815_, v___y_2816_, v___y_2817_, v___y_2818_);
v_res_2822_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2822_, 0, _res.v0);
}
lean_dec(v___y_2818_);
lean_dec_ref(v___y_2817_);
lean_dec(v___y_2816_);
lean_dec_ref(v___y_2815_);
return v_res_2822_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2824_; lean_object* v___x_2825_; 
v___x_2824_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__0));
v___x_2825_ = l_Lean_stringToMessageData(v___x_2824_);
return v___x_2825_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__3(void){
_start:
{
lean_object* v___x_2827_; lean_object* v___x_2828_; 
v___x_2827_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__2));
v___x_2828_ = l_Lean_stringToMessageData(v___x_2827_);
return v___x_2828_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__4(void){
_start:
{
lean_object* v___x_2829_; lean_object* v___x_2830_; 
v___x_2829_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Meta_Tactic_TryThis_addSuggestion_spec__0_spec__0___closed__0));
v___x_2830_ = l_Lean_stringToMessageData(v___x_2829_);
return v___x_2830_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__9(void){
_start:
{
lean_object* v___x_2837_; lean_object* v___x_2838_; 
v___x_2837_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__8));
v___x_2838_ = l_Lean_stringToMessageData(v___x_2837_);
return v___x_2838_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__11(void){
_start:
{
lean_object* v___x_2840_; lean_object* v___x_2841_; 
v___x_2840_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__10));
v___x_2841_ = l_Lean_stringToMessageData(v___x_2840_);
return v___x_2841_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0(lean_object* v_type_x3f_2879_, lean_object* v_rules_2880_, lean_object* v_loc_x3f_2881_, lean_object* v___x_2882_, lean_object* v___y_2883_, lean_object* v___y_2884_, lean_object* v___y_2885_, lean_object* v___y_2886_){
_start:
{
lean_object* v___y_2889_; lean_object* v___y_2890_; lean_object* v_extraMsg_2891_; lean_object* v___y_2896_; lean_object* v___y_2897_; lean_object* v___y_2909_; lean_object* v___y_2910_; lean_object* v___y_2911_; lean_object* v___y_2912_; lean_object* v___y_2913_; lean_object* v___y_2914_; lean_object* v___y_2915_; lean_object* v___y_2916_; size_t v_sz_2934_; size_t v___x_2935_; lean_object* v___y_2936_; uint8_t v___y_2937_; 
v_sz_2934_ = lean_array_size(v___x_2882_);
v___x_2935_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__0(v_sz_2934_, v___x_2935_, v___x_2882_, v___y_2883_, v___y_2884_, v___y_2885_, v___y_2886_);
v___y_2936_ = _res.v0;
v___y_2937_ = _res.v1;
}
if (v___y_2937_ == 0)
{
lean_object* v___x_2938_; lean_object* v___x_2939_; lean_object* v_a_2941_; 
v___x_2938_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__12));
v___x_2939_ = l_Lean_Syntax_SepArray_ofElems(v___x_2938_, v___y_2936_);
lean_dec(v___y_2936_);
if (!lean_is_scalar(v_loc_x3f_2881_))
{
lean_object* v_val_2966_; lean_object* v___x_2967_; lean_object* v___y_2968_; uint8_t v___y_2969_; 
v_val_2966_ = lean_ctor_get(v_loc_x3f_2881_, 0);
v___x_2967_ = lean_box(1);
lean_inc(v_val_2966_);
{
struct lean_results_1 _res = l_Lean_PrettyPrinter_delab(v_val_2966_, v___x_2967_, v___y_2883_, v___y_2884_, v___y_2885_, v___y_2886_);
v___y_2968_ = _res.v0;
v___y_2969_ = _res.v1;
}
if (v___y_2969_ == 0)
{
lean_object* v_ref_2970_; uint8_t v___x_2971_; lean_object* v___x_2972_; lean_object* v___x_2973_; lean_object* v___x_2974_; lean_object* v___x_2975_; lean_object* v___x_2976_; lean_object* v___x_2977_; lean_object* v___x_2978_; lean_object* v___x_2979_; lean_object* v___x_2980_; lean_object* v___x_2981_; 
v_ref_2970_ = lean_ctor_get(v___y_2885_, 2);
v___x_2971_ = 0;
v___x_2972_ = l_Lean_SourceInfo_fromRef(v_ref_2970_, v___x_2971_);
v___x_2973_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__24));
v___x_2974_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__25));
lean_inc_n(v___x_2972_, 3);
v___x_2975_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2975_, 0, v___x_2972_);
lean_ctor_set(v___x_2975_, 1, v___x_2974_);
v___x_2976_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__27));
v___x_2977_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__9));
v___x_2978_ = l_Lean_Syntax_node1(v___x_2972_, v___x_2977_, v___y_2968_);
v___x_2979_ = l_Lean_Syntax_node1(v___x_2972_, v___x_2976_, v___x_2978_);
v___x_2980_ = l_Lean_Syntax_node2(v___x_2972_, v___x_2973_, v___x_2975_, v___x_2979_);
v___x_2981_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2981_, 0, v___x_2980_);
v_a_2941_ = v___x_2981_;
goto v___jp_2940_;
}
else
{
uint8_t v_tag_2982_; 
lean_dec_ref_known(v_loc_x3f_2881_, 1);
lean_dec_ref(v___x_2939_);
lean_dec(v_rules_2880_);
lean_dec(v_type_x3f_2879_);
v_tag_2982_ = 1;
struct lean_results_1 _res = {v___y_2968_, v_tag_2982_};
return _res;
}
}
else
{
lean_object* v___x_2965_; 
v___x_2965_ = lean_box(0);
v_a_2941_ = v___x_2965_;
goto v___jp_2940_;
}
v___jp_2940_:
{
lean_object* v_ref_2942_; uint8_t v___x_2943_; lean_object* v___x_2944_; lean_object* v___x_2945_; lean_object* v___x_2946_; lean_object* v___x_2947_; lean_object* v___x_2948_; lean_object* v___x_2949_; lean_object* v___x_2950_; lean_object* v___x_2951_; lean_object* v___x_2952_; lean_object* v___x_2953_; lean_object* v___x_2954_; lean_object* v___x_2955_; lean_object* v___x_2956_; lean_object* v___x_2957_; lean_object* v___x_2958_; lean_object* v___x_2959_; lean_object* v___x_2960_; 
v_ref_2942_ = lean_ctor_get(v___y_2885_, 2);
v___x_2943_ = 0;
v___x_2944_ = l_Lean_SourceInfo_fromRef(v_ref_2942_, v___x_2943_);
v___x_2945_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__14));
v___x_2946_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__15));
lean_inc_n(v___x_2944_, 7);
v___x_2947_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2947_, 0, v___x_2944_);
lean_ctor_set(v___x_2947_, 1, v___x_2946_);
v___x_2948_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__17));
v___x_2949_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__9));
v___x_2950_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__6, &l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__6_once, _init_l_Lean_Meta_Tactic_TryThis_addHaveSuggestion___lam__0___closed__6);
v___x_2951_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2951_, 0, v___x_2944_);
lean_ctor_set(v___x_2951_, 1, v___x_2949_);
lean_ctor_set(v___x_2951_, 2, v___x_2950_);
v___x_2952_ = l_Lean_Syntax_node1(v___x_2944_, v___x_2948_, v___x_2951_);
v___x_2953_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__19));
v___x_2954_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__20));
v___x_2955_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2955_, 0, v___x_2944_);
lean_ctor_set(v___x_2955_, 1, v___x_2954_);
v___x_2956_ = l_Array_append___redArg(v___x_2950_, v___x_2939_);
lean_dec_ref(v___x_2939_);
v___x_2957_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2957_, 0, v___x_2944_);
lean_ctor_set(v___x_2957_, 1, v___x_2949_);
lean_ctor_set(v___x_2957_, 2, v___x_2956_);
v___x_2958_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__21));
v___x_2959_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2959_, 0, v___x_2944_);
lean_ctor_set(v___x_2959_, 1, v___x_2958_);
v___x_2960_ = l_Lean_Syntax_node3(v___x_2944_, v___x_2953_, v___x_2955_, v___x_2957_, v___x_2959_);
if (!lean_is_scalar(v_a_2941_))
{
lean_object* v_val_2962_; lean_object* v___x_2963_; lean_object* v___x_2964_; 
v_val_2962_ = lean_ctor_get(v_a_2941_, 0);
lean_inc(v_val_2962_);
lean_dec_ref_known(v_a_2941_, 1);
v___x_2963_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__22));
v___x_2964_ = lean_array_push(v___x_2963_, v_val_2962_);
v___y_2909_ = v___x_2947_;
v___y_2910_ = v___x_2949_;
v___y_2911_ = v___x_2960_;
v___y_2912_ = v___x_2952_;
v___y_2913_ = v___x_2944_;
v___y_2914_ = v___x_2950_;
v___y_2915_ = v___x_2945_;
v___y_2916_ = v___x_2964_;
goto v___jp_2908_;
}
else
{
lean_object* v___x_2961_; 
v___x_2961_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__22));
v___y_2909_ = v___x_2947_;
v___y_2910_ = v___x_2949_;
v___y_2911_ = v___x_2960_;
v___y_2912_ = v___x_2952_;
v___y_2913_ = v___x_2944_;
v___y_2914_ = v___x_2950_;
v___y_2915_ = v___x_2945_;
v___y_2916_ = v___x_2961_;
goto v___jp_2908_;
}
}
}
else
{
uint8_t v_tag_2983_; 
lean_dec(v_loc_x3f_2881_);
lean_dec(v_rules_2880_);
lean_dec(v_type_x3f_2879_);
v_tag_2983_ = 1;
struct lean_results_1 _res = {v___y_2936_, v_tag_2983_};
return _res;
}
v___jp_2888_:
{
lean_object* v___x_2892_; lean_object* v___x_2893_; uint8_t v_tag_2894_; 
v___x_2892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2892_, 0, v___y_2889_);
lean_ctor_set(v___x_2892_, 1, v_extraMsg_2891_);
v___x_2893_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2893_, 0, v___y_2890_);
lean_ctor_set(v___x_2893_, 1, v___x_2892_);
v_tag_2894_ = 0;
struct lean_results_1 _res = {v___x_2893_, v_tag_2894_};
return _res;
}
v___jp_2895_:
{
lean_object* v___y_2898_; uint8_t v___y_2899_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSuggestion_spec__0(v___y_2897_, v___y_2883_, v___y_2884_, v___y_2885_, v___y_2886_);
v___y_2898_ = _res.v0;
v___y_2899_ = _res.v1;
}
if (!lean_is_scalar(v_type_x3f_2879_))
{
lean_object* v_a_2901_; lean_object* v___x_2902_; lean_object* v___x_2903_; lean_object* v___x_2904_; lean_object* v___y_2905_; uint8_t v___y_2906_; 
v_a_2901_ = lean_ctor_get(v_type_x3f_2879_, 0);
lean_inc(v_a_2901_);
lean_dec_ref_known(v_type_x3f_2879_, 1);
v___x_2902_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__3, &l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__3_once, _init_l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__3);
v___x_2903_ = l_Lean_MessageData_ofExpr(v_a_2901_);
v___x_2904_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2904_, 0, v___x_2902_);
lean_ctor_set(v___x_2904_, 1, v___x_2903_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_Meta_Tactic_TryThis_delabToRefinableSuggestion_spec__0(v___x_2904_, v___y_2883_, v___y_2884_, v___y_2885_, v___y_2886_);
v___y_2905_ = _res.v0;
v___y_2906_ = _res.v1;
}
v___y_2889_ = v___y_2898_;
v___y_2890_ = v___y_2896_;
v_extraMsg_2891_ = v___y_2905_;
goto v___jp_2888_;
}
else
switch(lean_unbox(v_type_x3f_2879_))
{
case 0:
{
lean_object* v___x_2900_; 
v___x_2900_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__1, &l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__1_once, _init_l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__1);
v___y_2889_ = v___y_2898_;
v___y_2890_ = v___y_2896_;
v_extraMsg_2891_ = v___x_2900_;
goto v___jp_2888_;
}
case 2:
{
lean_object* v___x_2907_; 
v___x_2907_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__4, &l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__4_once, _init_l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__4);
v___y_2889_ = v___y_2898_;
v___y_2890_ = v___y_2896_;
v_extraMsg_2891_ = v___x_2907_;
goto v___jp_2888_;
}
default: LEAN_UNREACHABLE();
}
}
v___jp_2908_:
{
lean_object* v___x_2917_; lean_object* v___x_2918_; lean_object* v___x_2919_; lean_object* v___x_2920_; lean_object* v___x_2921_; lean_object* v___x_2922_; lean_object* v___x_2923_; lean_object* v___x_2924_; 
v___x_2917_ = l_Array_append___redArg(v___y_2914_, v___y_2916_);
lean_dec_ref(v___y_2916_);
lean_inc(v___y_2910_);
lean_inc(v___y_2913_);
v___x_2918_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2918_, 0, v___y_2913_);
lean_ctor_set(v___x_2918_, 1, v___y_2910_);
lean_ctor_set(v___x_2918_, 2, v___x_2917_);
lean_inc(v___y_2915_);
v___x_2919_ = l_Lean_Syntax_node4(v___y_2913_, v___y_2915_, v___y_2909_, v___y_2912_, v___y_2911_, v___x_2918_);
v___x_2920_ = lean_box(0);
v___x_2921_ = l_List_mapTR_loop___at___00Lean_Meta_Tactic_TryThis_addRewriteSuggestion_spec__1(v_rules_2880_, v___x_2920_);
v___x_2922_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__7));
v___x_2923_ = l_Lean_MessageData_joinSep(v___x_2921_, v___x_2922_);
v___x_2924_ = l_Lean_MessageData_sbracket(v___x_2923_);
if (lean_obj_tag(v_loc_x3f_2881_) == 1)
{
lean_object* v_val_2925_; lean_object* v___x_2926_; lean_object* v___x_2927_; lean_object* v___x_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v___x_2931_; 
v_val_2925_ = lean_ctor_get(v_loc_x3f_2881_, 0);
lean_inc(v_val_2925_);
lean_dec_ref_known(v_loc_x3f_2881_, 1);
v___x_2926_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__9, &l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__9_once, _init_l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__9);
v___x_2927_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2927_, 0, v___x_2926_);
lean_ctor_set(v___x_2927_, 1, v___x_2924_);
v___x_2928_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__11, &l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__11_once, _init_l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__11);
v___x_2929_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2929_, 0, v___x_2927_);
lean_ctor_set(v___x_2929_, 1, v___x_2928_);
v___x_2930_ = l_Lean_MessageData_ofExpr(v_val_2925_);
v___x_2931_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2931_, 0, v___x_2929_);
lean_ctor_set(v___x_2931_, 1, v___x_2930_);
v___y_2896_ = v___x_2919_;
v___y_2897_ = v___x_2931_;
goto v___jp_2895_;
}
else
{
lean_object* v___x_2932_; lean_object* v___x_2933_; 
lean_dec(v_loc_x3f_2881_);
v___x_2932_ = lean_obj_once(&l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__9, &l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__9_once, _init_l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___closed__9);
v___x_2933_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2933_, 0, v___x_2932_);
lean_ctor_set(v___x_2933_, 1, v___x_2924_);
v___y_2896_ = v___x_2919_;
v___y_2897_ = v___x_2933_;
goto v___jp_2895_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___boxed(lean_object* v_type_x3f_2984_, lean_object* v_rules_2985_, lean_object* v_loc_x3f_2986_, lean_object* v___x_2987_, lean_object* v___y_2988_, lean_object* v___y_2989_, lean_object* v___y_2990_, lean_object* v___y_2991_, lean_object* v___y_2992_){
_start:
{
lean_object* v_res_2993_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0(v_type_x3f_2984_, v_rules_2985_, v_loc_x3f_2986_, v___x_2987_, v___y_2988_, v___y_2989_, v___y_2990_, v___y_2991_);
v_res_2993_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2993_, 0, _res.v0);
}
lean_dec(v___y_2991_);
lean_dec_ref(v___y_2990_);
lean_dec(v___y_2989_);
lean_dec_ref(v___y_2988_);
return v_res_2993_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion(lean_object* v_ref_2999_, lean_object* v_rules_3000_, lean_object* v_type_x3f_3001_, lean_object* v_loc_x3f_3002_, lean_object* v_origSpan_x3f_3003_, lean_object* v_checkState_x3f_3004_, lean_object* v_a_3005_, lean_object* v_a_3006_, lean_object* v_a_3007_, lean_object* v_a_3008_, lean_object* v_a_3009_, lean_object* v_a_3010_, lean_object* v_a_3011_, lean_object* v_a_3012_){
_start:
{
lean_object* v___x_3014_; lean_object* v___f_3015_; lean_object* v___y_3016_; uint8_t v___y_3017_; 
lean_inc(v_rules_3000_);
v___x_3014_ = lean_array_mk(v_rules_3000_);
lean_inc(v_type_x3f_3001_);
v___f_3015_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___lam__0___boxed), 9, 4);
lean_closure_set(v___f_3015_, 0, v_type_x3f_3001_);
lean_closure_set(v___f_3015_, 1, v_rules_3000_);
lean_closure_set(v___f_3015_, 2, v_loc_x3f_3002_);
lean_closure_set(v___f_3015_, 3, v___x_3014_);
{
struct lean_results_1 _res = l_Lean_Meta_withExposedNames___redArg(v___f_3015_, v_a_3009_, v_a_3010_, v_a_3011_, v_a_3012_);
v___y_3016_ = _res.v0;
v___y_3017_ = _res.v1;
}
if (v___y_3017_ == 0)
{
lean_object* v_snd_3018_; lean_object* v_fst_3019_; lean_object* v___x_3021_; uint8_t v_isShared_3022_; uint8_t v_isSharedCheck_3078_; 
v_snd_3018_ = lean_ctor_get(v___y_3016_, 1);
v_fst_3019_ = lean_ctor_get(v___y_3016_, 0);
v_isSharedCheck_3078_ = !lean_is_exclusive(v___y_3016_);
if (v_isSharedCheck_3078_ == 0)
{
v___x_3021_ = v___y_3016_;
v_isShared_3022_ = v_isSharedCheck_3078_;
goto v_resetjp_3020_;
}
else
{
lean_inc(v_snd_3018_);
lean_inc(v_fst_3019_);
lean_dec(v___y_3016_);
v___x_3021_ = lean_box(0);
v_isShared_3022_ = v_isSharedCheck_3078_;
goto v_resetjp_3020_;
}
v_resetjp_3020_:
{
lean_object* v_fst_3023_; lean_object* v_snd_3024_; lean_object* v___x_3026_; uint8_t v_isShared_3027_; uint8_t v_isSharedCheck_3077_; 
v_fst_3023_ = lean_ctor_get(v_snd_3018_, 0);
v_snd_3024_ = lean_ctor_get(v_snd_3018_, 1);
v_isSharedCheck_3077_ = !lean_is_exclusive(v_snd_3018_);
if (v_isSharedCheck_3077_ == 0)
{
v___x_3026_ = v_snd_3018_;
v_isShared_3027_ = v_isSharedCheck_3077_;
goto v_resetjp_3025_;
}
else
{
lean_inc(v_snd_3024_);
lean_inc(v_fst_3023_);
lean_dec(v_snd_3018_);
v___x_3026_ = lean_box(0);
v_isShared_3027_ = v_isSharedCheck_3077_;
goto v_resetjp_3025_;
}
v_resetjp_3025_:
{
lean_object* v_tac_3029_; lean_object* v_tacMsg_3030_; lean_object* v___y_3031_; lean_object* v___y_3032_; 
if (lean_obj_tag(v_checkState_x3f_3004_) == 1)
{
lean_object* v_val_3048_; lean_object* v___x_3050_; uint8_t v_isShared_3051_; uint8_t v_isSharedCheck_3076_; 
v_val_3048_ = lean_ctor_get(v_checkState_x3f_3004_, 0);
v_isSharedCheck_3076_ = !lean_is_exclusive(v_checkState_x3f_3004_);
if (v_isSharedCheck_3076_ == 0)
{
v___x_3050_ = v_checkState_x3f_3004_;
v_isShared_3051_ = v_isSharedCheck_3076_;
goto v_resetjp_3049_;
}
else
{
lean_inc(v_val_3048_);
lean_dec(v_checkState_x3f_3004_);
v___x_3050_ = lean_box(0);
v_isShared_3051_ = v_isSharedCheck_3076_;
goto v_resetjp_3049_;
}
v_resetjp_3049_:
{
lean_object* v___y_3053_; 
if (lean_obj_tag(v_type_x3f_3001_) == 1)
{
lean_object* v_a_3071_; lean_object* v___x_3073_; 
v_a_3071_ = lean_ctor_get(v_type_x3f_3001_, 0);
lean_inc(v_a_3071_);
lean_dec_ref_known(v_type_x3f_3001_, 1);
if (v_isShared_3051_ == 0)
{
lean_ctor_set(v___x_3050_, 0, v_a_3071_);
v___x_3073_ = v___x_3050_;
goto v_reusejp_3072_;
}
else
{
lean_object* v_reuseFailAlloc_3074_; 
v_reuseFailAlloc_3074_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3074_, 0, v_a_3071_);
v___x_3073_ = v_reuseFailAlloc_3074_;
goto v_reusejp_3072_;
}
v_reusejp_3072_:
{
v___y_3053_ = v___x_3073_;
goto v___jp_3052_;
}
}
else
{
lean_object* v___x_3075_; 
lean_del_object(v___x_3050_);
lean_dec(v_type_x3f_3001_);
v___x_3075_ = lean_box(0);
v___y_3053_ = v___x_3075_;
goto v___jp_3052_;
}
v___jp_3052_:
{
lean_object* v___y_3054_; uint8_t v___y_3055_; 
lean_inc(v_fst_3023_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic(v_fst_3019_, v_fst_3023_, v_val_3048_, v___y_3053_, v_a_3005_, v_a_3006_, v_a_3007_, v_a_3008_, v_a_3009_, v_a_3010_, v_a_3011_, v_a_3012_);
v___y_3054_ = _res.v0;
v___y_3055_ = _res.v1;
}
if (v___y_3055_ == 0)
{
if (lean_obj_tag(v___y_3054_) == 1)
{
lean_object* v_val_3056_; lean_object* v_fst_3057_; lean_object* v_snd_3058_; 
lean_dec(v_fst_3023_);
v_val_3056_ = lean_ctor_get(v___y_3054_, 0);
lean_inc(v_val_3056_);
lean_dec_ref_known(v___y_3054_, 1);
v_fst_3057_ = lean_ctor_get(v_val_3056_, 0);
lean_inc(v_fst_3057_);
v_snd_3058_ = lean_ctor_get(v_val_3056_, 1);
lean_inc(v_snd_3058_);
lean_dec(v_val_3056_);
v_tac_3029_ = v_fst_3057_;
v_tacMsg_3030_ = v_snd_3058_;
v___y_3031_ = v_a_3011_;
v___y_3032_ = v_a_3012_;
goto v___jp_3028_;
}
else
{
lean_object* v___x_3059_; lean_object* v___x_3060_; lean_object* v___x_3061_; lean_object* v___x_3062_; lean_object* v___x_3063_; lean_object* v___x_3064_; lean_object* v___x_3065_; lean_object* v___y_3066_; uint8_t v___y_3067_; 
lean_dec(v___y_3054_);
lean_del_object(v___x_3026_);
lean_del_object(v___x_3021_);
lean_dec(v_origSpan_x3f_3003_);
lean_dec(v_ref_2999_);
v___x_3059_ = lean_obj_once(&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__16, &l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__16_once, _init_l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__16);
v___x_3060_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3060_, 0, v___x_3059_);
lean_ctor_set(v___x_3060_, 1, v_fst_3023_);
v___x_3061_ = lean_obj_once(&l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__17, &l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__17_once, _init_l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkValidatedTactic___closed__17);
v___x_3062_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3062_, 0, v___x_3060_);
lean_ctor_set(v___x_3062_, 1, v___x_3061_);
v___x_3063_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___closed__2));
v___x_3064_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3064_, 0, v___x_3062_);
lean_ctor_set(v___x_3064_, 1, v_snd_3024_);
v___x_3065_ = l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_mkFailedToMakeTacticMsg(v___x_3063_, v___x_3064_);
{
struct lean_results_1 _res = l_Lean_logInfo___at___00Lean_Meta_Tactic_TryThis_addExactSuggestion_spec__0(v___x_3065_, v_a_3005_, v_a_3006_, v_a_3007_, v_a_3008_, v_a_3009_, v_a_3010_, v_a_3011_, v_a_3012_);
v___y_3066_ = _res.v0;
v___y_3067_ = _res.v1;
}
if (v___y_3067_ == 0)
{
lean_object* v___x_3068_; uint8_t v_tag_3069_; 
lean_dec(v___y_3066_);
v___x_3068_ = lean_box(0);
v_tag_3069_ = 0;
struct lean_results_1 _res = {v___x_3068_, v_tag_3069_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_3066_, v___y_3067_};
return _res;
}
}
}
else
{
uint8_t v_tag_3070_; 
lean_del_object(v___x_3026_);
lean_dec(v_snd_3024_);
lean_dec(v_fst_3023_);
lean_del_object(v___x_3021_);
lean_dec(v_origSpan_x3f_3003_);
lean_dec(v_ref_2999_);
v_tag_3070_ = 1;
struct lean_results_1 _res = {v___y_3054_, v_tag_3070_};
return _res;
}
}
}
}
else
{
lean_dec(v_checkState_x3f_3004_);
lean_dec(v_type_x3f_3001_);
v_tac_3029_ = v_fst_3019_;
v_tacMsg_3030_ = v_fst_3023_;
v___y_3031_ = v_a_3011_;
v___y_3032_ = v_a_3012_;
goto v___jp_3028_;
}
v___jp_3028_:
{
lean_object* v___x_3033_; lean_object* v___x_3035_; 
v___x_3033_ = ((lean_object*)(l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_addExactSuggestionCore___closed__3));
if (v_isShared_3027_ == 0)
{
lean_ctor_set(v___x_3026_, 1, v_tac_3029_);
lean_ctor_set(v___x_3026_, 0, v___x_3033_);
v___x_3035_ = v___x_3026_;
goto v_reusejp_3034_;
}
else
{
lean_object* v_reuseFailAlloc_3047_; 
v_reuseFailAlloc_3047_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3047_, 0, v___x_3033_);
lean_ctor_set(v_reuseFailAlloc_3047_, 1, v_tac_3029_);
v___x_3035_ = v_reuseFailAlloc_3047_;
goto v_reusejp_3034_;
}
v_reusejp_3034_:
{
lean_object* v___x_3036_; lean_object* v___x_3038_; 
v___x_3036_ = lean_box(0);
if (v_isShared_3022_ == 0)
{
lean_ctor_set_tag(v___x_3021_, 8);
lean_ctor_set(v___x_3021_, 1, v_snd_3024_);
lean_ctor_set(v___x_3021_, 0, v_tacMsg_3030_);
v___x_3038_ = v___x_3021_;
goto v_reusejp_3037_;
}
else
{
lean_object* v_reuseFailAlloc_3046_; 
v_reuseFailAlloc_3046_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3046_, 0, v_tacMsg_3030_);
lean_ctor_set(v_reuseFailAlloc_3046_, 1, v_snd_3024_);
v___x_3038_ = v_reuseFailAlloc_3046_;
goto v_reusejp_3037_;
}
v_reusejp_3037_:
{
lean_object* v___x_3039_; lean_object* v___x_3040_; lean_object* v___x_3041_; uint8_t v___x_3042_; lean_object* v___x_3043_; 
v___x_3039_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3039_, 0, v___x_3038_);
v___x_3040_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3040_, 0, v___x_3035_);
lean_ctor_set(v___x_3040_, 1, v___x_3036_);
lean_ctor_set(v___x_3040_, 2, v___x_3036_);
lean_ctor_set(v___x_3040_, 3, v___x_3036_);
lean_ctor_set(v___x_3040_, 4, v___x_3039_);
lean_ctor_set(v___x_3040_, 5, v___x_3036_);
v___x_3041_ = ((lean_object*)(l_Lean_Meta_Tactic_TryThis_addExactSuggestion___closed__0));
v___x_3042_ = 4;
v___x_3043_ = l_Lean_MessageData_nil;
return l_Lean_Meta_Tactic_TryThis_addSuggestion(v_ref_2999_, v___x_3040_, v_origSpan_x3f_3003_, v___x_3041_, v___x_3036_, v___x_3042_, v___x_3043_, v___y_3031_, v___y_3032_);
}
}
}
}
}
}
else
{
uint8_t v_tag_3079_; 
lean_dec(v_checkState_x3f_3004_);
lean_dec(v_origSpan_x3f_3003_);
lean_dec(v_type_x3f_3001_);
lean_dec(v_ref_2999_);
v_tag_3079_ = 1;
struct lean_results_1 _res = {v___y_3016_, v_tag_3079_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion___boxed(lean_object* v_ref_3080_, lean_object* v_rules_3081_, lean_object* v_type_x3f_3082_, lean_object* v_loc_x3f_3083_, lean_object* v_origSpan_x3f_3084_, lean_object* v_checkState_x3f_3085_, lean_object* v_a_3086_, lean_object* v_a_3087_, lean_object* v_a_3088_, lean_object* v_a_3089_, lean_object* v_a_3090_, lean_object* v_a_3091_, lean_object* v_a_3092_, lean_object* v_a_3093_, lean_object* v_a_3094_){
_start:
{
lean_object* v_res_3095_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion(v_ref_3080_, v_rules_3081_, v_type_x3f_3082_, v_loc_x3f_3083_, v_origSpan_x3f_3084_, v_checkState_x3f_3085_, v_a_3086_, v_a_3087_, v_a_3088_, v_a_3089_, v_a_3090_, v_a_3091_, v_a_3092_, v_a_3093_);
v_res_3095_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3095_, 0, _res.v0);
}
lean_dec(v_a_3093_);
lean_dec_ref(v_a_3092_);
lean_dec(v_a_3091_);
lean_dec_ref(v_a_3090_);
lean_dec(v_a_3089_);
lean_dec_ref(v_a_3088_);
lean_dec(v_a_3087_);
lean_dec_ref(v_a_3086_);
return v_res_3095_;
}
}
lean_object* runtime_initialize_Lean_Server_CodeActions(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_ExposeNames(uint8_t builtin);
lean_object* runtime_initialize_Lean_Widget_UserWidget(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_TryThis(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Server_CodeActions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_ExposeNames(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Widget_UserWidget(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_tryThisDiffWidget___regBuiltin_Lean_Meta_Hint_tryThisDiffWidget__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Hint_textInsertionWidget___regBuiltin_Lean_Meta_Hint_textInsertionWidget__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider___regBuiltin___private_Lean_Meta_Tactic_TryThis_0__Lean_Meta_Tactic_TryThis_tryThisProvider__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lean_Widget_UserWidget(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_TryThis(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lean_Widget_UserWidget(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Server_CodeActions(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_ExposeNames(uint8_t builtin);
lean_object* initialize_Lean_Widget_UserWidget(uint8_t builtin);
lean_object* initialize_Lean_Widget_UserWidget(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_TryThis(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Server_CodeActions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_ExposeNames(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Widget_UserWidget(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Widget_UserWidget(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_TryThis(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_TryThis(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_TryThis(builtin);
}
#ifdef __cplusplus
}
#endif
